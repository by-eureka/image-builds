/-
Eureka Engine: `have2lemma` and `sorry2lemma`.

Both lift goals found inside proofs into standalone lemmas: the goal is reverted
over its local context (optionally cleaned of irrelevant hypotheses), printed as a
signature, and inserted before the parent declaration. Optionally the original
site is rewritten to apply the new lemma.
-/
import Lean
import EurekaEngine.Compat
import EurekaEngine.Util
import EurekaEngine.Frontend
import EurekaEngine.Decls
import EurekaEngine.Check
import EurekaEngine.Transform

open Lean Elab Meta

namespace EurekaEngine

/-- A goal lifted to a standalone statement. -/
structure Lifted where
  /-- `name (x : α) (h : p x) : q x`, as the pretty-printer renders it. -/
  signature : String
  /-- The closed statement, for deduplication. -/
  type : Expr
  /-- Names of the explicit arguments, in order, for reconstructing the call site. -/
  explicitArgs : Array String
  /-- Preserve the original anonymous instances, even when two share the same type. -/
  instanceArgs : Array String := #[]
  /-- The reconstructed call needs access to a shadowed or anonymous local name. -/
  exposeNames : Bool := false
  /-- Local binders that the printer left after the signature's colon. -/
  bodyBinders : Array String := #[]
  /-- Whether an inaccessible hypothesis had to be renamed (the call site cannot pass it). -/
  hasInaccessible : Bool
  /-- A local binder shadows the first component of the written lemma name. -/
  shadowsRoot : Bool := false

/-- Fresh accessible names for the inaccessible hypotheses of a local context. -/
def renameInaccessible (lctx : LocalContext) : LocalContext × Bool := Id.run do
  let mut lctx := lctx
  let mut renamed := false
  let mut used : Std.HashSet Name := {}
  for d in lctx.decls.toList do
    if let some d := d then
      if !d.userName.hasMacroScopes then used := used.insert d.userName
  for d in lctx.decls.toList do
    let some d := d | continue
    if d.isImplementationDetail then continue
    if d.userName.hasMacroScopes then
      let base := d.userName.eraseMacroScopes
      let base := if base.isAnonymous then `a else base
      let mut candidate := base
      let mut i := 0
      while used.contains candidate do
        i := i + 1
        candidate := Name.mkSimple s!"{base}_{i}"
      used := used.insert candidate
      lctx := lctx.setUserName d.fvarId candidate
      renamed := true
  return (lctx, renamed)

-- An ordinary name can be inaccessible because a later binder reused it.
private def isShadowed (source exposed : LocalContext) (id : FVarId) : Bool :=
  let n := (source.get! id).userName
  !n.hasMacroScopes && (exposed.get! id).userName != n

-- The annotation on the original goal ends the reverted context, even when
-- the goal itself is a forall or a let.
private def contextBinderCount : Expr → Nat
  | .letE _ _ _ body _ | .forallE _ _ body _ => contextBinderCount body + 1
  | _ => 0

/-- Lift the goal `g` (living in `ctx`'s metavariable context) to a statement named `name`. -/
def liftGoal (ctx : ContextInfo) (g : MVarId) (name : Name) (wholeContext : Bool) (ppOpts : Options)
    (scopeLevels : List Name := []) (proof? : Option Expr := none) :
    IO (Except String Lifted) := do
  let ctx := { ctx with options := mergeOptions ctx.options ppOpts }
  ctx.runMetaM {} do
    try
      -- Compute argument spellings at the source site. Cleanup can drop a later
      -- binder that still shadows a required argument there.
      let original := (← g.getDecl).lctx
      let exposed ← g.withContext <| withExposedNames getLCtx
      let shadowsRoot := (exposed.findFromUserName? name.getRoot).any (!·.isImplementationDetail)
      let g ← if wholeContext then pure g else do
        let keep ← match proof? with
          | some proof => pure (collectFVars {} (← instantiateMVars proof)).fvarIds
          | none => pure #[]
        g.cleanup keep
      let decl ← g.getDecl
      -- Use the same names in the signature and in copied proofs. Otherwise
      -- the printer can emit inaccessible binder names for repeated parameters.
      let mut named := decl.lctx
      for d in decl.lctx do
        if isShadowed original exposed d.fvarId then
          named := named.setUserName d.fvarId (exposed.get! d.fvarId).userName
      let (lctx, renamed) := renameInaccessible named
      let target ← instantiateMVars decl.type
      withLCtx lctx (← getLocalInstances) do
        -- Keep binders belonging to the goal in its result type. Only reverted
        -- context binders are in scope at the reconstructed call.
        let g' := (← mkFreshExprMVar (mkAnnotation `liftedGoal target)).mvarId!
        let fvars := lctx.getFVarIds.filter fun id =>
          match lctx.find? id with
          | some d => !d.isImplementationDetail
          | none => false
        let (reverted, g'') ← g'.revert fvars (clearAuxDeclsInsteadOfRevert := true)
        let ty ← instantiateMVars (← g''.getType)
        if ty.hasExprMVar then
          return .error s!"the goal for '{name}' contains metavariables"
        if ty.hasLevelMVar then
          return .error s!"the goal for '{name}' contains universe metavariables"
        unless ← isProp ty do
          return .error s!"kept a data-valued goal in place: {← ppExpr ty}"
        let levels := (collectLevelParams {} ty).params.filter (!scopeLevels.contains ·)
        let explicitIds := reverted.filter fun id =>
          let d := lctx.get! id
          d.binderInfo.isExplicit && !d.isLet
        let instanceIds := reverted.filter fun id =>
          (named.get! id).userName.hasMacroScopes && (lctx.get! id).binderInfo.isInstImplicit
        let exposeNames := !instanceIds.isEmpty || explicitIds.any (isShadowed original exposed)
        let explicitArgs := explicitIds.map fun id => (exposed.get! id).userName.toString
        let instanceArgs := instanceIds.map fun id =>
          s!"({(lctx.get! id).userName} := {(exposed.get! id).userName})"
        let hasInaccessible := renamed && reverted.any fun id =>
          (named.get! id).userName.hasMacroScopes && !(lctx.get! id).binderInfo.isInstImplicit
        let hasShadow := reverted.any (isShadowed original exposed)
        let ((stx, remaining), _) ← PrettyPrinter.delabCore ty (delab := do
          let id := mkIdent name
          let head : Term ← if levels.isEmpty then pure ⟨id.raw⟩ else do
            let ls ← levels.mapM fun n => `(level| $(mkIdent n):ident)
            `($id.{$ls,*})
          delabLiftedBinders fun groups type => do
            if hasShadow && !groups.isEmpty then
              -- Introduce these binders inside the copied proof, where tactics
              -- such as rename_i must see the original shadowing.
              let ty ← `(∀ $groups*, $type)
              let stx ← `(PrettyPrinter.Delaborator.declSigWithId| $head:term : $ty)
              return (stx, reverted.size)
            let stx ← `(PrettyPrinter.Delaborator.declSigWithId| $head:term $groups* : $type)
            return (stx, contextBinderCount (← PrettyPrinter.Delaborator.SubExpr.getExpr)))
        let sig := (← PrettyPrinter.ppTerm ⟨stx⟩).pretty
        let bodyBinders := (reverted.extract (reverted.size - remaining) reverted.size).map fun id =>
          let d := original.get! id
          if d.userName.hasMacroScopes then (lctx.get! id).userName.toString
          -- Cleanup may remove the newer namesake. Introduce the hidden
          -- argument anonymously so rename_i can still name it.
          else if isShadowed original exposed id &&
              (decl.lctx.findFromUserName? d.userName).any (·.fvarId == id) then "_"
          else d.userName.toString
        return .ok { signature := sig, type := ty, explicitArgs, instanceArgs, exposeNames, bodyBinders, hasInaccessible, shadowsRoot }
    catch e =>
      return .error (← e.toMessageData.toString)

/-- The written name of a declaration, for naming lemmas placed next to it. -/
def declWrittenName (d : Decl) : String :=
  match d.syn.declId? with
  | some id => id[0].getId.eraseMacroScopes.toString
  | none => d.userName.toString

private def freshName (base : Name) (taken : Name → Bool) : Name := Id.run do
  let mut n := base
  let mut i := 0
  while taken n do
    i := i + 1
    n := base.appendAfter s!"_{i}"
  return n

/-- Allocate `base`, `base_1`, `base_2`, … -/
def freshLemmaName (used : Array String) (base : String) : String :=
  (freshName (Name.mkSimple base) fun n => used.contains n.getString!).getString!

private def newLemmaName (d : Decl) (suffix : Name) (env : Environment) (used : Std.HashSet Name) : Name :=
  let parent := if d.syn.kind == "example" then d.cmd.currNamespace ++ d.userName else d.userName
  freshName (parent ++ suffix) fun n => used.contains n || env.contains n || !(getAliases env n false).isEmpty

/-- Declaration identifiers are relative to the namespace at the insertion point. -/
private def declarationName (ns full : Name) : Name :=
  if ns.isPrefixOf full then full.replacePrefix ns .anonymous else `_root_ ++ full

private def callName (ns full : Name) (lifted : Lifted) : String :=
  if ns.isAnonymous && !lifted.shadowsRoot then full.toString else (`_root_ ++ full).toString

private def Lifted.call (l : Lifted) (ref : String) : String :=
  let term := " ".intercalate (ref :: (l.instanceArgs ++ l.explicitArgs).toList)
  if l.exposeNames then s!"(by expose_names; exact {term})" else term

/-- Insert lemma texts before the command of `d`, separated by blank lines. -/
def insertBefore (src : String) (d : Decl) (texts : Array String) : Edit :=
  let pos := d.cmd.startPos.idx
  -- Replay command-local opens, notation and options for each generated lemma.
  let inner := (innerCommand d.cmd.stx).getPos?.getD d.cmd.startPos
  let scope := byteSlice src pos inner.idx
  -- A blank line before the block unless the file already has one there.
  let lead := if pos ≥ 2 && byteSlice src (pos - 2) pos == "\n\n" then "" else "\n"
  { start := pos, stop := pos, text := lead ++ "\n\n".intercalate (texts.toList.map (scope ++ ·)) ++ "\n\n" }

/-- The arguments shared by `have2lemma` and `sorry2lemma`. -/
structure LiftArgs where
  ta : TransformArgs
  includeWholeContext : Bool
  reconstructCallsite : Bool

def LiftArgs.parse (args : Json) : EngineM LiftArgs := do
  return {
    ta := ← TransformArgs.parse args
    includeWholeContext := ← Args.bool args "include_whole_context" true
    reconstructCallsite := ← Args.bool args "reconstruct_callsite" false }

/-! ## have2lemma -/

/-- The name bound by a `have`, if it has one. -/
def haveBoundName? (declNode : Syntax) : Option Name :=
  match declNode.getArgs.toList with
  | first :: _ =>
    if first.isIdent then some first.getId.eraseMacroScopes
    else if first.getNumArgs > 0 && first[0].isIdent then some first[0].getId.eraseMacroScopes
    else none
  | [] => none

private structure HaveLemma where
  signature : String
  bodyBinders : Array String
  start : Nat
  stop : Nat
  call? : Option String

def have2lemma : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let la ← LiftArgs.parse args
  let includeBody ← Args.bool args "include_have_body" false
  let ta := la.ta
  let cfg := ta.common.toConfig cancelTk?
  let p ← runProcess base cfg ta.content ta.common.timeoutSeconds
  let decls ← tryIO (collectDecls p)
  let chosen ← selectedDecls base cfg ta.content ta.sel p decls
  let src := p.content
  let mut edits : Array Edit := #[]
  let mut tool : Msgs := {}
  let mut lemmaNames : Array String := #[]
  let mut used : Std.HashSet Name := .ofList (decls.toList.map (·.userName))
  for d in chosen do
    let some body := d.syn.body? | continue
    let infos := termInfos d.cmd
    let mut liftedHaves : Array HaveLemma := #[]
    for h in haveNodes body do
      let some declNode := haveDeclNode? h | continue
      let hargs := declNode.getArgs
      let some i := hargs.findIdx? (fun a => a.isAtom && a.getAtomVal == ":=") | continue
      let bodyStx := hargs[i + 1]!
      -- The elaborated body: a term info on the body, or (for `by` blocks) the goal of its
      -- tactic block, whose type is the have's statement.
      let (some bb, some be) := (bodyStx.getPos?, bodyStx.getTailPos?) | continue
      let fromTerm := infos.find? fun (_, ti) => ti.stx.getPos? == some bb && ti.stx.getTailPos? == some be
      let fromTactic := (tacticInfos d.cmd).foldl (init := none) fun (best : Option (ContextInfo × TacticInfo)) (ctx, ti) =>
        match ti.stx.getPos?, ti.stx.getTailPos? with
        | some tb, some te =>
          if bb.idx ≤ tb.idx && te.idx ≤ be.idx && !ti.goalsBefore.isEmpty then
            match best with
            | some (_, b) => let oldStart := (b.stx.getPos?.getD tb).idx
              if tb.idx < oldStart || (tb.idx == oldStart && (b.stx.getTailPos?.getD te).idx < te.idx) then some (ctx, ti) else best
            | none => some (ctx, ti)
          else best
        | _, _ => best
      let found : Option (ContextInfo × TermInfo) :=
        match fromTerm with
        | some r => some r
        | none =>
          match fromTactic with
          | some (ctx0, tac) =>
            match tac.goalsBefore with
            | g :: _ =>
              let decl := tac.mctxBefore.getDecl g
              -- The entry goal gives the statement. Its assignment after the
              -- tactic also records which hypotheses the copied proof used.
              some ({ ctx0 with mctx := tac.mctxAfter },
                { elaborator := .anonymous, stx := tac.stx, lctx := decl.lctx, expectedType? := some decl.type, expr := .mvar g })
            | [] => none
          | none => none
      let some (ctx, ti) := found | do
        tool := tool.warning s!"could not find the elaborated body of the have at line {(p.inputCtx.fileMap.toPosition (h.getPos?.getD 0)).line}"
        continue
      let bound := (haveBoundName? declNode).getD `this
      let full := newLemmaName d bound p.state.env used
      let written := declarationName d.cmd.currNamespace full
      -- The goal: the have's type in its local context.
      let lifted ← tryIO <| ctx.runMetaM ti.lctx do
        let ty ← match ti.expectedType? with
          | some t => pure t
          | none => inferType ti.expr
        let g := (← mkFreshExprMVar (← instantiateMVars ty)).mvarId!
        let ctx' := { ctx with mctx := ← getMCtx }
        liftGoal ctx' g written la.includeWholeContext ta.common.ppOptions d.cmd.levelNames
          (if includeBody then some ti.expr else none)
      match lifted with
      | .error e => tool := tool.warning e
      | .ok l =>
        used := used.insert full
        let shortName := callName d.cmd.currNamespace full l
        lemmaNames := lemmaNames.push full.toString
        let mut call? := none
        if la.reconstructCallsite then
          if l.hasInaccessible then
            call? := some s!"sorry /- try using {shortName} here -/"
            tool := tool.error s!"'{shortName}': an inaccessible hypothesis is in scope; the call site was replaced by sorry"
          else
            call? := some (l.call shortName)
        liftedHaves := liftedHaves.push {signature := l.signature, bodyBinders := l.bodyBinders, start := bb.idx, stop := be.idx, call?}
    -- A copied outer proof may contain an inner have. Emit the inner lemma
    -- first and apply its call-site edit inside the copied proof.
    let mut calls : Array Edit := #[]
    let mut texts := #[]
    for h in liftedHaves.qsort (fun a b => a.stop < b.stop || (a.stop == b.stop && b.start < a.start)) do
      let body := if includeBody then
        let inner := calls.filterMap fun e => if h.start ≤ e.start && e.stop ≤ h.stop then
          some {e with start := e.start - h.start, stop := e.stop - h.start} else none
        let proof := applyEdits (byteSlice src h.start h.stop) inner
        if h.bodyBinders.isEmpty then proof
        else "by\n  intro " ++ " ".intercalate h.bodyBinders.toList ++ "\n  exact (" ++ proof ++ ")"
      else "sorry"
      texts := texts.push s!"lemma {h.signature} := {body}"
      if let some call := h.call? then calls := calls.push {start := h.start, stop := h.stop, text := call}
    edits := edits ++ calls
    if !texts.isEmpty then edits := edits.push (insertBefore src d texts)
  transformResponse base ta cancelTk? p (applyEdits src edits) tool t0 #[("lemma_names", toJson lemmaNames)]

/-! ## sorry2lemma -/

/-- A goal to lift: where it sits, its context and metavariable. -/
structure Site where
  pos : RawPos
  endPos : RawPos
  ctx : ContextInfo
  goals : Array MVarId
  /-- Each later execution of the same tactic can create goals in a different metavariable context. -/
  contexts : Std.HashMap MVarId ContextInfo := {}
  /-- `sorried` or `unsolved`. -/
  kind : String
  /-- Whether the site is a term-level `sorry` (call site is a term, not a tactic). -/
  isTerm : Bool

/-- The sorries and unsolved goals inside a declaration's body. -/
def collectSites (cmd : CmdInfo) (body : Syntax) (extractSorries extractErrors : Bool) : IO (Array Site) := do
  let (some bb, some be) := (body.getPos?, body.getTailPos?) | return #[]
  let inBody (p : RawPos) : Bool := bb.idx ≤ p.idx && p.idx ≤ be.idx
  let mut sites : Array Site := #[]
  let mut byPos : Std.HashMap Nat Nat := {}
  if extractSorries then
    for (ctx, ti) in tacticInfos cmd do
      if !ti.stx.isOfKind ``Parser.Tactic.tacticSorry then continue
      let (some b, some e) := (ti.stx.getPos?, ti.stx.getTailPos?) | continue
      if !inBody b then continue
      let ctx := { ctx with mctx := ti.mctxBefore }
      let closed := ti.goalsBefore.toArray.filter (!ti.goalsAfter.contains ·)
      if closed.isEmpty then continue
      match byPos.get? b.idx with
      | some i =>
        sites := sites.modify i fun s =>
          let newGoals := closed.filter (!s.goals.contains ·)
          {s with goals := s.goals ++ newGoals, contexts := newGoals.foldl (fun m g => m.insert g ctx) s.contexts}
      | none =>
        byPos := byPos.insert b.idx sites.size
        sites := sites.push { pos := b, endPos := e, ctx, goals := closed, kind := "sorried", isTerm := false }
    for (ctx, ti) in termInfos cmd do
      if !ti.stx.isOfKind ``Parser.Term.sorry then continue
      let (some b, some e) := (ti.stx.getPos?, ti.stx.getTailPos?) | continue
      if !inBody b || byPos.contains b.idx then continue
      let some ty := ti.expectedType? | continue
      let (g, mctx) ← ctx.runMetaM ti.lctx do
        let g ← mkFreshExprMVar (← instantiateMVars ty)
        return (g.mvarId!, ← getMCtx)
      byPos := byPos.insert b.idx sites.size
      sites := sites.push { pos := b, endPos := e, ctx := { ctx with mctx }, goals := #[g], kind := "sorried", isTerm := true }
  if extractErrors then
    -- Tactic blocks that end with goals open.
    for (ctx, ti) in tacticInfos cmd do
      if !(ti.stx.isOfKind ``Parser.Term.byTactic) then continue
      let (some b, some e) := (ti.stx.getPos?, ti.stx.getTailPos?) | continue
      if !inBody b || ti.goalsAfter.isEmpty then continue
      sites := sites.push { pos := b, endPos := e, ctx := { ctx with mctx := ti.mctxAfter }, goals := ti.goalsAfter.toArray, kind := "unsolved", isTerm := false }
    -- Terms that failed to elaborate (Lean inserted a synthetic sorry with the expected type).
    for (ctx, ti) in termInfos cmd do
      if !ti.expr.isSyntheticSorry then continue
      let (some b, some e) := (ti.stx.getPos?, ti.stx.getTailPos?) | continue
      if !inBody b || byPos.contains b.idx || ti.stx.isOfKind ``Parser.Term.sorry then continue
      let some ty := ti.expectedType? | continue
      if ty.hasSorry then continue
      let (g, mctx) ← ctx.runMetaM ti.lctx do
        let g ← mkFreshExprMVar (← instantiateMVars ty)
        return (g.mvarId!, ← getMCtx)
      byPos := byPos.insert b.idx sites.size
      sites := sites.push { pos := b, endPos := e, ctx := { ctx with mctx }, goals := #[g], kind := "unsolved", isTerm := true }
  return sites.qsort fun a b => a.pos.idx < b.pos.idx

def sorry2lemma : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let la ← LiftArgs.parse args
  let extractSorries ← Args.bool args "extract_sorries" true
  let extractErrors ← Args.bool args "extract_errors" true
  let mergeDuplicates ← Args.bool args "merge_duplicates" false
  let ta := la.ta
  let cfg := ta.common.toConfig cancelTk?
  let p ← runProcess base cfg ta.content ta.common.timeoutSeconds
  let decls ← tryIO (collectDecls p)
  let chosen ← selectedDecls base cfg ta.content ta.sel p decls
  let src := p.content
  let mut edits : Array Edit := #[]
  let mut tool : Msgs := {}
  let mut lemmaNames : Array String := #[]
  let mut used : Std.HashSet Name := .ofList (decls.toList.map (·.userName))
  for d in chosen do
    let some body := d.syn.body? | continue
    let sites ← tryIO (collectSites d.cmd body extractSorries extractErrors)
    let mut texts : Array String := #[]
    -- Lemmas already made for this parent, for deduplication: (short name, type).
    let mut made : Array (Name × Expr) := #[]
    let parentType? := d.name?.bind fun n => (d.env.find? n).map (·.type)
    for site in sites do
      let mut calls : Array String := #[]
      for g in site.goals do
        let full := newLemmaName d (Name.mkSimple site.kind) p.state.env used
        let written := declarationName d.cmd.currNamespace full
        let lifted ← tryIO <| liftGoal (site.contexts.getD g site.ctx) g written la.includeWholeContext ta.common.ppOptions d.cmd.levelNames
        match lifted with
        | .error e => tool := tool.warning e
        | .ok l =>
          -- Duplicates: the same statement as an earlier lemma, or as the parent itself.
          let dup? ← tryIO <| runMetaIn p.state.env p.opts do
            if !mergeDuplicates then return none
            if d.syn.isTheorem then
              if let some pt := parentType? then
                if ← isDefEq pt l.type then return some Name.anonymous
            for (n, t) in made do
              if ← isDefEq t l.type then return some n
            return none
          let called ← match dup? with
            | some .anonymous => continue
            | some n => pure n
            | none => do
              used := used.insert full
              made := made.push (full, l.type)
              texts := texts.push s!"lemma {l.signature} := sorry"
              lemmaNames := lemmaNames.push full.toString
              pure full
          if !la.reconstructCallsite || site.kind != "sorried" then continue
          let ref := callName d.cmd.currNamespace called l
          if l.hasInaccessible then
            tool := tool.error s!"'{ref}': an inaccessible hypothesis is in scope; the call site cannot be reconstructed"
            calls := calls.push s!"sorry /- try using {ref} here -/"
          else
            calls := calls.push (l.call ref)
      -- A single tactic can close both data and proof goals. Replace it only
      -- when the reconstructed calls cover every goal it closed.
      if !calls.isEmpty && calls.size == site.goals.size then
        let text :=
          if site.isTerm then calls[0]!
          else if calls.size == 1 then
            if calls[0]!.startsWith "sorry" then calls[0]! else s!"exact {calls[0]!}"
          else
            "first" ++ String.join (calls.toList.map fun c => s!" | exact {c}") |> fun s => s!"({s})"
        edits := edits.push { start := site.pos.idx, stop := site.endPos.idx, text }
    if !texts.isEmpty then edits := edits.push (insertBefore src d texts)
  transformResponse base ta cancelTk? p (applyEdits src edits) tool t0 #[("lemma_names", toJson lemmaNames)]

end EurekaEngine
