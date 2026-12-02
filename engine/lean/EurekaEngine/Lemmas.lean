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
  /-- Whether an inaccessible hypothesis had to be renamed (the call site cannot pass it). -/
  hasInaccessible : Bool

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

/-- Lift the goal `g` (living in `ctx`'s metavariable context) to a statement named `name`. -/
def liftGoal (ctx : ContextInfo) (g : MVarId) (name : Name) (wholeContext : Bool) (ppOpts : Options) :
    IO (Except String Lifted) := do
  let ctx := { ctx with options := mergeOptions ctx.options ppOpts }
  ctx.runMetaM {} do
    try
      let g ← if wholeContext then pure g else g.cleanup
      let decl ← g.getDecl
      let (lctx, renamed) := renameInaccessible decl.lctx
      let target ← instantiateMVars decl.type
      withLCtx lctx (← getLocalInstances) do
        let g' := (← mkFreshExprMVar target).mvarId!
        let fvars := lctx.getFVarIds.filter fun id =>
          match lctx.find? id with
          | some d => !d.isImplementationDetail
          | none => false
        let (_, g'') ← g'.revert fvars (clearAuxDeclsInsteadOfRevert := true)
        let ty ← instantiateMVars (← g''.getType)
        if ty.hasExprMVar then
          return .error s!"the goal for '{name}' contains metavariables"
        if ty.hasLevelMVar then
          return .error s!"the goal for '{name}' contains universe metavariables"
        let levels := (collectLevelParams {} ty).params.toList
        let explicitArgs ← forallTelescope ty fun xs _ => do
          let mut out := #[]
          for x in xs do
            let d ← x.fvarId!.getDecl
            if d.binderInfo.isExplicit then out := out.push d.userName.toString
          return out
        let sig ← withoutModifyingEnv do
          addDecl <| .axiomDecl { name, levelParams := levels, isUnsafe := false, type := ty }
          let f ← PrettyPrinter.ppSignature name
          return f.fmt.pretty
        return .ok { signature := sig, type := ty, explicitArgs, hasInaccessible := renamed }
    catch e =>
      return .error (← e.toMessageData.toString)

/-- The written name of a declaration, for naming lemmas placed next to it. -/
def declWrittenName (d : Decl) : String :=
  match d.syn.declId? with
  | some id => id[0].getId.eraseMacroScopes.toString
  | none => d.userName.toString

/-- Allocate `base`, `base_1`, `base_2`, … -/
def freshLemmaName (used : Array String) (base : String) : String := Id.run do
  let mut n := base
  let mut i := 0
  while used.contains n do
    i := i + 1
    n := s!"{base}_{i}"
  return n

/-- Insert lemma texts before the command of `d`, separated by blank lines. -/
def insertBefore (src : String) (d : Decl) (texts : Array String) : Edit :=
  let pos := d.cmd.startPos.idx
  -- A blank line before the block unless the file already has one there.
  let lead := if pos ≥ 2 && byteSlice src (pos - 2) pos == "\n\n" then "" else "\n"
  { start := pos, stop := pos, text := lead ++ "\n\n".intercalate texts.toList ++ "\n\n" }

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
  let mut used : Array String := decls.map (toString ·.userName)
  for d in chosen do
    let some body := d.syn.body? | continue
    let infos := termInfos d.cmd
    let mut texts : Array String := #[]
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
            | some (_, b) => if (b.stx.getPos?.getD tb).idx > tb.idx || (b.stx.getTailPos?.getD te).idx < te.idx then some (ctx, ti) else best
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
              some ({ ctx0 with mctx := tac.mctxBefore },
                { elaborator := .anonymous, stx := tac.stx, lctx := decl.lctx, expectedType? := some decl.type, expr := .mvar g })
            | [] => none
          | none => none
      let some (ctx, ti) := found | do
        tool := tool.warning s!"could not find the elaborated body of the have at line {(p.inputCtx.fileMap.toPosition (h.getPos?.getD 0)).line}"
        continue
      let bound := (haveBoundName? declNode).getD `this
      let shortName := freshLemmaName used s!"{declWrittenName d}.{bound}"
      used := used.push shortName
      let fullName := Name.mkStr d.userName bound.toString
      let fullName := if (lemmaNames.contains fullName.toString) then Name.mkSimple shortName else fullName
      -- The goal: the have's type in its local context.
      let lifted ← tryIO <| ctx.runMetaM ti.lctx do
        let ty ← match ti.expectedType? with
          | some t => pure t
          | none => inferType ti.expr
        let g := (← mkFreshExprMVar (← instantiateMVars ty)).mvarId!
        let ctx' := { ctx with mctx := ← getMCtx }
        liftGoal ctx' g shortName.toName la.includeWholeContext ta.common.ppOptions
      match lifted with
      | .error e => tool := tool.warning e
      | .ok l =>
        let bodyText := if includeBody then stxText src bodyStx else "sorry"
        texts := texts.push s!"lemma {l.signature} := {bodyText}"
        lemmaNames := lemmaNames.push (toString (userFacingName fullName))
        if la.reconstructCallsite then
          let (some b, some e) := (bodyStx.getPos?, bodyStx.getTailPos?) | continue
          if l.hasInaccessible then
            edits := edits.push { start := b.idx, stop := e.idx, text := s!"sorry /- try using {shortName} here -/" }
            tool := tool.error s!"'{shortName}': an inaccessible hypothesis is in scope; the call site was replaced by sorry"
          else
            let call := " ".intercalate (shortName :: l.explicitArgs.toList)
            edits := edits.push { start := b.idx, stop := e.idx, text := call }
    if !texts.isEmpty then edits := edits.push (insertBefore src d texts)
  transformResponse base ta cancelTk? p (applyEdits src edits) tool t0 #[("lemma_names", toJson lemmaNames)]

/-! ## sorry2lemma -/

/-- A goal to lift: where it sits, its context and metavariable. -/
structure Site where
  pos : RawPos
  endPos : RawPos
  ctx : ContextInfo
  goals : Array MVarId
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
      match byPos.get? b.idx with
      | some i =>
        -- `tac <;> sorry` runs the sorry once per goal; collect every goal.
        sites := sites.modify i fun s => { s with goals := s.goals ++ ti.goalsBefore.toArray.filter (!s.goals.contains ·) }
      | none =>
        byPos := byPos.insert b.idx sites.size
        sites := sites.push { pos := b, endPos := e, ctx, goals := ti.goalsBefore.toArray, kind := "sorried", isTerm := false }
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
  let mut used : Array String := decls.map (toString ·.userName)
  for d in chosen do
    let some body := d.syn.body? | continue
    let sites ← tryIO (collectSites d.cmd body extractSorries extractErrors)
    let mut texts : Array String := #[]
    -- Lemmas already made for this parent, for deduplication: (short name, type).
    let mut made : Array (String × Expr) := #[]
    let parentType? := d.name?.bind fun n => (d.env.find? n).map (·.type)
    for site in sites do
      let mut calls : Array String := #[]
      for g in site.goals do
        let shortName := freshLemmaName used s!"{declWrittenName d}.{site.kind}"
        let lifted ← tryIO <| liftGoal site.ctx g shortName.toName la.includeWholeContext ta.common.ppOptions
        match lifted with
        | .error e => tool := tool.warning e
        | .ok l =>
          -- Duplicates: the same statement as an earlier lemma, or as the parent itself.
          let dup? ← tryIO <| runMetaIn p.state.env p.opts do
            if !mergeDuplicates then return none
            if d.syn.isTheorem then
              if let some pt := parentType? then
                if ← isDefEq pt l.type then return some ""
            for (n, t) in made do
              if ← isDefEq t l.type then return some n
            return none
          match dup? with
          | some "" => continue
          | some n => calls := calls.push (" ".intercalate (n :: l.explicitArgs.toList))
          | none =>
            used := used.push shortName
            made := made.push (shortName, l.type)
            texts := texts.push s!"lemma {l.signature} := sorry"
            lemmaNames := lemmaNames.push s!"{d.userName}.{shortName.splitOn "." |>.getLast!}"
            if l.hasInaccessible then
              tool := tool.error s!"'{shortName}': an inaccessible hypothesis is in scope; the call site cannot be reconstructed"
              calls := calls.push s!"sorry /- try using {shortName} here -/"
            else
              calls := calls.push (" ".intercalate (shortName :: l.explicitArgs.toList))
      if la.reconstructCallsite && site.kind == "sorried" && !calls.isEmpty then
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
