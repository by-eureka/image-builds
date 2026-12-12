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
import EurekaEngine.ElaboratedDecls
import EurekaEngine.Transform

open Lean Elab Meta

namespace EurekaEngine

/-- A goal lifted to a standalone statement. -/
structure Lifted where
  /-- `name (x : α) (h : p x) : q x`, as the pretty-printer renders it. -/
  signature : String
  /-- The closed statement, for deduplication. -/
  type : Expr
  /-- Local arguments in binder order, excluding local definitions. -/
  callArgs : Array String
  /-- Use `@` to pass the retained implicit arguments explicitly. -/
  explicitCall : Bool := false
  /-- Explicit universe arguments for the reconstructed call, in declaration order. -/
  levelArgs : List String := []
  /-- Universes used only to elaborate the copied proof, scoped to the new declaration. -/
  tacticLevels : List String := []
  /-- The reconstructed call needs access to a shadowed or anonymous local name. -/
  exposeNames : Bool := false
  /-- Local binders that the printer left after the signature's colon. -/
  bodyBinders : Array String := #[]
  /-- A local binder shadows the first component of the written lemma name. -/
  shadowsRoot : Bool := false

/-- Fresh accessible names for the inaccessible hypotheses of a local context. -/
def renameInaccessible (lctx : LocalContext) : LocalContext := Id.run do
  let mut lctx := lctx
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
  return lctx

-- An ordinary name can be inaccessible because a later binder reused it.
private def isShadowed (source exposed : LocalContext) (id : FVarId) : Bool :=
  let n := (source.get! id).userName
  !n.hasMacroScopes && (exposed.get! id).userName != n

-- The annotation on the original goal ends the reverted context, even when
-- the goal itself is a forall or a let.
private def contextBinderCount : Expr → Nat
  | .letE _ _ _ body _ | .forallE _ _ body _ => contextBinderCount body + 1
  | _ => 0

/-- Compare a signature's syntax across printing and parsing. Parentheses and
identifier metadata can change during printing, but a notation's kind must survive. -/
private partial def sameSignatureSyntax (written parsed : Syntax) : Bool :=
  if written.isOfKind ``Parser.Term.paren then sameSignatureSyntax written[1] parsed
  else if parsed.isOfKind ``Parser.Term.paren then sameSignatureSyntax written parsed[1]
  else match written, parsed with
    | .ident _ _ a _, .ident _ _ b _ => a.eraseMacroScopes == b.eraseMacroScopes
    | .node _ a xs, .node _ b ys => a == b && xs.isEqv ys sameSignatureSyntax
    | _, _ => written == parsed

/-- Namespaces entered between the original declaration and its generated lemma. -/
private def enteredNamespaces (source : Name) : Name → List Name
  | ns@(.str parent _) => if ns.isPrefixOf source then [] else enteredNamespaces source parent ++ [ns]
  | _ => []

private def activateLemmaNamespaces (namespaces : List Name) (type : Expr) : MetaM Bool := do
  if namespaces.isEmpty then return false
  -- Lean's qualified declaration opens its namespace, activating scoped instances.
  for ns in namespaces do activateScoped ns
  return (← changedInstanceAnalysis? type).isSome

/-- Lift the goal `g` (living in `ctx`'s metavariable context) to a statement named `name`.
For a copied `have`, `sourceLevels` supplies the universes used during elaboration. -/
def liftGoal (ctx : ContextInfo) (g : MVarId) (name : Name) (wholeContext : Bool) (ppOpts : Options)
    (scopeLevels : List Name := []) (proof? : Option Expr := none) (declLevels : List Name := [])
    (sourceLocals : Array FVarId := #[]) (sourceLevels : Array Name := #[])
    (destination? : Option Name := none) (preserveUnnamed : Bool := false) :
    IO (Except String Lifted) := do
  let destination := destination?.getD ctx.currNamespace
  let newNamespaces := (enteredNamespaces ctx.currNamespace destination).filter ctx.env.isNamespace
  let ctx := { ctx with
    options := mergeOptions ctx.options ppOpts
    currNamespace := destination }
  let tokens := Parser.getTokenTable ctx.env
  let renderName (n : Name) := nameInSource n tokens
  ctx.runMetaM {} do
    try
      -- Compute argument spellings at the source site. Cleanup can drop a later
      -- binder that still shadows a required argument there.
      let original := (← g.getDecl).lctx
      let exposed ← g.withContext <| withExposedNames getLCtx
      let shadowsRoot := (exposed.findFromUserName? name.getRoot).any (!·.isImplementationDetail)
      let proof? ← proof?.mapM instantiateMVars
      let proofFVars := (proof?.map fun proof => (collectFVars {} proof).fvarIds).getD #[]
      -- Elaborating the copied tactic can need a local that its proof term omits.
      let proofFVars := proofFVars ++ sourceLocals.filter (original.contains ·)
      -- rename_i counts unnamed declarations even when they are skipped with `_`.
      let proofFVars := if preserveUnnamed then proofFVars ++ original.getFVarIds.filter (fun id =>
          let d := original.get! id
          d.userName.hasMacroScopes && !d.isImplementationDetail)
        else proofFVars
      -- Recursive calls are auxiliary locals until the enclosing declaration
      -- is defined. A standalone copy cannot use them.
      let recursiveNames := original.auxDeclToFullName.toList
      if let some recursive := proofFVars.findSome? (recursiveNames.lookup ·) then
        return .error s!"kept the proof for '{name}' in place: it uses the recursive declaration '{userFacingName recursive}'"
      -- Context cleanup follows term metavariables. An incomplete snapshot
      -- can refer to one that is missing from its metavariable context.
      if (← instantiateMVars (← g.getType)).hasExprMVar then
        return .error s!"the goal for '{name}' contains metavariables"
      let g ← if wholeContext then pure g else g.cleanup proofFVars
      let decl ← g.getDecl
      -- Use the same names in the signature and in copied proofs. Otherwise
      -- the printer can emit inaccessible binder names for repeated parameters.
      let mut named := decl.lctx
      for d in decl.lctx do
        if isShadowed original exposed d.fvarId then
          named := named.setUserName d.fvarId (exposed.get! d.fvarId).userName
      let lctx := renameInaccessible named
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
        -- Reverting the ordinary locals can leave a reference to a mutually defined or
        -- `where` declaration in the result, including inside the type or value of a let.
        -- Printing it at the insertion site could turn its name into an implicit parameter.
        if ty.hasFVar then
          let remaining := (collectFVars {} ty).fvarIds
          if let some localName := remaining.findSome? (recursiveNames.lookup ·) then
            let reason := s!"its statement depends on local declaration '{userFacingName localName}'"
            return .error s!"kept the goal for '{name}' in place: {reason}"
          return .error
            s!"kept the goal for '{name}' in place: its statement contains a free local variable"
        if ty.hasExprMVar then
          return .error s!"the goal for '{name}' contains metavariables"
        if ty.hasLevelMVar then
          return .error s!"the goal for '{name}' contains universe metavariables"
        unless ← isProp ty do
          return .error s!"kept a data-valued goal in place: {← ppExpr ty}"
        let typeLevels := (collectLevelParams {} ty).params
        let proofLevels := (proof?.map fun proof => (collectLevelParams {} proof).params).getD #[]
        -- The copied proof can mention a user-level parameter absent from its
        -- type. Keep it in the declaration and instantiate it at the call.
        let proofOnly := proofLevels.filter fun u =>
          !typeLevels.contains u && (scopeLevels.contains u || declLevels.contains u)
        let allLevels := typeLevels ++ proofOnly
        let levels := allLevels.filter (!scopeLevels.contains ·)
        -- Unlike a level of the finished proof, a tactic-only level need not be
        -- a parameter of the new lemma. Make it available just during elaboration.
        let tacticLevels := sourceLevels.filter fun u =>
          declLevels.contains u && !scopeLevels.contains u && !allLevels.contains u
        -- A level can occur in a retained let without being constrained by any
        -- argument at the call site. Pass the original level when it is in scope.
        let callLevels := allLevels.filter fun u => scopeLevels.contains u || declLevels.contains u
        let ordered ← if callLevels.isEmpty then pure [] else
          match sortDeclLevelParams scopeLevels (levels.toList.reverse ++ scopeLevels) allLevels with
          | .ok ordered => pure ordered
          | .error e => throwError e
        let levelArgs := ordered.map fun u => if callLevels.contains u then renderName u else "_"
        -- An implicit parameter can occur only in the copied proof, so the
        -- goal does not necessarily give Lean enough information to infer it.
        let arguments := reverted.filter fun id => !(lctx.get! id).isLet
        let explicitCall := arguments.any fun id => !(lctx.get! id).binderInfo.isExplicit
        let exposeNames := arguments.any fun id =>
          (named.get! id).userName.hasMacroScopes || isShadowed original exposed id
        let callArgs := arguments.map fun id => renderName (exposed.get! id).userName
        let hasShadow := reverted.any (isShadowed original exposed)
        let introduceUnnamed := preserveUnnamed && reverted.any fun id => (original.get! id).userName.hasMacroScopes
        -- Reverted lets become part of the new signature. Keep their type and
        -- proof fields, and annotate coercions that could otherwise be inferred away.
        let signatureOptions (opts : Options) :=
          if reverted.any (fun id => (lctx.get! id).isLet) then
            let defaults := ({} : Options).setBool `pp.letVarTypes true
              |>.setBool `pp.proofs true |>.setBool `pp.coercions.types true
            mergeOptions defaults opts
          else opts
        let printedType := annotateNumeralTypes ty
        let changedInstances ← activateLemmaNamespaces newNamespaces printedType
        let renderSignature (withNotation : Bool) := withOptions (fun opts =>
            let opts := signatureOptions opts
            -- Signature printing can replace positional options while collecting binders.
            let opts := if changedInstances then opts.setBool `pp.explicit true else opts
            if withNotation then opts else opts.setBool `pp.notation false) do
          let ((stx, remaining), _) ← PrettyPrinter.delabCore printedType (delab := do
            let id := mkIdent name
            let head : Term ← if levels.isEmpty then pure ⟨id.raw⟩ else do
              let ls ← levels.mapM fun n => `(level| $(mkIdent n):ident)
              `($id.{$ls,*})
            delabLiftedBinders fun groups type => do
              if (hasShadow || introduceUnnamed) && !groups.isEmpty then
                -- Introduce these binders inside the copied proof so rename_i sees
                -- the same unnamed and shadowed declarations.
                let ty ← `(∀ $groups*, $type)
                let stx ← `(PrettyPrinter.Delaborator.declSigWithId| $head:term : $ty)
                return (stx, reverted.size)
              let stx ← `(PrettyPrinter.Delaborator.declSigWithId| $head:term $groups* : $type)
              return (stx, contextBinderCount (← PrettyPrinter.Delaborator.SubExpr.getExpr)))
          return ((← PrettyPrinter.ppTerm ⟨stx⟩).pretty, remaining, stx.raw[1])
        let (sig, remaining, written) ← renderSignature true
        -- Local notation can change after the binder using it was elaborated.
        -- Verify the printed signature still parses with the same notation.
        let parsed := (Parser.runParserCategory ctx.env `command s!"theorem {sig} := sorry").toOption
          |>.bind fun cmd => ((declsInCommand 0 cmd)[0]?).bind (·.sig?)
        let (sig, remaining) ←
          if parsed.any (sameSignatureSyntax written) then pure (sig, remaining)
          else do
            let (sig, remaining, _) ← renderSignature false
            pure (sig, remaining)
        let bodyBinders := (reverted.extract (reverted.size - remaining) reverted.size).map fun id =>
          let d := original.get! id
          if d.userName.hasMacroScopes then
            if preserveUnnamed then "_" else renderName (lctx.get! id).userName
          -- Cleanup may remove the newer namesake. Introduce the hidden
          -- argument anonymously so rename_i can still name it.
          else if isShadowed original exposed id &&
              (decl.lctx.findFromUserName? d.userName).any (·.fvarId == id) then "_"
          else renderName d.userName
        return .ok {
          signature := sig, type := ty, callArgs, explicitCall, levelArgs
          tacticLevels := tacticLevels.toList.map renderName
          exposeNames, bodyBinders, shadowsRoot }
    catch e =>
      return .error (← e.toMessageData.toString)

/-- The written name of a declaration, for naming lemmas placed next to it. -/
def declWrittenName (d : Decl) : String :=
  match d.syn.declId? with
  | some id => id[0].getId.eraseMacroScopes.toString
  | none => d.userName.toString

private def declaredUniverses (d : Decl) : List Name :=
  d.syn.declId?.toList.flatMap fun id =>
    (expandDeclIdCore id).2[1].getArgs.toList.filterMap fun stx =>
      if stx.isIdent then some stx.getId else none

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

private def lemmaNamespace (d : Decl) : Name :=
  if d.syn.kind == "example" then d.cmd.currNamespace ++ d.userName else d.userName

private def newLemmaName (d : Decl) (suffix : Name) (env : Environment) (used : Std.HashSet Name) : Name :=
  freshName (lemmaNamespace d ++ suffix) fun n =>
    used.contains n || env.contains n || !(getAliases env n false).isEmpty

/-- Declaration identifiers are relative to the namespace at the insertion point. -/
private def declarationName (ns full : Name) : Name :=
  if ns.isPrefixOf full then full.replacePrefix ns .anonymous else `_root_ ++ full

private def callName (env : Environment) (ns full : Name) (lifted : Lifted) : String :=
  -- A reconstructed call may also be copied into the body of another lifted lemma.
  let captures := (resolveGlobalNameCompat env full.getPrefix [] full).any fun (name, fields) =>
    name != full && fields.isEmpty
  let name := if ns.isAnonymous && !lifted.shadowsRoot && !captures then full else `_root_ ++ full
  nameInSource name (Parser.getTokenTable env)

private def Lifted.call (l : Lifted) (ref : String) : String :=
  let ref := if l.levelArgs.isEmpty then ref else ref ++ ".{" ++ ", ".intercalate l.levelArgs ++ "}"
  let ref := if l.explicitCall then "@" ++ ref else ref
  let term := " ".intercalate (ref :: l.callArgs.toList)
  if l.exposeNames then s!"(by expose_names; exact {term})" else term

/-- Core Lean has `theorem`; libraries can also register the `lemma` command. -/
private def lemmaKeyword (env : Environment) : String :=
  match Parser.runParserCategory env `command "lemma eurekaProof : True := True.intro" with
  | .ok _ => "lemma"
  | .error _ => "theorem"

/-- Insert lemma texts before the command of `d`, separated by blank lines. -/
def insertBefore (src : String) (d : Decl) (texts : Array String) : Edit :=
  let pos := d.cmd.startPos.idx
  -- Replay command-local opens, notation and options for each generated lemma.
  let inner := (innerCommand d.cmd.stx).getPos?.getD d.cmd.startPos
  -- The lift writes its own binders. Lean's wildcard omission prevents
  -- ambient section variables and instances from adding another set.
  let omission := if d.cmd.hasSectionVars then "omit [_] in\n" else ""
  let scope := byteSlice src pos inner.idx ++ omission
  -- Check for a blank line without decoding bytes from the preceding command.
  let bytes := src.toUTF8
  let hasBlankLine := pos ≥ 2 && bytes[pos - 2]? == some 10 && bytes[pos - 1]? == some 10
  let lead := if hasBlankLine then "" else "\n"
  { start := pos, stop := pos, text := lead ++ "\n\n".intercalate (texts.toList.map (scope ++ ·)) ++ "\n\n" }

private structure ProofScope where
  start : RawPos
  stop : RawPos
  text : String

/-- Record proof-local opens, options and instances in the order their scopes are entered. -/
private partial def proofScopes (src : String) (stx : Syntax) (acc : Array ProofScope := #[]) :
    Array ProofScope :=
  let acc := Id.run do
    let isClassical := stx.isOfKind ``Parser.Tactic.classical
    unless isClassical || stx.isOfKind ``Parser.Term.open || stx.isOfKind ``Parser.Tactic.open ||
        stx.isOfKind ``Parser.Term.set_option || stx.isOfKind ``Parser.Tactic.set_option do
      return acc
    let some body := stx.getArgs.back? | return acc
    let (some begin, some start, some stop) := (stx.getPos?, body.getPos?, body.getTailPos?)
      | return acc
    -- Lean's classical tactic adds this instance locally at priority 10.
    let text := if isClassical then "attribute [local instance 10] _root_.Classical.propDecidable in"
      else rtrim (byteSlice src begin.idx start.idx)
    return acc.push { start, stop, text := text ++ "\n" }
  stx.getArgs.foldl (fun scopes child => proofScopes src child scopes) acc

private def withProofScopes (scopes : Array ProofScope) (pos : RawPos) (text : String) : String :=
  let prefixes := scopes.filterMap fun scope =>
    if scope.start.idx ≤ pos.idx && pos.idx < scope.stop.idx then some scope.text else none
  String.join prefixes.toList ++ text

/-- Create a goal using the term's local declarations and available tactic assignments. -/
def mkSiteGoal (type : Expr) (tactics : List MetavarContext) : MetaM MVarId := do
  let type ← instantiateAtSite type tactics
  let lctx ← getLCtx
  let lctx ← lctx.foldlM (init := lctx) fun resolved decl => do
    if !decl.type.hasMVar && !decl.value?.any (·.hasMVar) then return resolved
    let type ← instantiateAtSite decl.type tactics
    let value? ← decl.value?.mapM (instantiateAtSite · tactics)
    return resolved.modifyLocalDecl decl.fvarId fun d =>
      let d := d.setType type
      value?.elim d (d.setValue ·)
  withLCtx lctx (← getLocalInstances) do
    return (← mkFreshExprMVar type).mvarId!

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

private def keepGeneratedSite (tool : Msgs) (d : Decl) : Msgs :=
  tool.warning s!"A proof goal in '{d.userName}' was kept because its source is generated or shared by another declaration"

private structure LiftEdits where
  regular : Array Edit := #[]
  generated : Array Edit := #[]
  commands : Std.HashSet Nat := {}

private def LiftEdits.add (s : LiftEdits) (d : Decl) (edits : Array Edit) : LiftEdits :=
  if edits.isEmpty then s
  else if d.generated then
    { s with generated := s.generated ++ edits, commands := s.commands.insert d.cmd.index }
  else { s with regular := s.regular ++ edits }

private def liftResponse (base : BaseEnv) (ta : TransformArgs) (cancelTk? : Option IO.CancelToken)
    (p : Processed) (decls : Array Decl) (changes : LiftEdits) (names : Array (String × Bool))
    (tool : Msgs) (t0 : Nat) : EngineM Json := do
  tryLeanIO ta.common.timeoutSeconds (checkCancellation cancelTk?)
  let result (content : String) (names : Array String) (tool : Msgs) :=
    transformResponse base ta cancelTk? p content tool t0 #[("lemma_names", toJson names)]
  let edits := changes.regular ++ changes.generated
  let content := applyEdits p.content edits
  if ta.reparse && !changes.generated.isEmpty then
    let cfg := ta.common.toConfig cancelTk?
    let checking := { cfg with skipEvaluations := true, runEnvLinters := false }
    let checked ← runProcess base checking content ta.common.timeoutSeconds
    -- The new definitions are inserted before the invocation, changing its command index.
    let ordered := orderedEdits edits
    let positions := Std.HashSet.ofArray (p.cmds.filterMap fun cmd =>
      if changes.commands.contains cmd.index then editedPosition? ordered cmd.startPos.idx else none)
    let updated := Std.HashSet.ofArray (checked.cmds.filterMap fun cmd =>
      if positions.contains cmd.startPos.idx then some cmd.index else none)
    let problem ← tryIO do
      if let some problem ← generatedDeclarationChange p checked decls changes.commands false updated then
        return some problem
      -- The invocation may retain its signature while the inserted lemma fails to elaborate.
      if ← preservesErrors p checked #[edits] then return none
      return some "lifting introduced Lean errors"
    if let some problem := problem then
      return ← result (applyEdits p.content changes.regular) (names.filterMap fun (n, generated) =>
        if generated then none else some n) (tool.warning s!"The generated proofs were kept because {problem}")
  result content (names.map Prod.fst) tool

/-! ## have2lemma -/

/-- The name bound by a `have`, if it has one. -/
def haveBoundName? (declNode : Syntax) : Option Name :=
  match declNode.getArgs.toList with
  | first :: _ =>
    if first.isIdent then some first.getId.eraseMacroScopes
    else if first.getNumArgs > 0 && first[0].isIdent then some first[0].getId.eraseMacroScopes
    else none
  | [] => none

private structure HaveProof where
  signature : String
  bodyBinders : Array String
  tacticLevels : List String

private structure HaveSite where
  pos : RawPos
  start : Nat
  stop : Nat
  proofs : Array HaveProof
  call? : Option String

private abbrev HaveBodyInfo := ContextInfo × TermInfo × List MetavarContext

private structure HaveSnapshots where
  terms : Array (LocatedInfo HaveBodyInfo)
  tactics : Array (LocatedInfo (ContextInfo × TacticInfo))
  references? : Option CopiedReferences

private def haveSnapshots (p : Processed) (cmd : CmdInfo) (includeBody : Bool)
    (cancelTk? : Option IO.CancelToken) : IO HaveSnapshots := do
  let terms := LocatedInfo.ofSyntax (termInfosWithTacticContexts cmd) fun (_, ti, _) => ti.stx
  checkCancellation cancelTk?
  let tactics := LocatedInfo.ofSyntax (tacticInfos cmd) fun (_, ti) => ti.stx
  checkCancellation cancelTk?
  let references? := if includeBody then some (CopiedReferences.collect p cmd) else none
  checkCancellation cancelTk?
  return { terms, tactics, references? }

/-- Collect local arguments and universe names used while elaborating the copied proof. -/
private def haveSourceRefs (terms : Array (LocatedInfo HaveBodyInfo))
    (keepLocals keepLevels : Bool) : Array FVarId × Array Name := Id.run do
  let mut locals : CollectFVars.State := {}
  let mut levels : CollectLevelParams.State := {}
  for {info := (ctx, ti, _), ..} in terms do
    if ti.isBinder then continue
    if keepLocals then locals := collectFVars locals ti.expr
    if keepLevels then levels := collectLevelParams levels ti.expr
    if ti.expr.hasMVar then
      let expr := (instantiateMVarsCore ctx.mctx ti.expr).1
      if keepLocals then locals := collectFVars locals expr
      if keepLevels then levels := collectLevelParams levels expr
  return (locals.fvarIds, levels.params)

/-- Find each elaboration of the body, including tactic executions that only record their entry goal. -/
private def haveBodyInfos (terms : Array (LocatedInfo HaveBodyInfo))
    (tactics : Array (LocatedInfo (ContextInfo × TacticInfo))) (begin stop : Nat) : Array HaveBodyInfo := Id.run do
  let termBodies := terms.filterMap fun info =>
    if info.start == begin && info.stop == stop then some info.info else none
  if !termBodies.isEmpty then return termBodies
  let mut best : Option (Nat × Nat) := none
  let mut tacticBodies := #[]
  for {start := b, stop := e, info := (ctx, ti), ..} in tactics do
    let g :: _ := ti.goalsBefore | continue
    let range := (b, e)
    if best.any (fun (start, stop) => start < b || (start == b && e < stop)) then continue
    if best != some range then
      best := some range
      tacticBodies := #[]
    let decl := ti.mctxBefore.getDecl g
    -- The assignment after the tactic records which hypotheses the copied proof used.
    tacticBodies := tacticBodies.push ({ ctx with mctx := ti.mctxAfter },
      { elaborator := .anonymous, stx := ti.stx, lctx := decl.lctx,
        expectedType? := some decl.type, expr := .mvar g }, [])
  return tacticBodies

private def liftHaves (p : Processed) (la : LiftArgs) (includeBody : Bool) (decls chosen : Array Decl)
    (cancelTk? : Option IO.CancelToken) : IO (LiftEdits × Array (String × Bool) × Msgs) := do
  let ta := la.ta
  let src := p.content
  let mut changes : LiftEdits := {}
  let mut tool : Msgs := {}
  let mut lemmaNames : Array (String × Bool) := #[]
  let mut used : Std.HashSet Name := .ofList (decls.toList.map (·.userName))
  let mut cached : Option (Nat × HaveSnapshots) := none
  for d in chosen do
    checkCancellation cancelTk?
    let some body := d.syn.body? | continue
    let haves := haveNodes body
    if haves.isEmpty then continue
    let scopes := proofScopes src body
    let snapshots ← match cached.filter (·.1 == d.cmd.index) with
      | some (_, snapshots) => pure snapshots
      | none => haveSnapshots p d.cmd includeBody cancelTk?
    cached := some (d.cmd.index, snapshots)
    let declLevels := declaredUniverses d
    let destination := lemmaNamespace d
    let mut liftedHaves : Array HaveSite := #[]
    for h in haves do
      checkCancellation cancelTk?
      let some declNode := haveDeclNode? h | continue
      let hargs := declNode.getArgs
      let some i := hargs.findIdx? (fun a => a.isAtom && a.getAtomVal == ":=") | continue
      let bodyStx := hargs[i + 1]!
      let (some bb, some be) := (bodyStx.getPos?, bodyStx.getTailPos?) | continue
      if d.generated && !unsharedWrittenProofRange decls d body bb.idx be.idx then
        tool := keepGeneratedSite tool d
        continue
      let bodyTerms := LocatedInfo.within snapshots.terms bb.idx be.idx
      let bodyTactics := LocatedInfo.within snapshots.tactics bb.idx be.idx
      let bodies := haveBodyInfos bodyTerms bodyTactics bb.idx be.idx
      if bodies.isEmpty then
        tool := tool.warning s!"could not find the elaborated body of the have at line {(p.inputCtx.fileMap.toPosition (h.getPos?.getD 0)).line}"
        continue
      let keepLocals := !la.includeWholeContext
      let keepLevels := !declLevels.isEmpty || !d.cmd.levelNames.isEmpty
      let (sourceLocals, sourceLevels) := if includeBody && (keepLocals || keepLevels) then
          haveSourceRefs bodyTerms keepLocals keepLevels
        else (#[], #[])
      let preserveUnnamed := includeBody && bodyTactics.any fun found => found.info.2.stx.isOfKind ``Parser.Tactic.renameI
      let bound := (haveBoundName? declNode).getD `this
      let mut seen : Std.HashSet (Array (FVarId × Expr × Option Expr) × Expr) := {}
      let mut proofs : Array HaveProof := #[]
      let mut calls : Array String := #[]
      for (ctx, ti, contexts) in bodies do
        checkCancellation cancelTk?
        let (ctx, g, key, proof?) ← ctx.runMetaM ti.lctx do
          let ty ← match ti.expectedType? with
            | some t => pure t
            | none => inferType ti.expr
          let proof? ← if includeBody then some <$> instantiateAtSite ti.expr contexts else pure none
          let g ← mkSiteGoal ty contexts
          let decl ← g.getDecl
          let locals := decl.lctx.getFVarIds.map fun id =>
            let localDecl := decl.lctx.get! id
            (id, localDecl.type, localDecl.value?)
          return ({ ctx with mctx := ← getMCtx }, g, (locals, decl.type), proof?)
        if seen.contains key then continue
        seen := seen.insert key
        let full := newLemmaName d bound p.state.env used
        let written := declarationName d.cmd.currNamespace full
        let lifted ← liftGoal ctx g written la.includeWholeContext ta.common.ppOptions d.cmd.levelNames
          proof? declLevels sourceLocals sourceLevels (some destination) (preserveUnnamed := preserveUnnamed)
        match lifted with
        | .error e => tool := tool.warning e
        | .ok l =>
          used := used.insert full
          lemmaNames := lemmaNames.push (full.toString, d.generated)
          proofs := proofs.push ⟨l.signature, l.bodyBinders, l.tacticLevels⟩
          if !la.reconstructCallsite then continue
          let ref := callName ctx.env d.cmd.currNamespace full l
          calls := calls.push (l.call ref)
      if proofs.isEmpty then continue
      let mut call? := none
      if la.reconstructCallsite && proofs.size == seen.size then
        if calls.size == 1 then call? := calls[0]?
        else
          let alternatives := String.join (calls.toList.map fun c => s!" | exact {c}")
          call? := some s!"(by first{alternatives})"
      liftedHaves := liftedHaves.push {
        pos := h.getPos?.getD bb, start := bb.idx, stop := be.idx, proofs, call? }
    -- A copied outer proof may contain an inner have. Emit the inner lemma
    -- first and apply its call-site edit inside the copied proof.
    let mut calls : Array Edit := #[]
    let mut texts := #[]
    let keyword := lemmaKeyword d.cmd.envBefore
    for h in liftedHaves.qsort (fun a b => a.stop < b.stop || (a.stop == b.stop && b.start < a.start)) do
      checkCancellation cancelTk?
      let proof := if includeBody then
        let inside (e : Edit) := h.start ≤ e.start && e.stop ≤ h.stop
        let inner := calls.filter inside
        let refs := snapshots.references?.map (·.edits h.start h.stop destination) |>.getD #[]
        let refs := refs.filter fun e =>
          !inner.any (fun call => e.start < call.stop && call.start < e.stop)
        let edits := (inner ++ refs).map fun e =>
          {e with start := e.start - h.start, stop := e.stop - h.start}
        applyEdits (byteSlice src h.start h.stop) edits
      else "sorry"
      for p in h.proofs do
        let body := if !includeBody || p.bodyBinders.isEmpty then proof
          else "by\n  intro " ++ " ".intercalate p.bodyBinders.toList ++ "\n  exact (" ++ proof ++ ")"
        let declaration := s!"{keyword} {p.signature} := {body}"
        let declaration := if p.tacticLevels.isEmpty then declaration else
          "universe " ++ " ".intercalate p.tacticLevels ++ " in\n" ++ declaration
        texts := texts.push (withProofScopes scopes h.pos declaration)
      if let some call := h.call? then calls := calls.push {start := h.start, stop := h.stop, text := call}
    if !texts.isEmpty then calls := calls.push (insertBefore src d texts)
    changes := changes.add d calls
  return (changes, lemmaNames, tool)

def have2lemma : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let la ← LiftArgs.parse args
  let includeBody ← Args.bool args "include_have_body" false
  let ta := la.ta
  let cfg := ta.common.toConfig cancelTk?
  let p ← runProcess base cfg ta.content ta.common.timeoutSeconds
  let decls ← stableGeneratedNames <$> tryIO (collectElaboratedDecls p)
  let chosen ← selectedDecls p ta.sel decls
  let (changes, lemmaNames, tool) ←
    tryLeanIO ta.common.timeoutSeconds (liftHaves p la includeBody decls chosen cancelTk?)
  liftResponse base ta cancelTk? p decls changes lemmaNames tool t0

/-! ## sorry2lemma -/

/-- A source site and the goals to lift from its elaborations. -/
structure Site where
  pos : RawPos
  endPos : RawPos
  /-- Each execution of a shared source site can create goals in its own metavariable context. -/
  goals : Array (ContextInfo × MVarId)
  /-- `sorried` or `unsolved`. -/
  kind : String
  /-- Whether the site is a term-level `sorry` (call site is a term, not a tactic). -/
  isTerm : Bool

/-- Read the saved goals and contexts from an unsolved-goals diagnostic. -/
private partial def reportedGoals (data : MessageData) (fallback : ContextInfo)
    (goals : Array (ContextInfo × MVarId) := #[]) :
    Array (ContextInfo × MVarId) :=
  match data with
  | .ofGoal goal => goals.push (fallback, goal)
  | .withContext ctx body =>
    reportedGoals body {fallback with env := ctx.env, mctx := ctx.mctx, options := ctx.opts} goals
  | .withNamingContext ctx body =>
    reportedGoals body {fallback with currNamespace := ctx.currNamespace, openDecls := ctx.openDecls} goals
  | .nest _ body | .group body | .tagged _ body | .ofWidget _ body => reportedGoals body fallback goals
  | .compose first second => reportedGoals second fallback (reportedGoals first fallback goals)
  | _ => goals

private structure HoleSnapshots where
  terms : Array (LocatedInfo HaveBodyInfo) := #[]
  tactics : Array (LocatedInfo (ContextInfo × TacticInfo)) := #[]
  diagnostics : Array (LocatedInfo Message) := #[]
  context? : Option ContextInfo := none

private def holeSnapshots (cmd : CmdInfo) (extractSorries extractErrors : Bool)
    (cancelTk? : Option IO.CancelToken) : IO HoleSnapshots := do
  if !extractSorries && !extractErrors then return {}
  let terms := (termInfosWithTacticContexts cmd).filter fun (_, ti, _) =>
    (extractSorries && ti.stx.isOfKind ``Parser.Term.sorry) ||
      (extractErrors && ti.expr.isSyntheticSorry)
  let terms := LocatedInfo.ofSyntax terms fun (_, ti, _) => ti.stx
  checkCancellation cancelTk?
  let tactics := tacticInfos cmd
  let context? := if extractErrors then tactics[0]?.map (·.1) else none
  let tactics := tactics.filter fun (_, ti) =>
    (extractSorries && ti.stx.isOfKind ``Parser.Tactic.tacticSorry) ||
      (extractErrors && ti.stx.isOfKind ``Parser.Term.byTactic)
  let tactics := LocatedInfo.ofSyntax tactics fun (_, ti) => ti.stx
  let diagnostics := context?.elim #[] fun context =>
    LocatedInfo.index cmd.messages fun message => do
      guard (message.severity == .error && message.data.hasTag (· == `Tactic.unsolvedGoals))
      let position := context.fileMap.ofPosition
      let start := position message.pos
      return (start, (message.endPos.map position).getD start)
  checkCancellation cancelTk?
  return { terms, tactics, diagnostics, context? }

private def collectSitesIn (snapshots : HoleSnapshots) (bb be : RawPos)
    (extractSorries extractErrors : Bool) (cancelTk? : Option IO.CancelToken) : IO (Array Site) := do
  checkCancellation cancelTk?
  let mut sites : Array Site := #[]
  let mut byPos : Std.HashMap Nat Nat := {}
  -- A diagnostic or synthetic term may begin inside the body and extend beyond it.
  let terms := LocatedInfo.within snapshots.terms bb.idx be.idx (containEnd := false)
  let tactics := LocatedInfo.within snapshots.tactics bb.idx be.idx (containEnd := false)
  if extractSorries then
    for { start, stop, info := (ctx, ti), .. } in tactics do
      checkCancellation cancelTk?
      if !ti.stx.isOfKind ``Parser.Tactic.tacticSorry then continue
      let ctx := { ctx with mctx := ti.mctxBefore }
      let closed := ti.goalsBefore.toArray.filter (!ti.goalsAfter.contains ·)
      if closed.isEmpty then continue
      match byPos.get? start with
      | some i =>
        sites := sites.modify i fun s =>
          let newGoals := closed.filter fun g => !s.goals.any (·.2 == g)
          { s with goals := s.goals ++ newGoals.map (fun g => (ctx, g)) }
      | none =>
        byPos := byPos.insert start sites.size
        sites := sites.push {
          pos := ⟨start⟩, endPos := ⟨stop⟩, goals := closed.map (fun g => (ctx, g))
          kind := "sorried", isTerm := false }
    let mut seenTerms : Std.HashSet (Nat × Expr) := {}
    for { start, stop, info := (ctx, ti, contexts), .. } in terms do
      checkCancellation cancelTk?
      if !ti.stx.isOfKind ``Parser.Term.sorry then continue
      let previous := byPos.get? start
      -- A tactic `sorry` can also produce term information at its own position.
      if (previous.bind fun i => sites[i]?).any (fun site => !site.isTerm) then continue
      -- Each elaborated term `sorry` carries its own label, even at the same type.
      let key := (start, ti.expr)
      if seenTerms.contains key then continue
      let some ty := ti.expectedType? | continue
      let (g, mctx) ← ctx.runMetaM ti.lctx do
        let g ← mkSiteGoal ty contexts
        return (g, ← getMCtx)
      seenTerms := seenTerms.insert key
      let goal := ({ ctx with mctx }, g)
      match previous with
      | some i => sites := sites.modify i fun site => { site with goals := site.goals.push goal }
      | none =>
        byPos := byPos.insert start sites.size
        sites := sites.push {
          pos := ⟨start⟩, endPos := ⟨stop⟩, goals := #[goal], kind := "sorried", isTerm := true }
  if extractErrors then
    -- Tactic blocks that end with goals open.
    let mut recorded : Std.HashSet MVarId := {}
    for { start, stop, info := (ctx, ti), .. } in tactics do
      checkCancellation cancelTk?
      if !ti.stx.isOfKind ``Parser.Term.byTactic || ti.goalsAfter.isEmpty then continue
      let ctx := { ctx with mctx := ti.mctxAfter }
      let goals := ti.goalsAfter.toArray.filter (!recorded.contains ·)
      if goals.isEmpty then continue
      recorded := goals.foldl (·.insert ·) recorded
      sites := sites.push {
        pos := ⟨start⟩, endPos := ⟨stop⟩, goals := goals.map (fun g => (ctx, g))
        kind := "unsolved", isTerm := false }
    -- Focused branches may report goals and admit them before the enclosing
    -- `by` snapshot is saved. The diagnostic still carries the open goals.
    if let some context := snapshots.context? then
      -- Diagnostic snapshots can contain identifiers newer than the tactic's generator.
      let context := {context with ngen := {namePrefix := `_eureka_reported_goal}}
      let diagnostics := LocatedInfo.within snapshots.diagnostics bb.idx be.idx (containEnd := false)
      for { start, stop, info := message, .. } in diagnostics do
        checkCancellation cancelTk?
        let mut goals := #[]
        for (ctx, goal) in reportedGoals message.data context do
          if recorded.contains goal || (ctx.mctx.findDecl? goal).isNone then continue
          recorded := recorded.insert goal
          goals := goals.push (ctx, goal)
        unless goals.isEmpty do
          sites := sites.push {
            pos := ⟨start⟩, endPos := ⟨stop⟩, goals
            kind := "unsolved", isTerm := false }
    -- Terms that failed to elaborate (Lean inserted a synthetic sorry with the expected type).
    for { start, stop, info := (ctx, ti, contexts), .. } in terms do
      checkCancellation cancelTk?
      if !ti.expr.isSyntheticSorry then continue
      if byPos.contains start || ti.stx.isOfKind ``Parser.Term.sorry then continue
      let some ty := ti.expectedType? | continue
      if ty.hasSorry then continue
      let (g, mctx) ← ctx.runMetaM ti.lctx do
        let g ← mkSiteGoal ty contexts
        return (g, ← getMCtx)
      byPos := byPos.insert start sites.size
      sites := sites.push {
        pos := ⟨start⟩, endPos := ⟨stop⟩, goals := #[({ ctx with mctx }, g)]
        kind := "unsolved", isTerm := true }
  checkCancellation cancelTk?
  return sites.qsort fun a b => a.pos.idx < b.pos.idx

/-- The sorries and unsolved goals inside a declaration's body. -/
def collectSites (cmd : CmdInfo) (body : Syntax) (extractSorries extractErrors : Bool)
    (cancelTk? : Option IO.CancelToken := none) : IO (Array Site) := do
  checkCancellation cancelTk?
  let (some bb, some be) := (body.getPos?, body.getTailPos?) | return #[]
  let snapshots ← holeSnapshots cmd extractSorries extractErrors cancelTk?
  collectSitesIn snapshots bb be extractSorries extractErrors cancelTk?

private def liftHoles (p : Processed) (la : LiftArgs) (extractSorries extractErrors mergeDuplicates : Bool)
    (decls chosen : Array Decl) (cancelTk? : Option IO.CancelToken) : IO (LiftEdits × Array (String × Bool) × Msgs) := do
  let ta := la.ta
  let src := p.content
  let mut changes : LiftEdits := {}
  let mut tool : Msgs := {}
  let mut lemmaNames : Array (String × Bool) := #[]
  let mut used : Std.HashSet Name := .ofList (decls.toList.map (·.userName))
  let mut cached : Option (Nat × HoleSnapshots) := none
  for d in chosen do
    checkCancellation cancelTk?
    let some body := d.syn.body? | continue
    let (some bb, some be) := (body.getPos?, body.getTailPos?) | continue
    let snapshots ← match cached.filter (·.1 == d.cmd.index) with
      | some (_, snapshots) => pure snapshots
      | none => holeSnapshots d.cmd extractSorries extractErrors cancelTk?
    cached := some (d.cmd.index, snapshots)
    let scopes := proofScopes src body
    let sites ← collectSitesIn snapshots bb be extractSorries extractErrors cancelTk?
    let mut texts : Array String := #[]
    let mut edits : Array Edit := #[]
    let keyword := lemmaKeyword d.cmd.envBefore
    let declLevels := declaredUniverses d
    -- Keep the emitted type and universe arguments for reuse.
    let mut made : Array (Name × Expr × List String) := #[]
    let parentType? := d.name?.bind fun n => (d.env.find? n).map (·.type)
    for site in sites do
      checkCancellation cancelTk?
      if d.generated && !unsharedWrittenProofRange decls d body site.pos.idx site.endPos.idx then
        tool := keepGeneratedSite tool d
        continue
      let mut calls : Array String := #[]
      for (ctx, g) in site.goals do
        checkCancellation cancelTk?
        let full := newLemmaName d (Name.mkSimple site.kind) p.state.env used
        let written := declarationName d.cmd.currNamespace full
        let lifted ← liftGoal ctx g written la.includeWholeContext ta.common.ppOptions
          d.cmd.levelNames (declLevels := declLevels) (destination? := some full.getPrefix)
        match lifted with
        | .error e => tool := tool.warning e
        | .ok l =>
          -- Duplicates: the same statement as an earlier lemma, or as the parent itself.
          let dup? ← runMetaIn p.state.env p.opts do
            if !mergeDuplicates then return none
            if d.syn.isTheorem then
              if let some pt := parentType? then
                if ← isDefEq pt l.type then return some (Name.anonymous, [])
            for (n, t, levelArgs) in made do
              if ← isDefEq t l.type then return some (n, levelArgs)
            return none
          let (called, levelArgs) ← match dup? with
            | some (.anonymous, _) => continue
            | some reused => pure reused
            | none => do
              used := used.insert full
              made := made.push (full, l.type, l.levelArgs)
              texts := texts.push (withProofScopes scopes site.pos s!"{keyword} {l.signature} := sorry")
              lemmaNames := lemmaNames.push (full.toString, d.generated)
              pure (full, l.levelArgs)
          if !la.reconstructCallsite || site.kind != "sorried" then continue
          let ref := callName ctx.env d.cmd.currNamespace called l
          -- Definitionally equal statements can differ in binder visibility and universe parameters.
          let application := { l with levelArgs, explicitCall := l.explicitCall || dup?.isSome }
          calls := calls.push (application.call ref)
      -- A source site can close both data and proof goals. Replace it only
      -- when the reconstructed calls cover every goal at that site.
      if !calls.isEmpty && calls.size == site.goals.size then
        let text :=
          if calls.size == 1 then
            let call := calls[0]!
            if site.isTerm then s!"({call})" else s!"exact {call}"
          else
            let alternatives := "first" ++ String.join (calls.toList.map fun c => s!" | exact {c}")
            if site.isTerm then s!"(by {alternatives})" else s!"({alternatives})"
        edits := edits.push { start := site.pos.idx, stop := site.endPos.idx, text }
    if !texts.isEmpty then edits := edits.push (insertBefore src d texts)
    changes := changes.add d edits
  return (changes, lemmaNames, tool)

def sorry2lemma : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let la ← LiftArgs.parse args
  let extractSorries ← Args.bool args "extract_sorries" true
  let extractErrors ← Args.bool args "extract_errors" true
  let mergeDuplicates ← Args.bool args "merge_duplicates" false
  let ta := la.ta
  let cfg := ta.common.toConfig cancelTk?
  let p ← runProcess base cfg ta.content ta.common.timeoutSeconds
  let decls ← stableGeneratedNames <$> tryIO (collectElaboratedDecls p)
  let chosen ← selectedDecls p ta.sel decls
  let (changes, lemmaNames, tool) ←
    tryLeanIO ta.common.timeoutSeconds (liftHoles p la extractSorries extractErrors mergeDuplicates decls chosen cancelTk?)
  liftResponse base ta cancelTk? p decls changes lemmaNames tool t0

end EurekaEngine
