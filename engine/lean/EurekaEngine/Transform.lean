/-
Eureka Engine: source transformations.

`theorem2lemma`, `theorem2sorry`, `have2sorry`, `rename` and `normalize`. All of them
compute textual edits from the parsed (and, where needed, elaborated) source, apply
them, and optionally re-elaborate the result for fresh `lean_messages`.
-/
import Lean
import EurekaEngine.Compat
import EurekaEngine.Util
import EurekaEngine.Frontend
import EurekaEngine.Decls
import EurekaEngine.ElaboratedDecls
import EurekaEngine.OpenScopes
import EurekaEngine.Verify

open Lean Elab Meta

namespace EurekaEngine

/-- Arguments shared by the transformation tools. -/
structure TransformArgs where
  content : String
  common : CommonArgs
  reparse : Bool
  sel : Selection

def TransformArgs.parse (args : Json) (theoremsOnlyDefault := true) : EngineM TransformArgs := do
  return {
    content := ← Args.str args "content"
    common := ← CommonArgs.parse args
    reparse := ← Args.bool args "reparse" true
    sel := ← Selection.parse args theoremsOnlyDefault }

/-- The selected declarations of a parsed file: all theorems (or all declarations) unless
`names`/`indices` restrict them. -/
def selectedDecls (p : Processed) (sel : Selection) (decls : Array Decl) : EngineM (Array Decl) := do
  if !sel.isActive then
    return decls.filter fun d => (!sel.theoremsOnly || d.syn.isTheorem) && d.syn.kind != "unknown"
  match resolveElaboratedSelection p.inputCtx.fileMap sel decls with
  | .error e => userError e
  | .ok selected => return selected

/-- Run the elaborator for normally parse-only transforms when Lean has to generate a name. -/
private def parseForTransform (base : BaseEnv) (cfg : ProcessConfig) (ta : TransformArgs) :
    EngineM (Processed × Array Decl × Bool) := do
  let parsed ← runProcess base { cfg with elaborate := false } ta.content ta.common.timeoutSeconds
  let decls ← tryIO (collectDecls parsed)
  if ta.sel.requestsReportedInstances && decls.any (·.syn.isAnonymousInstance) then
    let p ← runProcess base cfg ta.content ta.common.timeoutSeconds
    return (p, ← tryIO (collectDecls p), true)
  return (parsed, decls, false)

/-- Build the response of a transformation: the new content, re-elaborated when `reparse`. -/
def transformResponse (base : BaseEnv) (ta : TransformArgs) (cancelTk? : Option IO.CancelToken)
    (original : Processed) (newContent : String) (tool : Msgs) (t0 : Nat)
    (extra : Array (String × Json) := #[]) : EngineM Json := do
  let newContent := if newContent.endsWith "\n" then newContent else newContent ++ "\n"
  let lean ← tryLeanIO ta.common.timeoutSeconds do
    checkCancellation cancelTk?
    if ta.reparse then do
      -- Re-elaborate the transformed output for fresh messages.
      let p' ← process base (ta.common.toConfig cancelTk?) newContent
      p'.leanMessages cancelTk?
    else pure ({} : Msgs)
  let mut tool := tool
  if original.headerSubstituted then
    tool := tool.info "The imports did not match the environment's default header; the default header was substituted (ignore_imports=true)"
  let t1 ← tryIO nowMs
  return Json.mkObj <| [
    ("lean_messages", toJson lean), ("tool_messages", toJson tool), ("content", Json.str newContent),
    ("timings", Json.mkObj [("parse_ms", original.elabMs), ("total_ms", t1 - t0)])] ++ extra.toList

/-! ## theorem2lemma -/

def theorem2lemma : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let ta ← TransformArgs.parse args
  let target ← Args.strD args "target" "lemma"
  if target != "lemma" && target != "theorem" then
    userError s!"invalid args: target: 'lemma' or 'theorem' expected, got '{target}'"
  let (p, decls, _) ← parseForTransform base (ta.common.toConfig cancelTk?) ta
  let chosen ← selectedDecls p ta.sel decls
  let mut edits : Array Edit := #[]
  for d in chosen do
    if !d.syn.isTheorem then continue
    let kw := d.syn.core[0]
    let (some b, some e) := (kw.getPos?, kw.getTailPos?) | continue
    let current := sliceStr p.content b e
    if current != target then edits := edits.push { start := b.idx, stop := e.idx, text := target }
  transformResponse base ta cancelTk? p (applyEdits p.content edits) {} t0

/-! ## have2sorry -/

/-- All `have` nodes (tactic and term) inside a syntax tree, outermost first. -/
partial def haveNodes (stx : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  match stx with
  | .node _ k args =>
    let ks := k.toString
    let isHave := k == ``Parser.Term.have || ks.endsWith "tacticHave_" || ks.endsWith "tacticHave__" ||
      ks.endsWith "Tactic.tacticHave" || ks == "Lean.Parser.Tactic.have"
    let acc := if isHave then acc.push stx else acc
    args.foldl (fun acc a => haveNodes a acc) acc
  | _ => acc

/-- Inside a `have`, the declaration node (`letIdDecl`, `letPatDecl`, `haveIdDecl`, …): the first
descendant whose arguments contain a `:=` atom or a `matchAlts` node. -/
partial def haveDeclNode? (stx : Syntax) : Option Syntax :=
  match stx with
  | .node _ _ args =>
    if args.any (fun a => a.isAtom && a.getAtomVal == ":=") || args.any (·.isOfKind ``Parser.Term.matchAlts) then
      some stx
    else
      args.findSome? haveDeclNode?
  | _ => none

/-- Does the have declaration node state a type (`optType` / `typeSpec` present)? -/
def haveHasType (declNode : Syntax) : Bool :=
  declNode.getArgs.any fun a =>
    a.isOfKind ``Parser.Term.typeSpec || (a.isOfKind ``Parser.Term.optType && a.getNumArgs > 0 && a[0].getNumArgs > 0) ||
    (a.getKind == nullKind && a.getNumArgs > 0 && a[0].isOfKind ``Parser.Term.typeSpec)

private abbrev HaveTermInfo := ContextInfo × TermInfo × List MetavarContext
private abbrev HaveTermRange := Option Nat × Option Nat
private abbrev HaveTermIndex := Std.HashMap HaveTermRange (Array HaveTermInfo)

private def haveTermRange (stx : Syntax) : HaveTermRange :=
  (stx.getPos?.map (·.idx), stx.getTailPos?.map (·.idx))

/-- Keep the tree order of the snapshots when a tactic elaborates one source range more than once. -/
private def indexHaveTermInfos (cmd : CmdInfo) (cancelTk? : Option IO.CancelToken) :
    IO HaveTermIndex := do
  checkCancellation cancelTk?
  let mut index := {}
  for term@(_, info, _) in termInfosWithTacticContexts cmd do
    checkCancellation cancelTk?
    unless info.isBinder do
      let range := haveTermRange info.stx
      -- Reuse the array when tactics elaborate one range across many branches.
      index := index.alter range fun terms => some ((terms.getD #[]).push term)
  return index

private def isHaveHole (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Term.hole || stx.isOfKind ``Parser.Term.syntheticHole

private partial def haveHoles (acc : Array Syntax) (stx : Syntax) : Array Syntax :=
  if isHaveHole stx then acc.push stx else stx.getArgs.foldl haveHoles acc

private def haveTermInfosAt (terms : Array HaveTermInfo) (stx : Syntax) : Array HaveTermInfo :=
  let range := haveTermRange stx
  terms.filter fun (_, ti, _) => !ti.isBinder && haveTermRange ti.stx == range

/-- A single source site may be elaborated in multiple branches of a tactic. -/
private def renderHaveTerm (terms : Array HaveTermInfo) (ppOpts : Options)
    (infer := false) (cancelTk? : Option IO.CancelToken := none) : IO (Except String String) := do
  let mut text? := none
  for (ctx, ti, contexts) in terms do
    checkCancellation cancelTk?
    let rendered ← (ctx.runMetaM ti.lctx do
      let expr ← if infer then inferType ti.expr else pure ti.expr
      let expr ← instantiateAtSite expr contexts
      if expr.hasMVar || expr.hasSorry then return none
      return some (← withOptions (fun o => mergeOptions o ppOpts)
        (ppExpr (annotateNumeralTypes expr))).pretty).toBaseIO
    checkCancellation cancelTk?
    let some text := rendered.toOption.join | return .error "its inferred type could not be recovered"
    if text?.any (· != text) then return .error "it has different inferred types at the same source site"
    text? := some text
  let some text := text? | return .error "its inferred type could not be recovered"
  return .ok text

private def inferredHaveBinderNames (binder : Syntax) : Array Syntax :=
  if binder.isIdent || binder.isOfKind ``Parser.Term.hole then #[binder]
  else if binder[2].getNumArgs != 0 then #[]
  else if (binder.isOfKind ``Parser.Term.explicitBinder && binder[3].getNumArgs == 0) ||
      binder.isOfKind ``Parser.Term.implicitBinder || binder.isOfKind ``Parser.Term.strictImplicitBinder then
    binder[1].getArgs
  else #[]

/-- An untyped binder group can infer a different type for each name. -/
private def annotateHaveBinder (src : String) (termsAt : Syntax → Array HaveTermInfo)
    (ppOpts : Options) (binder : Syntax) (names : Array Syntax)
    (cancelTk? : Option IO.CancelToken := none) : IO (Except String (Array Edit)) := do
  let single := names[0]? == some binder
  let (opening, closing) :=
    if binder.isOfKind ``Parser.Term.implicitBinder then ("{", "}")
    else if binder.isOfKind ``Parser.Term.strictImplicitBinder then ("⦃", "⦄")
    else ("(", ")")
  let mut edits := #[]
  if !single then
    let some closer := binder.getArgs.back? | return .error "a binder's range could not be recovered"
    for bracket in #[binder[0], closer] do
      let (some b, some e) := (bracket.getPos?, bracket.getTailPos?)
        | return .error "a binder's range could not be recovered"
      edits := edits.push ⟨b.idx, e.idx, ""⟩
  for name in names do
    let (some b, some e) := (name.getPos?, name.getTailPos?)
      | return .error "a binder's range could not be recovered"
    let candidates := (termsAt name).filter fun (_, ti, _) => isHaveHole ti.stx
    match ← renderHaveTerm candidates ppOpts (cancelTk? := cancelTk?) with
    | .ok type => edits := edits.push ⟨b.idx, e.idx, opening ++ sliceStr src b e ++ " : " ++ type ++ closing⟩
    | .error reason => return .error reason
  return .ok edits

private def haveSorryEditsWith (src : String) (haveStx : Syntax) (ppOpts : Options)
    (getTermsAt : IO (Syntax → Array HaveTermInfo)) (cancelTk? : Option IO.CancelToken) :
    IO (Array Edit × Option String) := do
  checkCancellation cancelTk?
  let some decl := haveDeclNode? haveStx | return (#[], some "have without a body")
  let args := decl.getArgs
  let some index := args.findIdx? (fun stx =>
    (stx.isAtom && stx.getAtomVal == ":=") || stx.isOfKind ``Parser.Term.matchAlts)
    | return (#[], none)
  let body := args[index]!
  let assigned := body.isAtom
  let (some begin, some stop) := (body.getPos?, decl.getTailPos?) | return (#[], none)
  let keep (reason : String) : Array Edit × Option String :=
    let pos := (FileMap.ofString src).toPosition (haveStx.getPos?.getD begin)
    (#[], some s!"have at line {pos.line} was kept because {reason}")
  let typed := haveHasType decl
  let holes := (args.extract 1 index).foldl haveHoles #[]
  let binders := decl[1].getArgs.filterMap fun binder =>
    let names := inferredHaveBinderNames binder
    if names.isEmpty then none else some (binder, names)
  let termsAt ← if typed && holes.isEmpty && binders.isEmpty then pure (fun _ => #[]) else getTermsAt
  let mut edits := #[]
  for (binder, names) in binders do
    match ← annotateHaveBinder src termsAt ppOpts binder names cancelTk? with
    | .ok annotated => edits := edits ++ annotated
    | .error reason => return keep reason
  for hole in holes do
    let candidates := (termsAt hole).filter fun (_, ti, _) => ti.stx.getKind == hole.getKind
    -- Anonymous binders and pattern wildcards can have the same spelling.
    if candidates.isEmpty then continue
    let (some b, some e) := (hole.getPos?, hole.getTailPos?) | continue
    match ← renderHaveTerm candidates ppOpts (cancelTk? := cancelTk?) with
    | .ok text => edits := edits.push ⟨b.idx, e.idx, "(" ++ text ++ ")"⟩
    | .error reason => return keep reason
  let edit ← if typed then
    if assigned then
      let some assignEnd := body.getTailPos? | return (#[], none)
      pure ⟨assignEnd.idx, stop.idx, " sorry"⟩
    else pure ⟨begin.idx, stop.idx, ":= sorry"⟩
  else
    -- Lean records the omitted result type on the binding's head, including
    -- for equation-style bindings where the alternatives have no term info.
    let inferred := (termsAt decl[0]).filter fun (_, ti, _) => isHaveHole ti.stx
    let type ← if !inferred.isEmpty || !assigned then
      renderHaveTerm inferred ppOpts (cancelTk? := cancelTk?)
    else
      let value := args[index + 1]!
      let candidates := termsAt value
      let exact := candidates.filter fun (_, ti, _) => ti.stx.getKind == value.getKind
      renderHaveTerm (if exact.isEmpty then candidates else exact) ppOpts true cancelTk?
    match type with
    | .ok text => pure ⟨begin.idx, stop.idx, s!": {text} := sorry"⟩
    | .error reason => return keep reason
  return (edits.push edit, none)

/-- Preserve type information that was inferred from the body before replacing it with `sorry`. -/
def haveSorryEdits (src : String) (cmd : CmdInfo) (haveStx : Syntax)
    (ppOpts : Options) : IO (Array Edit × Option String) :=
  haveSorryEditsWith src haveStx ppOpts (do
    let index ← indexHaveTermInfos cmd none
    return fun stx => index.getD (haveTermRange stx) #[]) none

partial def usesWrittenRange (edit : Edit) (stx : Syntax) : Bool :=
  let overlaps (info : SourceInfo) :=
    match info with
    | .original .. =>
      match info.getPos?, info.getTailPos? with
      | some start, some stop => start.idx < edit.stop && edit.start < stop.idx
      | _, _ => false
    | _ => false
  match stx with
  | .node info _ children => overlaps info || children.any (usesWrittenRange edit)
  | .atom info _ | .ident info .. => overlaps info
  | .missing => false

/-- Compare the declarations emitted by every changed macro invocation. -/
def generatedDeclarationChange (before after : Processed) (decls : Array Decl)
    (commands : Std.HashSet Nat) (rejectErrors := true)
    (updatedCommands := commands) : IO (Option String) := do
  let original ← requiredDecls before (decls.filter fun d => commands.contains d.cmd.index)
  let updated ← stableGeneratedNames <$> collectElaboratedDecls after
  let actual ← requiredDecls after (updated.filter fun d => updatedCommands.contains d.cmd.index)
  if original.map (·.decl.userName) != actual.map (·.decl.userName) then
    return some "an invocation produced different declarations"
  for (expected, candidate) in original.zip actual do
    if rejectErrors && candidate.decl.cmd.messages.any (·.severity == .error) then
      return some s!"the invocation for '{expected.decl.userName}' did not elaborate"
    let errors ← compareDecl after.state.env after.opts true #[] expected (some candidate) false
    if let some error := errors[0]? then return some error
  return none

private partial def containsWrittenRange (cmd : CmdInfo) (start stop : Nat) (stx : Syntax) : Bool :=
  ((invocationRange cmd stx).any fun (b, e) => b ≤ start && stop ≤ e) ||
    stx.getArgs.any (containsWrittenRange cmd start stop)

/-- Require a range inside the invocation's written proof that only supplies this declaration's proof. -/
def unsharedWrittenProofRange (decls : Array Decl) (d : Decl) (body : Syntax) (start stop : Nat) : Bool :=
  let range : Edit := ⟨start, stop, ""⟩
  start < stop && containsWrittenRange d.cmd start stop body &&
    !d.syn.sig?.any (usesWrittenRange range) &&
    !decls.any (fun peer => peer.cmd.index == d.cmd.index && peer.name? != d.name? &&
      usesWrittenRange range peer.syn.decl)

private def writtenHaveSite (d : Decl) (stx : Syntax) : Option (Nat × Nat) :=
  (haveDeclNode? stx).bind (invocationRange d.cmd)

private def generatedErasureProblem (base : BaseEnv) (cfg : ProcessConfig) (ta : TransformArgs)
    (before : Processed) (decls : Array Decl) (commands : Std.HashSet Nat) (content : String) :
    EngineM (Option String) := do
  let checking := { cfg with
    skipEvaluations := true
    mathlibOptions := false
    runEnvLinters := false
    globalOptions := buildOptions cfg }
  let checked ← runProcess base checking content ta.common.timeoutSeconds
  tryIO (generatedDeclarationChange before checked decls commands)

private def sharesUnselectedHave (decls chosen : Array Decl) (d : Decl) (site : Nat × Nat) : Bool :=
  let range : Edit := ⟨site.1, site.2, ""⟩
  decls.any fun peer =>
    peer.cmd.index == d.cmd.index && usesWrittenRange range peer.syn.decl &&
      (peer.syn.sig?.any (usesWrittenRange range) ||
        !chosen.any (·.userName == peer.userName) ||
        !peer.syn.body?.any (fun body =>
          (haveNodes body).any (fun stx => writtenHaveSite peer stx == some site)))

def have2sorry : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let ta ← TransformArgs.parse args
  let cfg := ta.common.toConfig cancelTk?
  let p ← runProcess base cfg ta.content ta.common.timeoutSeconds
  let decls ← stableGeneratedNames <$> tryIO (collectElaboratedDecls p)
  let chosen ← selectedDecls p ta.sel decls
  -- Members of one command are adjacent in the selection.
  let lastIndex ← tryIO (IO.mkRef (none : Option (Nat × HaveTermIndex)))
  let mut edits : Array Edit := #[]
  let mut generatedEdits : Array Edit := #[]
  let mut generatedCommands : Std.HashSet Nat := {}
  let mut tool : Msgs := {}
  for d in chosen do
    tryLeanIO ta.common.timeoutSeconds (checkCancellation cancelTk?)
    let some body := d.syn.body? | continue
    let termsAt : IO (Syntax → Array HaveTermInfo) := do
      let saved := (← lastIndex.get).filter (·.1 == d.cmd.index)
      let index ← if let some (_, index) := saved then pure index else do
        let index ← indexHaveTermInfos d.cmd cancelTk?
        lastIndex.set (some (d.cmd.index, index))
        pure index
      return fun stx => index.getD (haveTermRange stx) #[]
    let mut bindingEnd := 0
    for h in haveNodes body do
      tryLeanIO ta.common.timeoutSeconds (checkCancellation cancelTk?)
      -- Nodes arrive in source order. Keep the binders and type of an erased
      -- binding intact, then resume at the continuation after its value.
      if let some pos := h.getPos? then
        if pos.idx < bindingEnd then continue
      let site := if d.generated then writtenHaveSite d h else none
      if d.generated && site.isNone then continue
      if let some range := site then
        if sharesUnselectedHave decls chosen d range then
          tool := tool.warning s!"A have in '{d.userName}' was kept because its macro argument supplies another declaration"
          bindingEnd := range.2
          continue
      let (changes, warn?) ← tryLeanIO ta.common.timeoutSeconds <|
        haveSorryEditsWith p.content h ta.common.ppOptions termsAt cancelTk?
      if let some e := changes.back? then
        if d.generated then
          let some (start, stop) := site | continue
          unless changes.all (fun edit => start ≤ edit.start && edit.stop ≤ stop) do continue
          for change in changes do
            unless generatedEdits.any (fun prior =>
                prior.start == change.start && prior.stop == change.stop && prior.text == change.text) do
              generatedEdits := generatedEdits.push change
          generatedCommands := generatedCommands.insert d.cmd.index
        else
          edits := edits ++ changes
        bindingEnd := e.stop
      if let some w := warn? then
        tool := tool.warning w
        if let some tail := (haveDeclNode? h).bind Syntax.getTailPos? then bindingEnd := tail.idx
  if ta.reparse && !generatedEdits.isEmpty then
    let proposed := applyEdits p.content (edits ++ generatedEdits)
    if let some problem ← generatedErasureProblem base cfg ta p decls generatedCommands proposed then
      tool := tool.warning s!"The generated proofs were kept because {problem}"
      generatedEdits := #[]
  transformResponse base ta cancelTk? p (applyEdits p.content (edits ++ generatedEdits)) tool t0

/-! ## theorem2sorry -/

private def attachedWhere? (body : Syntax) : Option (Syntax × RawPos) :=
  (attachedWherePart? body).map fun (part, prior) => (part[0], prior)

/-- Edit replacing the body of a declaration by `:= sorry`. -/
def sorryBodyEdit (src : String) (d : Decl) : Option Edit := do
  let body ← d.syn.body?
  let b ← body.getPos?
  let e ← (attachedWhere? body).map Prod.snd <|> body.getTailPos?
  let _ := src
  return { start := b.idx, stop := e.idx, text := ":= sorry" }

private def omittedResult (d : Decl) : Bool :=
  d.syn.sig?.any fun sig => sig.isOfKind ``Parser.Command.optDeclSig && sig[1].getNumArgs == 0

private def inferredErasureResult (terms : Array HaveTermInfo) (body : Syntax) (opts : Options) :
    IO (Option String) := do
  -- The declaration's result hole precedes other holes on this span, including
  -- the result of any equation compiler elaboration.
  for (ctx, ti, _) in terms do
    unless ti.stx.isOfKind ``Parser.Term.hole && ti.stx.getRange? == body.getRange? do continue
    return ← ctx.runMetaM ti.lctx do
      let ty ← instantiateMVars ti.expr
      if ty.hasExprMVar || ty.hasSorry then return none
      let printed ← withOptions (fun o => mergeOptions o opts) (ppExpr (annotateNumeralTypes ty))
      return some printed.pretty
  return none

private def erasedBinderEdits (src : String) (terms : Array HaveTermInfo) (opts : Options)
    (binders : Syntax) : IO (Except String (Array Edit)) := do
  let mut edits := #[]
  for binder in binders.getArgs do
    let names := inferredHaveBinderNames binder
    if !names.isEmpty then
      match ← annotateHaveBinder src (haveTermInfosAt terms) opts binder names with
      | .ok annotated => edits := edits ++ annotated
      | .error reason => return .error reason
    else
      for hole in haveHoles #[] binder[2] do
        let candidates := (haveTermInfosAt terms hole).filter fun (_, ti, _) => isHaveHole ti.stx
        let (some b, some e) := (hole.getPos?, hole.getTailPos?)
          | return .error "a binder's range could not be recovered"
        match ← renderHaveTerm candidates opts with
        | .ok ty => edits := edits.push ⟨b.idx, e.idx, "(" ++ ty ++ ")"⟩
        | .error reason => return .error reason
  return .ok edits

private def mayCaptureSectionVars (d : Decl) : Bool :=
  d.cmd.hasSectionVars && !d.syn.isTheorem && d.syn.kind != "example"

/-- Distinguish shadowed section variables by tracking their elaborated identities. -/
private def sectionLocalCandidates (lctx : LocalContext) (locals : Array FVarId) (signature : CollectFVars.State)
    (aux : FVarId) (terms : Array HaveTermInfo) (type : Expr) (numParams : Nat) : MetaM (Option (Array FVarId)) := do
  let nameOf := fun id => (lctx.get! id).userName
  let mut repeated : Std.HashSet Name := {}
  let mut seen : Std.HashSet Name := {}
  for id in locals do
    let name := nameOf id
    if seen.contains name then repeated := repeated.insert name
    seen := seen.insert name
  if repeated.isEmpty || numParams == 0 then return some locals
  let observed := terms.foldl (init := signature) fun acc (_, term, _) =>
    if term.isBinder || !term.lctx.auxDeclToFullName.contains aux then acc else
      ((collectFVars {} term.expr).fvarIds.filter locals.contains).foldl (·.add ·) acc
  let observed ← observed.addDependencies
  let usable := locals.filter fun id =>
    !repeated.contains (nameOf id) || observed.fvarSet.contains id
  let mut remaining := type
  let mut expected : Std.HashMap Name Nat := {}
  for _ in [:numParams] do
    let .forallE name _ body _ := remaining.consumeMData | return none
    expected := expected.insert name (expected.getD name 0 + 1)
    remaining := body
  for name in repeated.toList do
    if let some count := expected[name]? then
      unless (usable.filter (fun id => nameOf id == name)).size == count do return none
  return some usable

/-- The auxiliary recursive binding has the signature before Lean adds section parameters.
Recover the generalized prefix from the original constant and its body context. -/
private def sectionErasureRefs (d : Decl) (terms : Array HaveTermInfo) (edit : Edit) :
    IO (Except String (Array String × Bool)) := do
  let unavailable := "its section parameters could not be recovered"
  let some name := d.name? | return .error unavailable
  let some constant := d.env.find? name | return .error unavailable
  for (ctx, ti, contexts) in terms do
    let (some b, some e) := (ti.stx.getPos?, ti.stx.getTailPos?) | continue
    unless edit.start ≤ b.idx && e.idx ≤ edit.stop && !isHaveHole ti.stx do continue
    let entry := ti.lctx.auxDeclToFullName.toList.find? fun (_, n) => n == name
    let some (aux, _) := entry | continue
    let result ← (ctx.runMetaM ti.lctx do
      let localType ← instantiateAtSite (ti.lctx.get! aux).type contexts
      if localType.hasExprMVar then return none
      let count := constant.type.getNumHeadForalls - localType.getNumHeadForalls
      let locals := ti.lctx.getFVarIds.takeWhile fun id => !ti.lctx.auxDeclToFullName.contains id
      let fromSignature ← (collectFVars {} localType).addDependencies
      let some locals ← sectionLocalCandidates ti.lctx locals fromSignature aux terms constant.type count
        | return none
      let mut generalized := constant.type
      let mut matched := 0
      let mut retain := #[]
      for id in locals do
        if matched == count then break
        let .forallE binder ty body mode := generalized.consumeMData | return none
        let decl := ti.lctx.get! id
        unless decl.userName == binder && decl.binderInfo == mode do continue
        unless ← isDefEq decl.type ty do continue
        generalized := body.instantiate1 (.fvar id)
        matched := matched + 1
        unless fromSignature.fvarSet.contains id do
          retain := retain.push id
      unless matched == count && (← isDefEq generalized localType) do return none
      if retain.isEmpty then return some (#[], false)
      let tokens := Parser.getTokenTable ctx.env
      let direct := (retain.mapM ti.lctx.getRoundtrippingUserName?).filter
        (·.all (!·.hasMacroScopes))
      let (names, expose) ← if let some names := direct then pure (names, false) else
        withExposedNames do
          let lctx ← getLCtx
          pure (retain.map (fun id => (lctx.get! id).userName), true)
      return some (names.map (nameInSource · tokens), expose)).toBaseIO
    if let .ok (some refs) := result then return .ok refs
  return .error unavailable

private def declaredLevelParams (d : Decl) : List Name :=
  match d.syn.declId? with
  | some id => ((expandDeclIdCore id).2[1].getArgs.getEvenElems.map Syntax.getId).toList
  | none => []

private def bodyLevelParams (d : Decl) : List Name :=
  let written := declaredLevelParams d
  match d.name?.bind d.env.find? with
  | some info =>
    let typeLevels := (collectLevelParams {} info.type).params
    let levels := info.levelParams ++ written.filter (!info.levelParams.contains ·)
    levels.filter (!typeLevels.contains ·)
  | none => written

/-- Scoped variables can introduce universe parameters through their binder types. -/
private partial def introducesUniverseParams (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Command.universe ||
    stx.isOfKind ``Parser.Command.variable ||
    (stx.isOfKind ``Parser.Command.in && (introducesUniverseParams stx[0] || introducesUniverseParams stx[2]))

private def inferredErasureEdits (src : String) (d : Decl) (edit : Edit)
    (opts : Options) : IO (Except String (Array Edit)) := do
  let some body := d.syn.body? | return .ok #[edit]
  let hasLevels := (d.name?.bind d.env.find?).any (fun info => !info.levelParams.isEmpty)
  let opts := if hasLevels then opts.setBool `pp.universes true else opts
  let terms := termInfosWithTacticContexts d.cmd
  let infer (stx : Syntax) :=
    renderHaveTerm ((haveTermInfosAt terms stx).filter fun (_, ti, _) => isHaveHole ti.stx) opts
  let sectionRefs ← if mayCaptureSectionVars d then sectionErasureRefs d terms edit
    else pure (.ok (#[], false))
  let .ok (sectionRefs, expose) := sectionRefs | return sectionRefs.map fun _ => #[]
  let tokens := Parser.getTokenTable d.cmd.envBefore
  let levelRefs := (bodyLevelParams d).toArray.map (fun name => "Sort " ++ nameInSource name tokens)
  -- Let bindings retain dependencies without changing the declaration's signature.
  let refs := (sectionRefs ++ levelRefs).foldl (fun text ref => text ++ "let _ := " ++ ref ++ "; ") ""
  let placeholder := if refs.isEmpty then "sorry" else if expose then
    "(by expose_names; " ++ refs ++ "exact sorry)" else "(" ++ refs ++ "sorry)"
  let mut edits : Array Edit := #[]
  let mut bodyEdit := { edit with text := ":= " ++ placeholder }
  if omittedResult d then
    let some ty ← inferredErasureResult terms body opts
      | return .error "its inferred result type could not be recovered"
    bodyEdit := { edit with text := ": " ++ ty ++ " := " ++ placeholder }
    if let some sig := d.syn.sig? then
      match ← erasedBinderEdits src terms opts sig[0] with
      | .ok annotated => edits := edits ++ annotated
      | .error reason => return .error reason
  if let some (helpers, _) := attachedWhere? body then
    for entry in helpers[1].getArgs do
      unless entry.isOfKind ``Parser.Term.letRecDecl do continue
      let decl := entry[2][0]
      unless decl.isOfKind ``Parser.Term.letIdDecl || decl.isOfKind ``Parser.Term.letEqnsDecl do
        continue
      match ← erasedBinderEdits src terms opts decl[1] with
      | .ok annotated => edits := edits ++ annotated
      | .error reason => return .error reason
      if decl[2].getNumArgs == 0 then
        -- A where helper's result type hole is on its name, not on its body.
        let some stop := decl[1].getTailPos? <|> decl[0].getTailPos?
          | return .error "a helper's range could not be recovered"
        match ← infer decl[0] with
        | .ok ty => edits := edits.push ⟨stop.idx, stop.idx, " : " ++ ty⟩
        | .error reason => return .error reason
  return .ok (edits.push bodyEdit)

/-- A proof expression that the macro took directly from its invocation. -/
private def writtenMacroProof (d : Decl) : Option Edit := do
  guard d.generated
  let body ← d.syn.body?
  guard (body.isOfKind ``Parser.Command.declValSimple)
  let proof := body[1]
  let (start, stop) ← invocationRange d.cmd proof
  return ⟨start, stop, "sorry"⟩

private def generatedErasureEdit (d : Decl) : Option Edit := do
  guard (d.syn.isTheorem && !omittedResult d && (bodyLevelParams d).isEmpty)
  let sig ← d.syn.sig?
  let edit ← writtenMacroProof d
  guard (sig[0].getArgs.all (fun binder => (inferredHaveBinderNames binder).isEmpty) &&
    (haveHoles #[] sig).isEmpty && (d.syn.body?.bind attachedWhere?).isNone && !usesWrittenRange edit sig)
  return edit

def theorem2sorry : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let ta ← TransformArgs.parse args
  let cfg := ta.common.toConfig cancelTk?
  let signatureNeedsTypes (d : Decl) :=
    omittedResult d || (d.syn.body?.bind attachedWhere?).isSome || mayCaptureSectionVars d
  let elaborateOriginal (skipEvaluations := false) : EngineM (Processed × Array Decl × Array Decl) := do
    let typed ← runProcess base { cfg with skipEvaluations } ta.content ta.common.timeoutSeconds
    let decls ← stableGeneratedNames <$> tryIO (collectElaboratedDecls typed)
    return (typed, decls, ← selectedDecls typed ta.sel decls)
  let (p, decls, chosen) ← if !ta.sel.theoremsOnly then elaborateOriginal else do
    let (parsed, decls, typed) ← parseForTransform base cfg ta
    if typed then
      let decls ← stableGeneratedNames <$> tryIO (collectElaboratedDecls parsed)
      pure (parsed, decls, ← selectedDecls parsed ta.sel decls)
    else do
      let expanded ← discoverExpandedDeclarations base cfg parsed ta.content ta.common.timeoutSeconds
      if expanded.any (fun (_, declarations) => declarations.any (·.generated)) then
        elaborateOriginal true
      else do
        let firstLevelCommand := parsed.cmds.find? (introducesUniverseParams ·.stx)
        let needsOriginal (d : Decl) :=
          signatureNeedsTypes d || !(declaredLevelParams d).isEmpty ||
            firstLevelCommand.any (fun cmd => cmd.index ≤ d.cmd.index)
        -- Elaborating the source can make additional scoped names available for selection.
        match ← tryIO (selectedDecls parsed ta.sel decls).run with
        | .ok chosen => if chosen.any needsOriginal then elaborateOriginal else pure (parsed, decls, chosen)
        | .error err =>
          if firstLevelCommand.isSome || decls.any needsOriginal then elaborateOriginal else throw err
  let mut edits : Array Edit := #[]
  let mut generatedEdits : Array Edit := #[]
  let mut generatedCommands : Std.HashSet Nat := {}
  let mut tool : Msgs := {}
  let eligible := chosen.filterMap fun d => (generatedErasureEdit d).map fun edit => (d.userName, edit)
  for d in chosen do
    if d.syn.kind == "axiom" || d.syn.kind == "inductive" || d.syn.kind == "structure" ||
       d.syn.kind == "class" || d.syn.kind == "class inductive" then continue
    if d.generated then
      let some (_, edit) := eligible.find? (fun entry => entry.1 == d.userName)
        | tool := tool.warning s!"The body of '{d.userName}' was kept because its proof or signature cannot be edited at the invocation"
          continue
      let shared := decls.any fun peer =>
        peer.cmd.index == d.cmd.index && usesWrittenRange edit peer.syn.decl &&
          !eligible.any (fun (name, other) =>
            name == peer.userName && other.start == edit.start && other.stop == edit.stop)
      if shared then
        tool := tool.warning s!"The body of '{d.userName}' was kept because its macro argument supplies another proof"
        continue
      if !generatedEdits.any (fun e => e.start == edit.start && e.stop == edit.stop) then
        generatedEdits := generatedEdits.push edit
      generatedCommands := generatedCommands.insert d.cmd.index
      continue
    let some e := sorryBodyEdit p.content d | continue
    if signatureNeedsTypes d || !(bodyLevelParams d).isEmpty then
      let changes ← tryIO (inferredErasureEdits p.content d e ta.common.ppOptions)
      match changes with
      | .ok delta => edits := edits ++ delta
      | .error reason => tool := tool.warning s!"The body of '{d.userName}' was kept because {reason}"
    else
      edits := edits.push e
  if ta.reparse && !generatedEdits.isEmpty then
    let proposed := applyEdits p.content (edits ++ generatedEdits)
    if let some change ← generatedErasureProblem base cfg ta p decls generatedCommands proposed then
      tool := tool.warning s!"The generated proofs were kept because {change}"
      generatedEdits := #[]
  transformResponse base ta cancelTk? p (applyEdits p.content (edits ++ generatedEdits)) tool t0

/-! ## rename -/

private structure RecursiveRef where
  ctx : ContextInfo
  id : FVarId
  command : Syntax

private structure ConstantRef where
  start : RawPos
  stop : RawPos
  written : Name
  target : Name
  currNamespace : Name
  openDecls : List OpenDecl
  env : Environment
  /-- Only ordinary term references resolve against local hypotheses. -/
  locals : Option LocalContext
  recursive? : Option RecursiveRef := none
  aliasFields? : Option (List String) := none
  /-- The full source identifier when Lean gave its base a shorter span. -/
  enclosingIdent? : Option Name := none

/-- How much of a written identifier names the constant before any field projections. -/
private def constantStem (written target : Name) : Nat := Id.run do
  let w := written.components
  let cs := target.components
  let mut k := 0
  for i in [1 : min w.length cs.length + 1] do
    if w.take i == cs.drop (cs.length - i) then k := i
  return k

private def constantAt? (ti : TermInfo) : Option Name := do
  match ti.expr.getAppFn with
  | .const c _ => some c
  | .fvar id =>
    -- Recursive declarations are free variables while their bodies elaborate.
    guard (← ti.lctx.find? id).isAuxDecl
    ti.lctx.auxDeclToFullName.toList.lookup id
  | _ => none

-- The identifiers listed by open/export are relative to the specified
-- namespace, even when the surrounding declaration has local hypotheses.
private partial def namespaceSelectors (s : Syntax) (acc : Array (RawPos × RawPos) := #[]) : Array (RawPos × RawPos) :=
  if [``Parser.Command.«export», ``Parser.Command.openOnly, ``Parser.Command.openHiding,
      ``Parser.Command.openRenaming].contains s.getKind then
    match s.getPos?, s.getTailPos? with
    | some b, some e => acc.push (b, e)
    | _, _ => acc
  else s.getArgs.foldl (fun xs child => namespaceSelectors child xs) acc

private def collectConstantRefs (p : Processed) (decls : Array Decl)
    (forExpansion := false) (sourceOnly := false) : Array ConstantRef := Id.run do
  let mut out := #[]
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for cmd in p.cmds do
    let selectors := namespaceSelectors cmd.stx
    let mut identifiers : Std.HashMap Nat (RawPos × Name) := {}
    for (ctx, ti) in termInfos cmd do
      let .ident _ raw id _ := ti.stx | continue
      if ti.isBinder then continue
      let (some b, some e) := (ti.stx.getPos?, ti.stx.getTailPos?) | continue
      let written := id.eraseMacroScopes
      let matchesSource := raw.toString == sliceStr p.content b e
      let enclosing := identifiers[b.idx]?.filter (fun (stop, _) => e < stop)
      if sourceOnly && matchesSource && enclosing.isNone then
        identifiers := identifiers.insert b.idx (e, written)
      let some c := constantAt? ti | continue
      if c == ``sorryAx then continue
      -- Lean attaches dummy constants to parser category names for editor navigation.
      if (`Lean.Parser.Category).isPrefixOf c then continue
      if seen.contains (b.idx, e.idx) then continue
      let inSelector := selectors.any fun (start, stop) => start.idx ≤ b.idx && e.idx ≤ stop.idx
      if forExpansion && inSelector then continue
      -- A macro expansion may report a reference at the span of the macro call.
      if (forExpansion || sourceOnly) && !matchesSource then continue
      -- For old.fst the reference to old owns the edit. The projection
      -- elaborator can attach another constant to the same span.
      let w := written.replacePrefix `_root_ .anonymous
      let stem := constantStem w (userFacingName c)
      let needsResolution := if forExpansion then stem == 0 else stem < w.getNumParts
      let aliasFields? :=
        if !inSelector && needsResolution && (forExpansion || matchesSource) then
          -- A local `open … renaming …` keeps its chosen spelling when the source selector changes.
          let explicitAlias := !forExpansion && ctx.openDecls.any fun
            | .explicit alias target => alias.isPrefixOf w && target == c
            | _ => false
          if explicitAlias then none
          else (resolveGlobalNameCompat ctx.env ctx.currNamespace ctx.openDecls written).findSome?
            fun (target, fields) =>
              if target == c && stem + fields.length != w.getNumParts then some fields else none
        else none
      if stem == 0 && aliasFields?.isNone then continue
      seen := seen.insert (b.idx, e.idx)
      out := out.push {
        start := b, stop := e, written, target := c, currNamespace := ctx.currNamespace
        openDecls := ctx.openDecls, env := ctx.env, locals := if inSelector then none else some ti.lctx
        recursive? := ti.expr.getAppFn.fvarId?.map fun id => ⟨ctx, id, cmd.stx⟩, aliasFields?
        enclosingIdent? := enclosing.map Prod.snd }
  for d in decls do
    let some n := d.name? | continue
    let some declId := d.syn.declId? | continue
    let id := declId[0]
    let (some b, some e) := (id.getPos?, id.getTailPos?) | continue
    if seen.contains (b.idx, e.idx) then continue
    seen := seen.insert (b.idx, e.idx)
    out := out.push ⟨b, e, id.getId.eraseMacroScopes, userFacingName n, d.cmd.currNamespace,
      d.cmd.openDecls, d.cmd.envBefore, none, none, none, none⟩
  return out

/-- Locations, written names and resolved targets of constant references and declaration identifiers. -/
def constantReferences (p : Processed) (decls : Array Decl) : Array (RawPos × RawPos × Name × Name) :=
  (collectConstantRefs p decls).map fun r => (r.start, r.stop, r.written, r.target)

private def rewrittenName (written c c' : Name) (fullName : Bool) : Name := Id.run do
  let k := constantStem written c
  if k == 0 then return c'
  let cs := c.components
  let cs' := c'.components
  let prefixSame := cs'.length ≥ k && cs.take (cs.length - k) == cs'.take (cs'.length - k)
  let head := if prefixSame && !fullName then cs'.drop (cs'.length - k) else cs'
  return (head ++ written.components.drop k).foldl (· ++ ·) Name.anonymous

/-- Swap the constant's name and keep trailing field components. -/
def rewrittenIdent (written c c' : Name) (fullName := false) : String :=
  (rewrittenName written c c' fullName).toString

/-- Fully qualify the resolved constant and preserve any projections. -/
def expandedIdent (written c : Name) : String :=
  if constantStem written c == 0 then written.toString else rewrittenIdent written c c true

private def copiedReferenceEdit? (destination : Name) (ref : ConstantRef) : Option Edit := do
  guard (ref.currNamespace != destination && ref.recursive?.isNone &&
    !(`_root_).isPrefixOf ref.written)
  let resolve ns := resolveGlobalNameCompat ref.env ns ref.openDecls ref.written
  guard (resolve ref.currNamespace != resolve destination)
  let full := userFacingName ref.target
  let spelling := match ref.aliasFields? with
    | some fields => fields.foldl Name.str full
    | none => rewrittenName ref.written full full true
  let text := nameInSource (`_root_ ++ spelling) (Parser.getTokenTable ref.env)
  return { start := ref.start.idx, stop := ref.stop.idx, text }

/-- Protect written global references when a term is copied into another namespace. -/
def copiedReferenceEdits (p : Processed) (cmd : CmdInfo) (destination : Name) : Array Edit :=
  (collectConstantRefs { p with cmds := #[cmd] } #[] (forExpansion := true)).filterMap
    (copiedReferenceEdit? destination)

/-- The written global references in a command, indexed by source range. -/
structure CopiedReferences where private mk ::
  private index : Array (LocatedInfo ConstantRef)

def CopiedReferences.collect (p : Processed) (cmd : CmdInfo) : CopiedReferences :=
  let refs := collectConstantRefs { p with cmds := #[cmd] } #[] (forExpansion := true)
  ⟨LocatedInfo.index refs fun ref => some (ref.start, ref.stop)⟩

def CopiedReferences.edits (refs : CopiedReferences) (start stop : Nat) (destination : Name) :
    Array Edit :=
  (LocatedInfo.within refs.index start stop).filterMap fun ref =>
    copiedReferenceEdit? destination ref.info

/-- The new name of a constant under a renaming map (prefix-aware: renaming `enum` also renames
`enum.caseA`). -/
def renamedConst (mapping : Array (Name × Name)) (c : Name) : Option Name := Id.run do
  -- Longest matching prefix wins.
  let mut best : Option (Name × Name) := none
  for (old, new) in mapping do
    if old == c || old.isPrefixOf c then
      match best with
      | some (b, _) => if b.getNumParts < old.getNumParts then best := some (old, new)
      | none => best := some (old, new)
  match best with
  | some (old, new) => some (c.replacePrefix old new)
  | none => none

private partial def quotedIdents (stx : Syntax) (found : Array Syntax := #[]) : Array Syntax :=
  if stx.isIdent then found.push stx
  else if stx.isAnyAntiquot || stx.isOfKind hygieneInfoKind then found
  else stx.getArgs.foldl (fun found child => quotedIdents child found) found

/-- Can any name introduced by another document resolve here? Check prefixes
of the written name because a reference can end in field projections. -/
private def mayResolveAddedName (added : Std.HashSet Name) (written currNamespace : Name)
    (openDecls : List OpenDecl) : Bool := Id.run do
  if added.isEmpty then return false
  let mut name := written
  while !name.isAnonymous do
    if added.contains name then return true
    let mut scope := currNamespace
    while !scope.isAnonymous do
      if added.contains (scope ++ name) then return true
      scope := scope.getPrefix
    if openDecls.any (fun
      | .simple ns excluded => !excluded.contains name && added.contains (ns ++ name)
      | .explicit alias target =>
        alias.isPrefixOf name && added.contains (name.replacePrefix alias target)) then return true
    name := name.getPrefix
  return false

/-- Update a quotation's captured declarations without changing the identifier's hygiene.
An identifier with the same spelling may be a binder or field in the generated term.
Splice an ident quotation with the updated capture list to preserve that local lookup. -/
private def quotationRenameEdits (p : Processed) (mapping : Array (Name × Name)) (added : Std.HashSet Name) :
    Array Edit := Id.run do
  let mut edits := #[]
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut stem := "__eurekaQuote"
  while (p.content.splitOn stem).length > 1 ||
      mapping.any (fun (_, dest) => (dest.toString.splitOn stem).length > 1) do
    stem := stem ++ "_"
  let capture := stem ++ "Capture"
  let prelude := s!"(do let {capture} (id : Lean.Ident) (targets : List Lean.Syntax.Preresolved) : " ++
    "Lean.Ident := (match id.raw with | .ident info raw name previous => " ++
    "⟨.ident info raw name (targets ++ previous.filter (fun | .namespace _ => true | _ => false))⟩ " ++
    "| _ => id); "
  for cmd in p.cmds do
    for (ctx, ti) in termInfos cmd do
      let outer := ti.stx
      let quote := if outer.isOfKind ``Parser.Term.precheckedQuot then outer[1] else outer
      unless quote.isQuot && Term.Quotation.hygiene.get ctx.options do continue
      let .original .. := quote.getHeadInfo | continue
      let (some start, some quoteStart, some stop) :=
        (outer.getPos?, quote.getPos?, quote.getTailPos?) | continue
      if seen.contains (quoteStart.idx, stop.idx) then continue
      seen := seen.insert (quoteStart.idx, stop.idx)
      let tokens := Parser.getTokenTable ctx.env
      let mut bindings := ""
      let mut slots : Std.HashMap String String := {}
      let mut positions : Std.HashSet Nat := {}
      for id in quotedIdents quote.getQuotContent do
        let .ident (.original ..) raw written [] := id | continue
        let (some b, some e) := (id.getPos?, id.getTailPos?) | continue
        if positions.contains b.idx || raw.toString != sliceStr p.content b e then continue
        let w := written.eraseMacroScopes
        if (ti.lctx.findFromUserName? w.getRoot).isSome then continue
        let targets := resolveGlobalNameCompat ctx.env ctx.currNamespace ctx.openDecls written
        let renamed := targets.map fun (old, _) =>
          let original := userFacingName old
          (renamedConst mapping original).filter (· != original)
        let protect := !targets.isEmpty && !(Name.isPrefixOf `_root_ w) &&
          (mayResolveAddedName added w ctx.currNamespace ctx.openDecls ||
            mapping.any fun (old, dest) => old != dest && constantStem w dest > 0)
        unless renamed.any Option.isSome || protect do continue
        let spelling := raw.toString
        let slot := slots[spelling]?.getD (stem ++ toString slots.size)
        if !slots.contains spelling then
          let captures := (targets.zip renamed).map fun ((old, fields), dest?) =>
            let dest := dest?.getD old
            let names := String.intercalate ", " (fields.map reprStr)
            -- Resolve a private name during compilation, when its module prefix is known.
            let target := if isPrivateName old then
              "``_root_." ++ nameInSource (userFacingName dest) tokens
            else "`" ++ nameInSource dest tokens
            s!"Lean.Syntax.Preresolved.decl {target} [{names}]"
          let targets := String.intercalate ", " captures
          bindings := bindings ++ s!"let {slot} := {capture} (← `(ident| {spelling})) [{targets}]; "
          slots := slots.insert spelling slot
        edits := edits.push ⟨b.idx, e.idx, s!"${slot}:ident"⟩
        positions := positions.insert b.idx
      unless slots.isEmpty do
        edits := edits.push ⟨start.idx, start.idx, prelude ++ bindings⟩
        edits := edits.push ⟨stop.idx, stop.idx, ")"⟩
  return edits

/-- If `c` ends with the components of `old` (`Foo.bar` for `bar`), the name with that suffix
replaced by `new`. -/
def renameSuffix (c old new : Name) : Option Name :=
  if old.isPrefixOf c || !nameEndsWith c old then none
  else
    let keep := c.components.take (c.getNumParts - old.getNumParts)
    let prefix_ := keep.foldl (fun (acc : Name) comp => acc ++ comp) Name.anonymous
    some (prefix_ ++ new)

/-- In `@f a b`, explicit argument mode belongs to the complete application. -/
private partial def explicitCallAt? (s : Syntax) (pos : RawPos) : Option (RawPos × RawPos) := do
  let b ← s.getPos?
  let e ← s.getTailPos?
  guard (b.idx ≤ pos.idx && pos.idx < e.idx)
  let head := if s.getKind == ``Parser.Term.app then s[0] else s
  if head.getKind == ``Parser.Term.explicit && head[1].isIdent && head[1].getPos? == some pos then
    return (← head[0].getPos?, e)
  s.getArgs.findSome? (explicitCallAt? · pos)

/-- A recursive definition is still a local variable while its body elaborates. At the root
even its full name can be hidden by a parameter. Expose the same variable in the renamed
context and ascribe its function type so Lean can elaborate applications and named arguments. -/
private def recursiveBinding (r : RecursiveRef) (lctx : LocalContext)
    (mapping : Array (Name × Name)) : IO (String × String) := do
  let mut renamed := lctx
  for (fvar, fullName) in lctx.auxDeclToFullName.toList do
    if let some (.str _ last) := renamedConst mapping (userFacingName fullName) then
      renamed := renamed.setUserName fvar (.mkSimple last)
  r.ctx.runMetaM renamed do
    let exposed ← withExposedNames do return (← getLCtx).get! r.id
    let mut ty ← instantiateMVars (renamed.get! r.id).type
    -- The typed recursive reference will infer section parameters hidden by later binders.
    for id in (collectFVars {} ty).fvarIds do
      if !(renamed.getRoundtrippingUserName? id).any (!·.hasMacroScopes) then
        ty := ty.replaceFVarId id (← mkFreshExprMVar (renamed.get! id).type)
    ty := ty.replace fun
      | .const c us => do
        let dest ← renamedConst mapping (userFacingName c)
        guard (dest != userFacingName c)
        return mkConst (`_root_ ++ dest) us
      | _ => none
    let signature ← withOptions (fun o =>
      o.setBool `pp.piBinderNames true |>.setBool `pp.fullNames true |>.setBool `pp.mvars false) do
      let term ← PrettyPrinter.delab ty
      -- Older delaborators add a root qualifier even to an already-rooted destination.
      let term := term.raw.rewriteBottomUp fun stx =>
        if stx.isIdent && (`_root_._root_).isPrefixOf stx.getId then
          mkIdent (stx.getId.replacePrefix `_root_ .anonymous)
        else stx
      PrettyPrinter.ppTerm ⟨term⟩
    let name := nameInSource exposed.userName (Parser.getTokenTable r.ctx.env)
    return (name, signature.pretty)

private partial def exportCommand? (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``Parser.Command.«export» then some stx
  else if stx.isOfKind ``Parser.Command.in then exportCommand? stx[2]
  else none

private partial def eraseCommandTokens (stx : Syntax) (edits : Array Edit := #[]) : Array Edit := Id.run do
  match stx with
  | .atom .. | .ident .. =>
    let (some b, some e) := (stx.getPos?, stx.getTailPos?) | return edits
    return edits.push ⟨b.idx, e.idx, ""⟩
  | _ => return stx.getArgs.foldl (fun acc child => eraseCommandTokens child acc) edits

private structure RenamedOpenMember where
  selector : OpenSelector
  target : Name
  relative? : Option Name

private def renamedOpenMember (mapping : Array (Name × Name)) (selector : OpenSelector) :
    Option RenamedOpenMember := do
  let [(namespaceName, target)] := selector.targets | none
  let old := userFacingName target
  let dest := (renamedConst mapping old).getD old
  let relative? :=
    if old == dest then some selector.ident.getId
    else if namespaceName.isPrefixOf dest && namespaceName != dest then
      some (dest.replacePrefix namespaceName .anonymous)
    else if old.getPrefix == dest.getPrefix then
      some (rewrittenName selector.ident.getId old dest false)
    else none
  return ⟨selector, dest, relative?⟩

/-- Keep selector edits relative to their opening. An explicit open with members
in different namespaces can spell them all from the root, using the original aliases.
Hiding a name that moved elsewhere no longer requires mentioning it. -/
private def renamedOpenEdits (p : Processed) (mapping : Array (Name × Name)) :
    Array Edit × Std.HashSet Nat := Id.run do
  if mapping.isEmpty then return (#[], {})
  let mut edits := #[]
  let mut handled : Std.HashSet Nat := {}
  let tokenEdit (stx : Syntax) (text : String) : Option Edit := do
    return ⟨(← stx.getPos?).idx, (← stx.getTailPos?).idx, text⟩
  for cmd in p.cmds do
    for opened in sourceOpens cmd (commandOpens := true) do
      if opened.selectors.isEmpty then continue
      let some members := opened.selectors.mapM (renamedOpenMember mapping) | continue
      let tokens := Parser.getTokenTable cmd.envBefore
      let text := (nameInSource · tokens)
      let stx := opened.stx.raw
      let isHiding := stx.isOfKind ``Parser.Command.openHiding
      let isOnly := stx.isOfKind ``Parser.Command.openOnly
      let useRoot := !isHiding && members.any (·.relative?.isNone)
      if useRoot then
        if let some edit := tokenEdit stx[0] "_root_" then edits := edits.push edit
        if isOnly then
          if let some edit := tokenEdit stx[1] " renaming " then edits := edits.push edit
          if let some edit := tokenEdit stx[3] " " then edits := edits.push edit
      else if isHiding && members.all (·.relative?.isNone) then
        if let some edit := tokenEdit stx[1] "" then edits := edits.push edit
      for (member, i) in members.zipIdx do
        let id := member.selector.ident
        let alias? := member.selector.alias?
        for written in id :: alias?.toList do
          if let some pos := written.raw.getPos? then handled := handled.insert pos.idx
        let replacement :=
          if useRoot then
            let target := text (`_root_ ++ member.target)
            if isOnly then
              let comma := if i + 1 < members.size then "," else ""
              some s!"{target} -> {text id.getId}{comma}"
            else some target
          else match member.relative? with
            | none => some ""
            | some name => if name != id.getId then some (text name) else none
        if let some edit := replacement.bind (tokenEdit id.raw) then edits := edits.push edit
  return (edits, handled)

/-- Separate moved members from selectors relative to the original export namespace. -/
private def movedExportEdits (p : Processed) (refs : Array ConstantRef) (mapping : Array (Name × Name)) :
    Array Edit × Std.HashSet Nat := Id.run do
  let targets := refs.foldl (init := ({} : Std.HashMap Nat Name)) fun acc ref =>
    if ref.locals.isSome then acc else
      let old := userFacingName ref.target
      match renamedConst mapping old with
      | some new => if old.getPrefix != new.getPrefix then acc.insert ref.start.idx new else acc
      | none => acc
  if targets.isEmpty then return (#[], {})
  let mut edits := #[]
  let mut handled : Std.HashSet Nat := {}
  for cmd in p.cmds do
    let some stx := exportCommand? cmd.stx | continue
    let `(export $source ($ids*)) := stx | continue
    let moves := ids.filterMap fun id => do
      let b ← id.raw.getPos?
      let e ← id.raw.getTailPos?
      let target ← targets[b.idx]?
      let count := target.getNumParts - id.getId.getNumParts
      let scope := (target.components.take count).foldl (· ++ ·) Name.anonymous
      let member := target.replacePrefix scope .anonymous
      return (({ start := b.idx, stop := e.idx, text := "" } : Edit), scope, member)
    if moves.isEmpty then continue
    let tokens := Parser.getTokenTable cmd.envBefore
    let qualified := fun scope => nameInSource (`_root_ ++ scope) tokens
    let mut primary := none
    -- Reuse the source command when no member stays in its namespace. This also preserves
    -- an enclosing `in` command and avoids an export from a namespace that may disappear.
    if moves.size == ids.size then
      let some (_, scope, _) := moves.find? (fun (_, scope, _) => scope != cmd.currNamespace)
        | let removed := eraseCommandTokens cmd.stx
          edits := edits ++ removed
          handled := removed.foldl (fun acc edit => acc.insert edit.start) handled
          continue
      if let (some b, some e) := (source.raw.getPos?, source.raw.getTailPos?) then
        primary := some scope
        edits := edits.push ⟨b.idx, e.idx, qualified scope⟩
    let mut additional : Array String := #[]
    for (edit, scope, member) in moves do
      let ident := nameInSource member tokens
      handled := handled.insert edit.start
      if primary == some scope then
        edits := edits.push { edit with text := ident }
      else
        edits := edits.push edit
        -- The moved declaration itself already supplies this name in the exporting namespace.
        if scope != cmd.currNamespace then
          additional := additional.push s!"export {qualified scope} ({ident})"
    unless additional.isEmpty do
      -- Place the extra commands after any trailing comment on the original export.
      let tail := (cmd.stx.getTrailingTailPos?.getD cmd.endPos).idx
      let mut split := cmd.endPos.idx
      while split < tail && byteAt? p.content split != some 10 do split := split + 1
      let hasBreak := split < tail
      let newline := if hasBreak && split > 0 && byteAt? p.content (split - 1) == some 13 then
        "\r\n" else "\n"
      let pos := if hasBreak then split + 1 else tail
      let separator := if hasBreak then "" else newline
      edits := edits.push ⟨pos, pos, separator ++ String.intercalate newline additional.toList ++ newline⟩
  return (edits, handled)

/-- Rename resolved declarations and protect existing uses that a new name could shadow. -/
def constantRenameEdits (p : Processed) (decls : Array Decl) (mapping : Array (Name × Name))
    (added : Std.HashSet Name := {}) : IO (Array Edit) := do
  if mapping.isEmpty && added.isEmpty then return #[]
  let refs := collectConstantRefs p decls (sourceOnly := true)
  let (exports, moved) := movedExportEdits p refs mapping
  let (opens, selectors) := renamedOpenEdits p mapping
  let mut edits := exports ++ opens.filter (!moved.contains ·.start) ++ quotationRenameEdits p mapping added
  for r in refs do
    if moved.contains r.start.idx || selectors.contains r.start.idx then continue
    let c := userFacingName r.target
    let w := r.written.replacePrefix `_root_ .anonymous
    let dest := (renamedConst mapping c).getD c
    let rooted := w != r.written
    let whole := (r.enclosingIdent?.getD w).replacePrefix `_root_ .anonymous
    let shadowedByAddedName := r.recursive?.isNone && mayResolveAddedName added whole r.currNamespace r.openDecls
    let protect := dest == c && r.locals.isSome && !rooted &&
      (shadowedByAddedName ||
        mapping.any fun (old, new) => old != new && new != c && constantStem w new > 0)
    unless dest != c || protect do continue
    let tokens := Parser.getTokenTable r.env
    let short := rewrittenName w c dest false
    let shadowed := r.locals.any fun lctx =>
      r.currNamespace != dest.getPrefix || (lctx.findFromUserName? short.getRoot).any (!·.isImplementationDetail)
    let spelling := if let some fields := r.aliasFields? then
      `_root_ ++ fields.foldl Name.str dest
    else if protect || rooted || shadowed || c.getPrefix != dest.getPrefix then
      -- Recursive references resolve through the elaborator's local declaration
      -- table, which stores full names without the global _root_ prefix.
      let name := rewrittenName w c dest true
      if r.recursive?.isSome then name else `_root_ ++ name
    else short
    let mut text := nameInSource spelling tokens
    if protect && shadowedByAddedName then
      let fields := (r.aliasFields?.map (·.map Name.mkSimple)).getD (w.components.drop (constantStem w c))
      if r.enclosingIdent?.isSome || !fields.isEmpty then
        let root := nameInSource (`_root_ ++ dest) tokens
        let suffix := String.join (fields.map fun field => "." ++ nameInSource field tokens)
        text := s!"({root}){suffix}"
    if let (some recRef, some lctx) := (r.recursive?, r.locals) then
      if dest.isAtomic && (lctx.findFromUserName? dest).any (!·.isImplementationDetail) then
        let (name, signature) ← recursiveBinding recRef lctx mapping
        let body := s!"(by expose_names; exact @{name})"
        if let some (atPos, stop) := explicitCallAt? recRef.command r.start then
          -- Keep the original @, its arguments, comments and implicit binder modes.
          -- Inlining the alias lets the termination checker see the recursive call.
          let mut alias := "recursiveCall"
          while (p.content.splitOn alias).length > 1 || mapping.any (fun (_, n) => n.getRoot == .mkSimple alias) do
            alias := alias ++ "_"
          edits := edits.push { start := atPos.idx, stop := atPos.idx, text := s!"(letI {alias} : {signature} := {body}; " }
          edits := edits.push { start := stop.idx, stop := stop.idx, text := ")" }
          text := alias
        else
          text := s!"({body} : {signature})"
        for field in w.components.drop (constantStem w c) do
          text := text ++ "." ++ nameInSource field tokens
    edits := edits.push {start := r.start.idx, stop := r.stop.idx, text}
  return edits

private def generatedNamePosition (decl : Decl) : Option (Nat × Nat) := do
  guard decl.generated
  let id := (← decl.syn.declId?)[0]
  let first ← id.getPos?
  let last ← id.getTailPos?
  guard (decl.cmd.startPos.idx ≤ first.idx && first.idx < last.idx && last.idx ≤ decl.cmd.endPos.idx)
  return (first.idx, last.idx)

/-- The written identifier a command macro passes through to its generated declaration. -/
def generatedNameSpan (p : Processed) (decl : Decl) : Option (Nat × Nat) := do
  let name ← decl.name?
  let (first, last) ← generatedNamePosition decl
  let id := (← decl.syn.declId?)[0]
  let .ident (.original ..) raw written _ := id | none
  guard (raw.toString == byteSlice p.content first last &&
    nameEndsWith (userFacingName name) (written.replacePrefix `_root_ .anonymous))
  return (first, last)

private def generatedRenameSpelling (decl : Decl) (name destination : Name) : Name :=
  let written := ((decl.syn.declId?.getD Syntax.missing)[0]).getId.eraseMacroScopes
  if name == destination then written
  else
    let bare := written.replacePrefix `_root_ .anonymous
    let full := bare != written || name.getPrefix != destination.getPrefix
    let renamed := rewrittenName bare name destination full
    if full then `_root_ ++ renamed else renamed

/-- Validate generated name edits before changing the original invocation. -/
def generatedRenameProblems (p : Processed) (all : Array Decl) (destination : Name → Option Name) :
    Array (Name × String) := Id.run do
  let byPosition := all.foldl (init := ({} : Std.HashMap (Nat × Nat) (Array Decl))) fun found decl =>
    match generatedNamePosition decl with
    | some position => found.insert position ((found.getD position #[]).push decl)
    | none => found
  let mut problems : Array (Name × String) := #[]
  for decl in all do
    unless decl.generated do continue
    let some name := decl.name?.map userFacingName | continue
    let some dest := destination name | continue
    if name == dest then continue
    let some position := generatedNameSpan p decl
      | problems := problems.push (name, s!"Declaration '{name}' has no written macro argument")
        continue
    let spelling := generatedRenameSpelling decl name dest
    let conflicts := (byPosition.getD position #[]).any fun peer =>
      match peer.name?.map userFacingName, generatedNameSpan p peer with
      | some original, some _ =>
        generatedRenameSpelling peer original ((destination original).getD original) != spelling
      | _, _ => true
    if conflicts then
      problems := problems.push (name, s!"Declaration '{name}' shares its written macro argument")
  return problems

def rename : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let ta ← TransformArgs.parse args
  let some pairs ← Args.strMap? args "declarations" | Args.invalid "declarations" "Dict[String, String]"
  let mapping := pairs.map fun (o, n) => (o.toName, n.toName)
  let cfg := ta.common.toConfig cancelTk?
  let p ← runProcess base cfg ta.content ta.common.timeoutSeconds
  let all ← tryIO (collectElaboratedDecls p)
  let decls := all.filter fun decl => !decl.generated || (generatedNameSpan p decl).isSome
  let mut tool : Msgs := {}
  -- Every old name must name a declaration of the file.
  let declared := all.filterMap (·.name?) |>.map userFacingName
  for (old, _) in mapping do
    if !declared.any (fun d => d == old || old.isPrefixOf d || nameEndsWith d old) then
      tool := tool.error s!"Declaration '{old}' not found"
  -- Resolve shorthand against this file before looking at any uses. An
  -- imported declaration can share a suffix with one of the requested names.
  let destination (name : Name) :=
    renamedConst mapping name <|> mapping.findSome? fun (old, new) => renameSuffix name old new
  let problems := generatedRenameProblems p all destination
  let blocked := Std.HashSet.ofArray (problems.map Prod.fst)
  for (_, message) in problems do tool := tool.error message
  let resolved := decls.filterMap fun decl => do
    let name ← decl.name?.map userFacingName
    guard (!blocked.contains name)
    return (name, ← destination name)
  let edits ← tryIO (constantRenameEdits p decls resolved)
  transformResponse base ta cancelTk? p (applyEdits p.content edits) tool t0

/-! ## normalize -/

/-- The scoped syntax kinds (`scoped notation` / `scoped infix` …) declared in namespaces the file
can `open`. -/
def scopedSyntaxKinds (env : Environment) : Std.HashSet Name := Id.run do
  let st := Parser.parserExtension.ext.getState env
  let mut out : Std.HashSet Name := {}
  for (_, entries) in st.scopedEntries.map.toList do
    for entry in entries do
      match entry with
      | .parser _ declName .. => out := out.insert declName
      | _ => pure ()
  return out

/-- Term nodes of a scoped notation kind inside `stx`, outermost first. -/
partial def scopedNotationNodes (kinds : Std.HashSet Name) (stx : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  match stx with
  | .node _ k args =>
    if kinds.contains k then acc.push stx
    else args.foldl (fun acc a => scopedNotationNodes kinds a acc) acc
  | _ => acc

structure NormalizeStats where
  counts : Array (String × Nat) := #[]

def NormalizeStats.bump (s : NormalizeStats) (k : String) (n : Nat := 1) : NormalizeStats :=
  if n == 0 then s else
  match s.counts.findIdx? (·.1 == k) with
  | some i => { counts := s.counts.modify i fun (k, m) => (k, m + n) }
  | none => { counts := s.counts.push (k, n) }

/-- Text of a command plus the newline that follows it, for deletions. -/
def commandSpan (src : String) (cmd : Syntax) : Option (Nat × Nat) := do
  let b ← cmd.getPos?
  let e ← cmd.getTailPos?
  let mut stop := e.idx
  if byteAt? src stop == some 10 then stop := stop + 1
  return (b.idx, stop)

/-- Lean prepends the declarations introduced by an open. The same spelling can bring new
names into scope on its second use, for example `open A` when `A.A` also exists. -/
private def repeatsOpen (p : Processed) (cmd : CmdInfo) : Bool := Id.run do
  if cmd.trees.isEmpty then return false
  let after := match p.cmds[cmd.index + 1]? with
    | some next => next.openDecls
    | none => p.state.scopes.head!.openDecls
  let added := after.length - cmd.openDecls.length
  return after.take added == cmd.openDecls.take added

/-- Split a chain of command-local opens into a single section. Keep the next
command, including its doc comment and indentation, outside that section. -/
private def splitOpenCommand (p : Processed) (cmd : CmdInfo) : Option (Edit × Nat) := do
  let src := p.content
  let isOpenIn := fun (s : Syntax) => s.isOfKind ``Parser.Command.in && s[0].isOfKind ``Parser.Command.open
  guard (isOpenIn cmd.stx)
  let start ← cmd.stx.getPos?
  let fm := p.inputCtx.fileMap
  let lineStart := fun pos => (fm.ofPosition { line := (fm.toPosition pos).line, column := 0 }).idx
  let leading := byteSlice src (lineStart start) start.idx
  let indent := if (trim leading).isEmpty then leading else ""
  let mut text := "section\n" ++ indent
  let mut inner := cmd.stx
  let mut count := 0
  while isOpenIn inner do
    let opened := inner[0]
    let openEnd ← opened.getTailPos?
    let inStart ← inner[1].getPos?
    let inEnd ← inner[1].getTailPos?
    inner := inner[2]
    let bodyStart ← inner.getPos?
    -- Only the keyword is discarded. Comments on either side belong to the source.
    let trivia := sliceStr src openEnd inStart ++ sliceStr src inEnd bodyStart
    text := text ++ stxText src opened
    if !(trim trivia).isEmpty then text := text ++ trivia
    text := text ++ "\n" ++ indent
    count := count + 1
  let bodyStart ← inner.getPos?
  let bodyEnd ← inner.getTailPos?
  let stop ← match p.cmds[cmd.index + 1]? with
    | none => pure src.utf8ByteSize
    | some next => do
      let nextStart ← next.stx.getPos?
      let first := lineStart nextStart
      if bodyEnd.idx ≤ first && (trim (byteSlice src first nextStart.idx)).isEmpty then
        pure first
      else pure nextStart.idx
  text := text ++ byteSlice src bodyStart.idx stop
  if !text.endsWith "\n" then text := text ++ "\n"
  return ({ start := start.idx, stop, text := text ++ indent ++ "end\n" }, count)

private structure NormalizeScope where
  start : Nat
  depthBefore : Nat
  depthAfter : Nat
  isNamespace : Bool
deriving Inhabited

private partial def dropOpenPrefixes (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Parser.Command.in && stx[0].isOfKind ``Parser.Command.open then
    dropOpenPrefixes stx[2]
  else stx

private def hasLocalAttributeKind (stx : Syntax) : Bool :=
  (stx.find? fun node => node.isOfKind ``Parser.Term.attrKind && !node[0].isNone).isSome

private def hasQuotation (stx : Syntax) : Bool :=
  (stx.find? (·.isQuot)).isSome

/-- Keep the opens that affect how source quotations are parsed and resolve their identifiers. -/
private def quotationOpenCommands (p : Processed) : Std.HashSet Nat := Id.run do
  let mut active : Array (Nat × Nat) := #[]
  let mut keep : Std.HashSet Nat := {}
  for cmd in p.cmds do
    let depth := cmd.scopeDepthAfter
    while !active.isEmpty do
      let (_, openedAtDepth) := active.back!
      if openedAtDepth ≤ depth then break
      active := active.pop
    if cmd.stx.isOfKind ``Parser.Command.open then
      active := active.push (cmd.index, depth)
    else if hasQuotation cmd.stx then
      keep := keep.insert cmd.index
      for (index, _) in active do keep := keep.insert index
      active := #[]
  return keep

private def needsNormalizationScope (cmd : CmdInfo) : Bool :=
  let body := innerCommand cmd.stx
  let kind := body.getKind
  if kind == ``Parser.Command.namespace || kind == ``Parser.Command.section ||
      kind == ``Parser.Command.end || kind.toString.endsWith "noncomputableSection" then
    false
  else if isScopingCommand body || hasQuotation body then true
  else
    let decls := declsInCommand cmd.index body
    -- A generated declaration may have no source identifier to qualify.
    (!cmd.newConsts.isEmpty && decls.all (·.kind == "unknown")) ||
      decls.any fun decl => hasLocalAttributeKind decl.decl[0] ||
        (decl.kind == "instance" && (hasLocalAttributeKind decl.core[0] ||
          (!cmd.currNamespace.isAnonymous && decl.isAnonymousInstance)))

/-- Commands such as opens, local attributes and options can depend on enclosing
namespaces or expire with their scope. Keep those blocks and flatten independent siblings.
Lean may open or close several frames with one dotted delimiter. -/
private def normalizationScopes (p : Processed) : Std.HashSet Nat := Id.run do
  let mut scopes : Array NormalizeScope := #[]
  let mut protectedStarts : Std.HashSet Nat := {}
  let mut ends : Std.HashMap Nat Nat := {}
  let mut depth := 0
  for cmd in p.cmds do
    let after := cmd.scopeDepthAfter
    if after > depth then
      scopes := scopes.push ⟨cmd.index, depth, after, cmd.stx.isOfKind ``Parser.Command.namespace⟩
    if let some owner := scopes.back? then
      if needsNormalizationScope cmd then
        let block := (scopes.find? (·.isNamespace)).getD owner
        protectedStarts := protectedStarts.insert block.start
    if after < depth then
      let mut first := cmd.index
      let mut retain := false
      while !scopes.isEmpty do
        let frame := scopes.back!
        if frame.depthBefore < after then break
        first := frame.start
        retain := retain || protectedStarts.contains first
        scopes := scopes.pop
      if retain then
        if let some parent := scopes.back?.filter (after < ·.depthAfter) then
          -- The same end also closes part of this dotted opener.
          protectedStarts := protectedStarts.insert parent.start
        else ends := ends.insert first (cmd.index + 1)
    depth := after
  for frame in scopes do
    if protectedStarts.contains frame.start then ends := ends.insert frame.start p.cmds.size
  let mut keep : Std.HashSet Nat := {}
  let mut stop := 0
  for cmd in p.cmds do
    stop := max stop (ends.getD cmd.index 0)
    if cmd.index < stop then keep := keep.insert cmd.index
  return keep

/-- One normalization pass over a processed file. Returns the edits and how many changes were made. -/
def normalizePass (p : Processed) (decls : Array Decl) (pass : String) (ppOpts : Options)
    (cancelTk? : Option IO.CancelToken := none) : IO (Array Edit × Nat × Array String) := do
  checkCancellation cancelTk?
  let src := p.content
  let mut edits : Array Edit := #[]
  let mut warnings : Array String := #[]
  let mut count := 0
  match pass with
  | "remove_sections" =>
    let keep := normalizationScopes p
    let mut sawNoncomputable := false
    for cmd in p.cmds do
      if keep.contains cmd.index then continue
      let k := cmd.stx.getKind
      let noncomputableSection := k.toString.endsWith "noncomputableSection" ||
        (k == ``Parser.Command.section && cmd.stx[0].getArgs.any fun mod => mod[0].getAtomVal == "noncomputable")
      if k == ``Parser.Command.namespace || k == ``Parser.Command.section || k == ``Parser.Command.end ||
         noncomputableSection then
        if noncomputableSection then sawNoncomputable := true
        if let some (b, e) := commandSpan src cmd.stx then
          edits := edits.push { start := b, stop := e, text := "" }
          count := count + 1
    -- Only flattened declarations need a namespace prefix.
    for d in decls do
      if keep.contains d.cmd.index then continue
      let some declId := d.syn.declId? | continue
      let some n := d.name? | continue
      if d.cmd.currNamespace.isAnonymous then continue
      let id := declId[0]
      let (some b, some e) := (id.getPos?, id.getTailPos?) | continue
      let full := userFacingName n
      if id.getId != full then
        edits := edits.push { start := b.idx, stop := e.idx, text := full.toString }
    if sawNoncomputable then
      edits := edits.push { start := p.bodyPos.idx, stop := p.bodyPos.idx, text := "\nnoncomputable section\n" }
  | "remove_opens" =>
    let keep := quotationOpenCommands p
    for cmd in p.cmds do
      if keep.contains cmd.index then continue
      if cmd.stx.getKind == ``Parser.Command.open then
        if let some (b, e) := commandSpan src cmd.stx then
          edits := edits.push { start := b, stop := e, text := "" }
          count := count + 1
      else if cmd.stx.isOfKind ``Parser.Command.in then
        let mut inner := dropOpenPrefixes cmd.stx
        if inner.isOfKind ``Parser.Command.open then
          -- The entire command is a chain of local opens with no declaration.
          if let some (b, e) := commandSpan src cmd.stx then
            edits := edits.push { start := b, stop := e, text := "" }
            count := count + 1
        else if let (some b, some e) := (cmd.stx.getPos?, inner.getPos?) then
          if b < e then
            edits := edits.push { start := b.idx, stop := e.idx, text := "" }
            count := count + 1
        -- Removing an open past this point would also remove its enclosing command.
        while inner.isOfKind ``Parser.Command.in do
          inner := inner[2]
          let head := if inner.isOfKind ``Parser.Command.in then inner[0] else inner
          if head.isOfKind ``Parser.Command.open then
            if let some pos := head.getPos? then
              warnings := warnings.push s!"an `open` behind another `in` command was left unchanged (line {(p.inputCtx.fileMap.toPosition pos).line})"
  | "expand_decl_names" =>
    for r in collectConstantRefs p #[] (forExpansion := true) do
      let full := userFacingName r.target
      if r.target.isInternal || full.toString.startsWith "_" || (`_root_).isPrefixOf r.written then
        continue
      let expanded := match r.aliasFields? with
        | some fields => fields.foldl Name.str full
        | none => rewrittenName r.written full full true
      if expanded == r.written then continue
      let localRoot := r.locals.any fun lctx =>
        (lctx.findFromUserName? full.getRoot).any (!·.isImplementationDetail)
      let resolves := resolveGlobalNameCompat r.env r.currNamespace r.openDecls full
      let spelling := if r.recursive?.isNone && (localRoot || resolves != [(r.target, [])]) then
        `_root_ ++ expanded
      else expanded
      let text := nameInSource spelling (Parser.getTokenTable r.env)
      edits := edits.push { start := r.start.idx, stop := r.stop.idx, text }
      count := count + 1
  | "expand_scoped_notations" =>
    let kinds := scopedSyntaxKinds p.state.env
    for cmd in p.cmds do
      checkCancellation cancelTk?
      let infos := termInfos cmd
      for node in scopedNotationNodes kinds cmd.stx do
        checkCancellation cancelTk?
        let (some b, some e) := (node.getPos?, node.getTailPos?) | continue
        let some (ctx, ti) := infos.find? (fun (_, ti) => ti.stx.getPos? == some b && ti.stx.getTailPos? == some e) | continue
        let text ← ctx.runMetaM ti.lctx do
          let expr ← instantiateMVars ti.expr
          let opts := (mergeOptions ctx.options ppOpts).setBool `pp.notation false |>.setBool `pp.fullNames true
          return (← withOptions (fun _ => opts) (ppExpr (annotateNumeralTypes expr))).pretty
        checkCancellation cancelTk?
        -- Already parenthesized in the source? Then no extra parentheses.
        let mut i := b.idx
        while i > 0 && byteAt? src (i - 1) == some 32 do i := i - 1
        let mut j := e.idx
        while byteAt? src j == some 32 do j := j + 1
        let wrapped := i > 0 && byteAt? src (i - 1) == some 40 && byteAt? src j == some 41
        edits := edits.push { start := b.idx, stop := e.idx, text := if wrapped then text else s!"({text})" }
        count := count + 1
  | "remove_duplicates" =>
    let mut previous : Option String := none
    for cmd in p.cmds do
      -- A repeated scope delimiter still opens or closes a scope. An intervening
      -- command can change what an open resolves to or reset an option.
      unless (cmd.stx.isOfKind ``Parser.Command.open || cmd.stx.isOfKind ``Parser.Command.set_option) &&
          !cmd.messages.any (·.severity == .error) do
        previous := none
        continue
      let text := stxText src cmd.stx
      if previous == some text && (!cmd.stx.isOfKind ``Parser.Command.open || repeatsOpen p cmd) then
        if let some (b, e) := commandSpan src cmd.stx then
          edits := edits.push { start := b, stop := e, text := "" }
          count := count + 1
      previous := some text
  | "split_open_in_commands" =>
    for cmd in p.cmds do
      if let some (edit, n) := splitOpenCommand p cmd then
        edits := edits.push edit
        count := count + n
  | "normalize_module_comments" =>
    for cmd in p.cmds do
      if cmd.stx.getKind == ``Parser.Command.moduleDoc then
        let some b := cmd.stx.getPos? | continue
        if byteSlice src b.idx (b.idx + 3) == "/-!" then
          edits := edits.push { start := b.idx, stop := b.idx + 3, text := "/-" }
          count := count + 1
  | "normalize_doc_comments" =>
    let rec docComments (stx : Syntax) (acc : Array Syntax) : Array Syntax :=
      match stx with
      | .node _ k args =>
        if k == ``Parser.Command.docComment then acc.push stx
        else args.foldl (fun acc a => docComments a acc) acc
      | _ => acc
    for cmd in p.cmds do
      for dc in docComments cmd.stx #[] do
        let some b := dc.getPos? | continue
        if byteSlice src b.idx (b.idx + 3) == "/--" then
          edits := edits.push { start := b.idx, stop := b.idx + 3, text := "/-" }
          count := count + 1
  | other => warnings := warnings.push s!"unknown normalization '{other}'"
  return (edits, count, warnings)

/-- Expand names and notations in their original scope. Remove opens before
flattening sections, while each open still has its original scope. -/
def normalizations : Array String := #[
  "expand_decl_names", "expand_scoped_notations", "remove_opens", "remove_sections",
  "remove_duplicates", "split_open_in_commands", "normalize_module_comments", "normalize_doc_comments"]

/-- Include named constants emitted by commands with no source declaration. The failsafe
compares them with the same kernel checks used for written declarations. -/
private def normalizationDeclarations (p : Processed) : IO (Array Decl) := do
  let source ← collectDecls p
  let sourceCommands := source.foldl (fun (seen : Std.HashSet Nat) d =>
    if d.name?.isSome then seen.insert d.cmd.index else seen) {}
  let mut declarations := source
  for cmd in p.cmds do
    if sourceCommands.contains cmd.index then continue
    for name in cmd.newConsts do
      let userName := userFacingName name
      if userName.isInternalDetail then continue
      let kind := match cmd.envAfter.find? name with
        | some (.thmInfo _) => "theorem"
        | some (.defnInfo _) => "def"
        | some (.opaqueInfo _) => "opaque"
        | some (.axiomInfo _) => "axiom"
        | some (.inductInfo _) => "inductive"
        | _ => ""
      if kind.isEmpty then continue
      let syn : SynDecl := { (default : SynDecl) with
        cmdIndex := cmd.index, cmd := cmd.stx, decl := cmd.stx, core := cmd.stx
        kind, isTheorem := kind == "theorem" }
      declarations := declarations.push { syn, cmd, name? := some name, userName, env := cmd.envAfter }
  return declarations

private def firstNormalizationChange (before after : Processed)
    (cancelTk? : Option IO.CancelToken) : IO (Option String) := do
  let mut byName : Std.HashMap Name Required := {}
  for cand in ← requiredDecls after (← normalizationDeclarations after) do
    byName := byName.insert cand.decl.userName cand
  let original ← normalizationDeclarations before
  let usable := original.filter fun d => !d.cmd.messages.any (·.severity == .error)
  for req in ← requiredDecls before usable do
    checkCancellation cancelTk?
    let errors ← compareDecl after.state.env after.opts true #[] req byName[req.decl.userName]? false
    if let some error := errors[0]? then return some error
  return none

def normalize : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let content ← Args.str args "content"
  let common ← CommonArgs.parse args
  let passes := (← Args.strList? args "normalizations").getD #["remove_sections", "remove_duplicates", "split_open_in_commands"]
  let failsafe ← Args.bool args "failsafe" true
  for pass in passes do
    if !normalizations.contains pass then
      userError s!"invalid args: normalizations: unknown normalization '{pass}'"
  let cfg := common.toConfig cancelTk?
  let mut tool : Msgs := {}
  if passes.contains "remove_opens" && !(passes.contains "expand_decl_names" && passes.contains "expand_scoped_notations") then
    tool := tool.warning "remove_opens changes how names and notations resolve; combine it with expand_decl_names and expand_scoped_notations"
  let p0 ← runProcess base cfg content common.timeoutSeconds
  let mut stats : NormalizeStats := {}
  let mut current := p0
  let mut editStages := #[]
  -- Passes run in a fixed order, each on a fresh elaboration of the previous output.
  for pass in normalizations do
    if !passes.contains pass then continue
    let decls ← tryIO (collectDecls current)
    let (edits, count, warnings) ← tryLeanIO common.timeoutSeconds
      (normalizePass current decls pass common.ppOptions cancelTk?)
    for w in warnings do tool := tool.warning w
    if edits.isEmpty then continue
    stats := stats.bump pass count
    if failsafe then editStages := editStages.push edits
    let next := applyEdits current.content edits
    current ← runProcess base cfg next common.timeoutSeconds
  let introducedErrors ←
    if failsafe && current.content != p0.content then
      tryLeanIO common.timeoutSeconds do return !(← preservesErrors p0 current editStages)
    else pure false
  let change? ← if failsafe && !introducedErrors && current.content != p0.content then
    tryLeanIO common.timeoutSeconds (firstNormalizationChange p0 current cancelTk?)
  else pure none
  if introducedErrors then
    tool := tool.warning "normalization introduced errors; the original content is returned (failsafe=true)"
  if let some change := change? then
    tool := tool.warning s!"normalization changed a declaration (failsafe=true). Returning the original content. {change}"
  let rollback := introducedErrors || change?.isSome
  if rollback then
    stats := {}
  let result := if rollback then p0 else current
  let lean ← tryLeanIO common.timeoutSeconds (result.leanMessages cancelTk?)
  if p0.headerSubstituted then
    tool := tool.info "The imports did not match the environment's default header; the default header was substituted (ignore_imports=true)"
  let t1 ← tryIO nowMs
  let content := if rollback || result.content.endsWith "\n" then result.content else result.content ++ "\n"
  return Json.mkObj [
    ("lean_messages", toJson lean), ("tool_messages", toJson tool), ("content", Json.str content),
    ("timings", Json.mkObj [("parse_ms", p0.elabMs), ("total_ms", t1 - t0)]),
    ("normalize_stats", Json.mkObj (stats.counts.map fun (k, n) => (k, Json.num n)).toList)]

end EurekaEngine
