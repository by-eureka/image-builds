/-
Eureka Engine: `disprove`.

For each selected theorem, tries to prove its negation with the terminal tactics, and
runs `plausible` on the original statement to look for a counterexample.
-/
import Lean
import EurekaEngine.Compat
import EurekaEngine.Util
import EurekaEngine.Frontend
import EurekaEngine.ElaboratedDecls
import EurekaEngine.Check
import EurekaEngine.Transform

open Lean Elab Meta

namespace EurekaEngine

/-- Outcome of running one tactic against a goal. -/
inductive TacticOutcome where
  /-- The tactic produced a complete proof accepted by the kernel. -/
  | proved
  /-- The tactic failed; the message it produced. -/
  | failed (msg : String)

/-- The evidence obtained while trying to disprove a theorem. -/
inductive DisproofOutcome where
  | negationProved (tactic : String)
  | counterexample (report : String)
  | inconclusive

/-- The outcome string and diagnostic returned to clients. -/
def DisproofOutcome.describe : DisproofOutcome → String × String
  | .negationProved tac =>
    ("negation_proved", s!"Disprove: goal is false! Proof of negation by {tac}.")
  | .counterexample report =>
    ("counterexample", s!"Disprove: Plausible reported a counterexample.\n\n{report}")
  | .inconclusive => ("inconclusive", "Disprove: failed to prove negation.")

private def matchesDeclarationName (decl : SynDecl) (name : Name) (ctx : ContextInfo) : Bool :=
  decl.shortName?.all (fun short => qualifyDeclName ctx.currNamespace short == userFacingName name)

private structure DisproofScope where
  context : ContextInfo
  levelNames : List Name

private partial def recordedUniverseNames? (tree : InfoTree) : Option (List Name) :=
  match tree with
  | .context _ child => recordedUniverseNames? child
  | .node (.ofCustomInfo marker) _ =>
    (marker.value.get? DeclarationUniverseInfo).map (·.levelNames)
  | _ => none

private partial def expandedUniverseCommand? (stx : Syntax) (tree : InfoTree) : Option Syntax :=
  match tree with
  | .context _ child => expandedUniverseCommand? stx child
  | .node (.ofCommandInfo cmd) children =>
    if cmd.stx == stx then children.findSome? (expandedUniverseCommand? stx ·) else none
  | .node (.ofMacroExpansionInfo expansion) children =>
    if expansion.stx != stx then none
    else if expansion.output.isOfKind ``Parser.Command.universe then some expansion.output
    else children.findSome? (expandedUniverseCommand? expansion.output ·)
  | _ => none

-- Submitted code can install a declaration elaborator after the scope recorder is set up.
private def inlineUniverseNames (expansion : MacroExpansionInfo) (children : PersistentArray InfoTree)
    (levels : List Name) : List Name := Id.run do
  unless expansion.stx.isOfKind ``Parser.Command.in do return levels
  let left := expansion.stx[0]
  let universe? := if left.isOfKind ``Parser.Command.universe then some left
    else children.findSome? (expandedUniverseCommand? left ·)
  let some command := universe? | return levels
  let mut levels := levels
  for id in command[1].getArgs do
    let name := id.getId
    if levels.contains name then break
    levels := name :: levels
  return levels

private partial def visitDisproofScopes (tree : InfoTree)
    (visit : DisproofScope → Info → α → ForInStep α) (acc : α) (levels : List Name)
    (ctx? : Option ContextInfo := none) : ForInStep α := Id.run do
  match tree with
  | .context inner child =>
    return visitDisproofScopes child visit acc levels (inner.mergeIntoOuter? ctx?)
  | .node info children =>
    -- The recorder wraps the declaration's infos one level below its command node.
    let levels := match info with
      | .ofCommandInfo _ => (children.findSome? recordedUniverseNames?).getD levels
      | .ofMacroExpansionInfo expansion => inlineUniverseNames expansion children levels
      | _ => levels
    let mut acc := acc
    if let some ctx := ctx? then
      match visit ⟨ctx, levels⟩ info acc with
      | .done result => return .done result
      | .yield result => acc := result
    for child in children do
      match visitDisproofScopes child visit acc levels ctx? with
      | .done result => return .done result
      | .yield result => acc := result
    return .yield acc
  | .hole _ => return .yield acc

/-- Find the context at the declaration, including command-local opens, options and universes. -/
private def declarationScope? (cmd : CmdInfo) (decl : SynDecl) (name : Name) : Option DisproofScope :=
  cmd.trees.findSome? fun tree =>
    match visitDisproofScopes tree (fun scope info _ =>
      let isDeclaration := match info with
        | .ofCommandInfo command =>
          command.stx == decl.decl && matchesDeclarationName decl name scope.context
        -- The members of a mutual block have term contexts and share a command node.
        | .ofTermInfo _ => scope.context.parentDecl? == some name
        | _ => false
      if isDeclaration then .done (some scope) else .yield none) none cmd.levelNames with
    | .done scope => scope
    | .yield _ => none

private structure CommandContextKey where
  stx : Syntax
  deriving BEq

private instance : Hashable CommandContextKey where
  hash key := syntaxStructureHash key.stx

private structure DeclarationContexts where
  commands : Std.HashMap CommandContextKey (Array (Nat × DisproofScope)) := {}
  terms : Std.HashMap Name (Nat × DisproofScope) := {}
  next : Nat := 0

private def indexDeclarationContexts (cmd : CmdInfo) : DeclarationContexts :=
  cmd.trees.foldl (fun index tree =>
    match visitDisproofScopes tree (fun scope info index => .yield <|
      match info with
      | .ofCommandInfo command =>
        let order := index.next
        let commands := index.commands.alter ⟨command.stx⟩ fun bucket =>
          some ((bucket.getD #[]).push (order, scope))
        { index with commands, next := order + 1 }
      | .ofTermInfo _ =>
        if let some name := scope.context.parentDecl? then
          if index.terms.contains name then index
          else { index with terms := index.terms.insert name (index.next, scope), next := index.next + 1 }
        else index
      | _ => index) index cmd.levelNames with
    | .yield index | .done index => index) {}

private def DeclarationContexts.find? (index : DeclarationContexts) (decl : SynDecl)
    (name : Name) : Option DisproofScope :=
  let term? := index.terms[name]?
  let commands := index.commands.getD ⟨decl.decl⟩ #[]
  -- The first matching node wins, even when a term precedes a matching command.
  let command? := commands.findSome? fun (order, scope) =>
    if term?.all (order < ·.1) && matchesDeclarationName decl name scope.context then some scope else none
  command?.orElse (fun _ => term?.map (·.2))

private def runTacticOnWithImports (p : Processed) (auditedImports? : Option Environment)
    (type : Expr) (tac : String) (cancelTk? : Option IO.CancelToken) (context? : Option ContextInfo)
    (scopeLevels : List Name) : IO TacticOutcome := do
  checkCancellation cancelTk?
  let env := (context?.map (·.env)).getD p.state.env
  let stx ← match Parser.runParserCategory env `tactic (terminalScript tac) with
    | .ok stx => pure stx
    | .error e => return .failed s!"could not parse tactic '{tac}': {e}"
  try
    p.runCmd (cancelTk? := cancelTk?) (context? := context?) <| Command.liftTermElabM do
      let levelNames := (scopeLevels ++ (collectLevelParams {} type).params.toList).eraseDups
      Term.withLevelNames levelNames <| Term.withoutErrToSorry do
        let goal ← mkFreshExprMVar type
        let remaining ← Tactic.run goal.mvarId! (Tactic.evalTactic stx)
        Term.synthesizeSyntheticMVarsNoPostponing
        if !remaining.isEmpty then
          return .failed s!"{remaining.length} goals remain"
        let proof ← instantiateMVars goal
        if proof.hasSorry || proof.hasExprMVar then
          return .failed "proof is incomplete"
        if (← Core.getMessageLog).hasErrors then
          let mut msgs : List String := []
          for m in (← Core.getMessageLog).toList do
            if m.severity == .error then
              let s : String ← m.data.toString
              msgs := msgs ++ [s]
          return .failed ("\n".intercalate msgs)
        -- Closing the tactic goal does not type-check the expression assigned to it.
        -- Add a temporary theorem in the scratch environment, with synchronous kernel checking.
        let proof ← Term.levelMVarToParam proof
        let levelParams := (collectLevelParams (collectLevelParams {} type) proof).params.toList
        let name ← Core.mkFreshUserName `_eureka_disproof
        withOptions (fun opts => disableAsync (opts.setBool `debug.skipKernelTC false)) do
          Lean.addDecl (.thmDecl { name, levelParams, type, value := proof })
        -- Walk the checked statement and proof together so shared dependencies are visited once.
        checkCancellation cancelTk?
        let axioms ← match auditedImports? with
          | some imported => auditAxioms (← getEnv) imported name #[] cancelTk?
          | none => Lean.collectAxioms name
        checkCancellation cancelTk?
        if axioms.contains ``sorryAx then
          return .failed "proof is incomplete"
        if let some axiomName := (disallowedAxioms axioms #[] #[])[0]? then
          return .failed s!"proof depends on nonstandard axiom '{axiomName}'"
        return .proved
  catch e =>
    if toString e == timeoutMarker then throw e
    return .failed (toString e)

/-- Run tactic `tac` on a fresh goal in the final environment or a recorded declaration context. -/
def runTacticOn (p : Processed) (type : Expr) (tac : String)
    (cancelTk? : Option IO.CancelToken := none) (context? : Option ContextInfo := none)
    (scopeLevels : List Name := []) : IO TacticOutcome := do
  checkCancellation cancelTk?
  runTacticOnWithImports p (← legacyAxiomImports? p) type tac cancelTk? context? scopeLevels

private def plausibleCounterexampleWithImports (p : Processed) (auditedImports? : Option Environment)
    (type : Expr) (cancelTk? : Option IO.CancelToken) (context? : Option ContextInfo)
    (scopeLevels : List Name) : IO (Option String) := do
  match ← runTacticOnWithImports p auditedImports? type "plausible" cancelTk? context? scopeLevels with
  | .proved => return none
  | .failed msg =>
    let report := trim msg
    -- Match the report emitted by Plausible.formatFailure. Setup errors can quote the title.
    if report.startsWith "===================\nFound a counter-example!\n" &&
        report.endsWith "\n-------------------" then
      return some report
    return none

/-- Run `plausible` on the statement; returns the counterexample report if one was found. -/
def plausibleCounterexample (p : Processed) (type : Expr)
    (cancelTk? : Option IO.CancelToken := none) (context? : Option ContextInfo := none)
    (scopeLevels : List Name := []) : IO (Option String) := do
  checkCancellation cancelTk?
  plausibleCounterexampleWithImports p (← legacyAxiomImports? p) type cancelTk? context? scopeLevels

def disprove : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let content ← Args.str args "content"
  let common ← CommonArgs.parse args
  let sel ← Selection.parse args
  let tactics := (← Args.strList? args "terminal_tactics").getD #["grind"]
  let cfg := {
    common.toConfig cancelTk? with captureReaderEnv := true, captureDeclarationUniverses := true }
  let p ← runProcess base cfg content common.timeoutSeconds
  let ppOpts := mergeOptions p.opts common.ppOptions
  let original ← tryIO (collectElaboratedDecls p)
  let decls := stableGeneratedNames original
  let names? := sel.names?.map fun names =>
    -- Accept exact names recorded by earlier versions of this endpoint.
    let aliases := (original.zip decls).foldl (init := ({} : Std.HashMap String String))
      fun aliases (old, new) =>
        if old.userName == new.userName then aliases
        else aliases.insert old.userName.toString new.userName.toString
    names.map fun name => aliases.getD name name
  let chosen ← selectedDecls p { sel with names? } decls
  let readerEnv := p.readerEnv?.getD p.state.env
  let auditedImports? ← if chosen.isEmpty then pure none else
    tryLeanIO common.timeoutSeconds do
      checkCancellation cancelTk?
      legacyAxiomImports? p
  let mut results : Array (String × Json) := #[]
  let mut outcomes : Array (String × Json) := #[]
  let mut negated : Array (String × Json) := #[]
  let mut disproved : Array String := #[]
  let mut tool : Msgs := {}
  let mut cached : Option (Nat × DeclarationContexts) := none
  for (d, i) in chosen.zipIdx do
    if !d.syn.isTheorem then continue
    let some n := d.name? | continue
    let some ci := d.env.find? n | continue
    let negType := mkNot ci.type
    let negStr ← tryIO <| ppIn readerEnv ppOpts negType
    negated := negated.push (toString d.userName, Json.str negStr)
    cached := cached.filter (·.1 == d.cmd.index)
    if cached.isNone && chosen[i + 1]?.any (·.cmd.index == d.cmd.index) then
      let index ← tryLeanIO common.timeoutSeconds do
        checkCancellation cancelTk?
        let index := indexDeclarationContexts d.cmd
        checkCancellation cancelTk?
        pure index
      cached := some (d.cmd.index, index)
    let scope? := match cached with
      | some (_, index) => index.find? d.syn n
      | none => declarationScope? d.cmd d.syn n
    let contexts := none :: scope?.toList.map (some ∘ DisproofScope.context)
    -- The tactic can use the theorem's universes and local names even when the goal does not.
    let scopeLevels := ci.levelParams ++ (scope?.map (·.levelNames)).getD d.cmd.levelNames
    let mut outcome := DisproofOutcome.inconclusive
    -- A counterexample search first, then the terminal tactics on the negation.
    if let some report ← tryLeanIO common.timeoutSeconds (contexts.findSomeM? fun context =>
        plausibleCounterexampleWithImports p auditedImports? ci.type cancelTk? context scopeLevels) then
      outcome := .counterexample report
    else
      for tac in tactics do
        let proved ← tryLeanIO common.timeoutSeconds (contexts.anyM fun context => do
          match ← runTacticOnWithImports p auditedImports? negType tac cancelTk? context scopeLevels with
          | .proved => return true
          | .failed _ => return false)
        if proved then
          outcome := .negationProved tac
          break
    let (kind, message) := outcome.describe
    results := results.push (toString d.userName, Json.str message)
    outcomes := outcomes.push (toString d.userName, Json.str kind)
    if kind != "inconclusive" then disproved := disproved.push (toString d.userName)
  let fields ← tryLeanIO common.timeoutSeconds do
    checkCancellation cancelTk?
    baseResponse p tool t0 #[("parse_ms", p.elabMs)] cancelTk?
  return Json.mkObj <| fields.toList ++ [
    ("results", Json.mkObj results.toList), ("disproof_outcomes", Json.mkObj outcomes.toList),
    ("negated", Json.mkObj negated.toList),
    ("disproved_theorems", toJson disproved)]

end EurekaEngine
