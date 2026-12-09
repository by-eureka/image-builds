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

/-- Find the context at the declaration, including any command-local opens or options. -/
private partial def declarationContext? (decl : SynDecl) (name : Name) (tree : InfoTree)
    (ctx? : Option ContextInfo := none) : Option ContextInfo := do
  match tree with
  | .context inner child => declarationContext? decl name child (inner.mergeIntoOuter? ctx?)
  | .node info children =>
    if let some ctx := ctx? then
      let isDeclaration := match info with
        | .ofCommandInfo command =>
          command.stx == decl.decl &&
          decl.shortName?.all (fun short => qualifyDeclName ctx.currNamespace short == userFacingName name)
        -- The members of a mutual block have term contexts and share a command node.
        | .ofTermInfo _ => ctx.parentDecl? == some name
        | _ => false
      if isDeclaration then return ctx
    children.findSome? fun child => declarationContext? decl name child ctx?
  | .hole _ => none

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
        -- A tactic can use assumptions or placeholders through earlier declarations.
        for c in proof.getUsedConstants do
          checkCancellation cancelTk?
          let axioms ← match auditedImports? with
            | some imported => auditAxioms (← getEnv) imported c #[] cancelTk?
            | none => Lean.collectAxioms c
          if axioms.contains ``sorryAx then
            return .failed "proof is incomplete"
          if let some axiomName := (disallowedAxioms axioms #[] #[])[0]? then
            return .failed s!"proof depends on nonstandard axiom '{axiomName}'"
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
  let cfg := { common.toConfig cancelTk? with captureReaderEnv := true }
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
  for d in chosen do
    if !d.syn.isTheorem then continue
    let some n := d.name? | continue
    let some ci := d.env.find? n | continue
    let negType := mkNot ci.type
    let negStr ← tryIO <| ppIn readerEnv ppOpts negType
    negated := negated.push (toString d.userName, Json.str negStr)
    let scope? := d.cmd.trees.findSome? (declarationContext? d.syn n ·)
    let contexts := none :: scope?.toList.map some
    -- The tactic can use universes from the theorem or section even when the goal cannot.
    let scopeLevels := ci.levelParams ++ d.cmd.levelNames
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
