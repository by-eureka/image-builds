/-
Eureka Engine: `disprove`.

For each selected theorem, tries to prove its negation with the terminal tactics, and
runs `plausible` on the original statement to look for a counterexample.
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

/-- Outcome of running one tactic against a goal. -/
inductive TacticOutcome where
  /-- The tactic closed the goal without sorry. -/
  | proved
  /-- The tactic failed; the message it produced. -/
  | failed (msg : String)

/-- Run tactic `tac` (source text) on a fresh goal of type `type` in the final environment. -/
def runTacticOn (p : Processed) (type : Expr) (tac : String) : IO TacticOutcome := do
  let env := p.state.env
  let stx ← match Parser.runParserCategory env `tactic tac with
    | .ok stx => pure stx
    | .error e => return .failed s!"could not parse tactic '{tac}': {e}"
  try
    p.runCmd <| Command.liftTermElabM do
      Term.withoutErrToSorry do
        let goal ← mkFreshExprMVar type
        let remaining ← Tactic.run goal.mvarId! (Tactic.evalTactic stx)
        Term.synthesizeSyntheticMVarsNoPostponing
        if !remaining.isEmpty then
          return .failed s!"{remaining.length} goals remain"
        let proof ← instantiateMVars goal
        if proof.hasSorry || proof.hasExprMVar then
          return .failed "proof is incomplete"
        -- A proof can name a theorem that depends on a placeholder several declarations away.
        for c in proof.getUsedConstants do
          if (← Lean.collectAxioms c).contains ``sorryAx then
            return .failed "proof is incomplete"
        if (← Core.getMessageLog).hasErrors then
          let mut msgs : List String := []
          for m in (← Core.getMessageLog).toList do
            if m.severity == .error then
              let s : String ← m.data.toString
              msgs := msgs ++ [s]
          return .failed ("\n".intercalate msgs)
        return .proved
  catch e =>
    return .failed (toString e)

/-- Run `plausible` on the statement; returns the counterexample report if one was found. -/
def plausibleCounterexample (p : Processed) (type : Expr) : IO (Option String) := do
  match ← runTacticOn p type "plausible" with
  | .proved => return none
  | .failed msg =>
    if (msg.splitOn "Found a counter-example").length > 1 then return some (trim msg) else return none

def disprove : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let content ← Args.str args "content"
  let common ← CommonArgs.parse args
  let sel ← Selection.parse args
  let tactics := (← Args.strList? args "terminal_tactics").getD #["grind"]
  let cfg := common.toConfig cancelTk?
  let p ← runProcess base cfg content common.timeoutSeconds
  let decls ← tryIO (collectDecls p)
  let chosen ← selectedDecls base cfg content sel p decls
  let mut results : Array (String × Json) := #[]
  let mut negated : Array (String × Json) := #[]
  let mut disproved : Array String := #[]
  let mut tool : Msgs := {}
  for d in chosen do
    if !d.syn.isTheorem then continue
    let some n := d.name? | continue
    let some ci := d.env.find? n | continue
    -- Universe parameters become fresh level metavariables for the attempts.
    let (negType, negStr) ← tryIO <| runMetaIn p.state.env (mergeOptions p.opts common.ppOptions) do
      let levels ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
      let type := ci.type.instantiateLevelParams ci.levelParams levels
      let neg := mkNot type
      return (neg, (← ppExpr neg).pretty)
    negated := negated.push (toString d.userName, Json.str negStr)
    let mut verdict : Option String := none
    -- A counterexample search first, then the terminal tactics on the negation.
    let origType ← tryIO <| runMetaIn p.state.env p.opts do
      let levels ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
      return ci.type.instantiateLevelParams ci.levelParams levels
    if let some report ← tryIO (plausibleCounterexample p origType) then
      verdict := some s!"Disprove: goal is false! Proof of negation by plausible.\n\n{report}"
    if verdict.isNone then
      for tac in tactics do
        match ← tryIO (runTacticOn p negType tac) with
        | .proved =>
          verdict := some s!"Disprove: goal is false! Proof of negation by {tac}."
          break
        | .failed _ => pure ()
    match verdict with
    | some v =>
      results := results.push (toString d.userName, Json.str v)
      disproved := disproved.push (toString d.userName)
    | none => results := results.push (toString d.userName, Json.str "Disprove: failed to prove negation.")
  let t1 ← tryIO nowMs
  let fields ← tryIO <| baseResponse p tool #[("parse_ms", p.elabMs), ("total_ms", t1 - t0)]
  return Json.mkObj <| fields.toList ++ [
    ("results", Json.mkObj results.toList), ("negated", Json.mkObj negated.toList),
    ("disproved_theorems", toJson disproved)]

end EurekaEngine
