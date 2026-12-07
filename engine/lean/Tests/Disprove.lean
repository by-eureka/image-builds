import EurekaEngine.Disprove

open Lean EurekaEngine

namespace Tests

def disproofAttempts (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let source := "import Init\ntheorem unfinished : False := sorry\ntheorem inherited : False := unfinished\ntheorem honest : True := trivial"
  let p ← process base {} source
  for (goal, tactic, failure) in [
      (mkConst ``True, "exact honest", none), (mkNot (mkConst ``False), "decide", none),
      (mkConst ``True, "skip", some "1 goals remain"),
      (mkConst ``True, "first | exact honest | sorry", none),
      (mkConst ``False, "sorry", some "proof is incomplete"),
      (mkConst ``False, "exact unfinished", some "proof is incomplete"),
      (mkConst ``False, "exact inherited", some "proof is incomplete"),
      (mkConst ``True, "unknown_disproof_tactic", some "could not parse tactic"),
      (mkConst ``False, "exact True.intro", some "Type mismatch")] do
    match ← runTacticOn p goal tactic, failure with
    | .proved, none => pure ()
    | .failed message, some expected =>
      unless (message.toLower.splitOn expected.toLower).length > 1 do
        throw <| IO.userError s!"{tactic}: expected {expected}, got {message}"
    | .proved, some expected => throw <| IO.userError s!"{tactic}: accepted proof, expected {expected}"
    | .failed message, none => throw <| IO.userError s!"{tactic}: {message}"

  -- These fixtures exercise the optional tactic's reporting contract without downloading Mathlib.
  for (implementation, expected) in [
      ("exact True.intro", none), ("fail \"no samples available\"", none),
      ("fail \"Found a counter-example: x = 7\"", some "Found a counter-example: x = 7")] do
    let fixture ← process base {} ("import Init\nmacro \"plausible\" : tactic => `(tactic| " ++ implementation ++ ")")
    let actual ← plausibleCounterexample fixture (mkConst ``True)
    match expected, actual with
    | none, none => pure ()
    | some text, some report => unless (report.splitOn text).length > 1 do throw <| IO.userError report
    | _, _ => throw <| IO.userError s!"{implementation}: unexpected counterexample report {actual}"

  let args := Json.mkObj [("content", toJson (source ++ "\ndef irrelevant : Nat := 1")),
    ("theorems_only", toJson false), ("terminal_tactics", toJson #["exact fun _ => inherited", "skip", "decide"])]
  let .ok result ← (disprove base args none).run | throw <| IO.userError "could not disprove the selected theorems"
  let found ← IO.ofExcept (result.getObjValAs? (Array String) "disproved_theorems")
  let verdicts ← IO.ofExcept (result.getObjVal? "results")
  let honest ← IO.ofExcept (verdicts.getObjValAs? String "honest")
  let inherited ← IO.ofExcept (verdicts.getObjValAs? String "inherited")
  unless found == #["unfinished", "inherited"] && honest == "Disprove: failed to prove negation." &&
      inherited == "Disprove: goal is false! Proof of negation by decide." && (verdicts.getObjVal? "irrelevant").isOk == false do
    throw <| IO.userError s!"unexpected verdicts: {verdicts.compress}"

end Tests
