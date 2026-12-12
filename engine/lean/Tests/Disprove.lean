import EurekaEngine.Disprove

open Lean EurekaEngine

namespace Tests

def disproofModuleImports (env : Environment) : IO Unit := do
  let exported := if (Parser.runParserCategory env `command "public section").isOk then "public " else ""
  let source := s!"module\n{exported}import Init\n{exported}theorem claim : (0 : Nat) < 0 := sorry\n"
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let base ← loadStrictHeaders base (({} : Options).setBool `experimental.module true) #[source]
  let args := Json.mkObj [("content", toJson source), ("ignore_imports", toJson false),
    ("terminal_tactics", toJson #["exact Nat.lt_irrefl 0"])]
  let .ok result ← (disprove base args none).run
    | throw <| IO.userError "could not disprove the claim using an imported theorem"
  let outcomes ← IO.ofExcept (result.getObjVal? "disproof_outcomes")
  unless outcomes == Json.mkObj [("claim", toJson "negation_proved")] do
    throw <| IO.userError s!"the imported theorem did not refute the claim: {result}"
  let noClaim := s!"module\n{exported}import Init\ndef witness := 0\n"
  let base ← loadStrictHeaders base (({} : Options).setBool `experimental.module true) #[noClaim]
  let args := Json.mkObj [("content", toJson noClaim), ("ignore_imports", toJson false)]
  let .ok result ← (disprove base args none).run
    | throw <| IO.userError "disproof could not process a module with no theorems"
  let messages ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
  let disproved ← IO.ofExcept (result.getObjValAs? (Array String) "disproved_theorems")
  unless messages.errors.isEmpty && disproved.isEmpty &&
      (← IO.ofExcept (result.getObjVal? "disproof_outcomes")) == Json.mkObj [] &&
      (← IO.ofExcept (result.getObjVal? "negated")) == Json.mkObj [] do
    throw <| IO.userError s!"disproof returned results for a module with no theorems: {result}"

def disproofPrintedInstances (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let setup := "import Init\nclass Rating where\n  amount : Nat\n" ++
    "instance (priority := low) ambient : Rating := ⟨0⟩\n" ++
    "namespace Scores\nscoped instance (priority := high) boosted : Rating := ⟨1⟩\nend Scores\n"
  for opening in ["open scoped Scores in\n", "open scoped Scores\n",
      "attribute [local instance 9999] Scores.boosted\n"] do
    let wrong := opening ++ "theorem wrong : Rating.amount = 0 := sorry\n"
    let source := setup ++ "theorem ordinary : Rating.amount = 0 := rfl\n" ++ wrong
    let args := Json.mkObj [("content", toJson source), ("terminal_tactics", toJson #["decide"])]
    let .ok result ← (disprove base args none).run
      | throw <| IO.userError "could not disprove the scoped claim"
    let outcomes ← IO.ofExcept (result.getObjVal? "disproof_outcomes")
    let goals ← IO.ofExcept (result.getObjVal? "negated")
    let goal ← IO.ofExcept (goals.getObjValAs? String "wrong")
    let ordinary ← IO.ofExcept (goals.getObjValAs? String "ordinary")
    let candidate := setup ++ s!"theorem wrong : {goal} := by decide\n"
    let verify (content : String) := do
      let args := Json.mkObj [("content", toJson content), ("formal_statement", toJson (setup ++ wrong)),
        ("verify_negation", toJson true)]
      let .ok result ← (verifyProof base args none).run
        | throw <| IO.userError "could not verify the negated goal"
      IO.ofExcept (result.getObjVal? "negation")
    let acceptance ← verify candidate
    let rejection ← verify (setup ++ s!"theorem wrong : {ordinary} := sorry\n")
    let reports ← IO.ofExcept (rejection.getObjValAs? Msgs "tool_messages")
    unless outcomes == Json.mkObj [("wrong", toJson "negation_proved"),
        ("ordinary", toJson "inconclusive")] &&
        (← IO.ofExcept (acceptance.getObjValAs? Bool "okay")) && ordinary == "¬Rating.amount = 0" &&
        reports.errors.any (fun message => (message.splitOn "Scores.boosted").length > 1) do
      throw <| IO.userError s!"printed disproof lost its scoped instance: {result}\n{acceptance}\n{rejection}"
  let source := setup ++ "open scoped Scores\ntheorem wrong : Rating.amount = 0 := sorry\n"
  for (options, expected) in [
      (Json.mkObj [("pp.analyze", toJson false)], "¬Rating.amount = 0"),
      (Json.mkObj [("pp.analyze.checkInstances", toJson false)], "¬Rating.amount = 0"),
      (Json.mkObj [("pp.analyze", toJson true), ("pp.analyze.checkInstances", toJson true)],
        "¬Rating.amount (self := Scores.boosted) = 0")] do
    let args := Json.mkObj [("content", toJson source), ("delab_options", options),
      ("terminal_tactics", toJson #["decide"])]
    let .ok result ← (disprove base args none).run
      | throw <| IO.userError "could not disprove the scoped claim with explicit printer options"
    let goals ← IO.ofExcept (result.getObjVal? "negated")
    let outcomes ← IO.ofExcept (result.getObjVal? "disproof_outcomes")
    unless goals == Json.mkObj [("wrong", toJson expected)] &&
        outcomes == Json.mkObj [("wrong", toJson "negation_proved")] do
      throw <| IO.userError s!"unexpected disproof with printer options {options.compress}: {result}"
  let scopedSyntax := "namespace Scores\nscoped notation \"RESULT\" => true\nend Scores\nopen scoped Scores\n"
  for notationSetup in [scopedSyntax, "local notation \"RESULT\" => true\n"] do
    let source := "import Init\n" ++ notationSetup ++ "theorem wrong : RESULT = false := sorry\n"
    let args := Json.mkObj [("content", toJson source), ("terminal_tactics", toJson #["decide"])]
    let .ok result ← (disprove base args none).run
      | throw <| IO.userError "could not disprove the claim with local notation"
    let goals ← IO.ofExcept (result.getObjVal? "negated")
    let goal ← IO.ofExcept (goals.getObjValAs? String "wrong")
    let proof ← process base {} s!"import Init\nexample : {goal} := by decide\n"
    unless !proof.hasErrors && goal == "¬true = false" do
      throw <| IO.userError s!"printed disproof depends on local notation: {result}"

private def disproofWithoutTheorems (base : BaseEnv) : IO Unit := do
  for (source, hasErrors) in [
      ("import Init\ndef n : Nat := 1", false),
      ("import Init\ndef n : Nat := true", true)] do
    let args := Json.mkObj [("content", toJson source)]
    let .ok result ← (disprove base args none).run
      | throw <| IO.userError "could not check a source file without theorems"
    let messages ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    unless (!messages.errors.isEmpty) == hasErrors do
      throw <| IO.userError s!"unexpected compiler diagnostics: {result}"
    for field in ["negated", "disproof_outcomes", "results"] do
      unless (← IO.ofExcept (result.getObjVal? field)) == Json.mkObj [] do
        throw <| IO.userError s!"unexpected disproof data for {field}: {result}"
    unless (← IO.ofExcept (result.getObjValAs? (Array String) "disproved_theorems")).isEmpty do
      throw <| IO.userError s!"reported a disproof for a file without theorems: {result}"

def disproofAttempts (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  disproofWithoutTheorems base
  let source := "import Init\ntheorem unfinished : False := sorry\n" ++
    "theorem inherited : False := unfinished\ntheorem honest : True := trivial\n" ++
    "axiom assumed : True\ntheorem conditional : True := assumed"
  let p ← process base {} source
  for (goal, tactic, failure) in [
      (mkConst ``True, "exact honest", none), (mkNot (mkConst ``False), "decide", none),
      (mkConst ``True, "as_aux_lemma => exact honest", none),
      (mkConst ``True, "exact (fun (_ : Type _) => True.intro) PUnit", none),
      (mkConst ``True, "exact Classical.choice (Nonempty.intro True.intro)", none),
      (mkConst ``True, "exact assumed", some "nonstandard axiom 'assumed'"),
      (mkConst ``True, "exact conditional", some "nonstandard axiom 'assumed'"),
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

  let witnessReport := "===================\nFound a counter-example!\nx := ()\n(0 shrinks)\n-------------------"
  let tacticSource := "import Lean\nopen Lean Elab Tactic\nelab \"plausible\" : tactic => "
  let tacticBase ← loadStrictHeaders base {} #[tacticSource]
  for (implementation, expected) in [
      ("do evalTactic (← `(tactic| exact True.intro))", none),
      ("throwError \"no samples available\"", none),
      ("throwError \"Missing Testable for «Found a counter-example!»\"", none),
      ("throwError \"===================\\nFound a counter-example!\\nx := ()\"", none),
      (s!"throwError {reprStr ("\n" ++ witnessReport ++ "\n")}", some witnessReport)] do
    let fixture ← process tacticBase { ignoreImports := false } (tacticSource ++ implementation)
    unless !fixture.hasErrors do
      throw <| IO.userError s!"the Plausible fixture did not elaborate: {(← fixture.leanMessages).errors}"
    let actual ← plausibleCounterexample fixture (mkConst ``True)
    unless actual == expected do
      throw <| IO.userError s!"{implementation}: unexpected counterexample report {actual}"

  let args := Json.mkObj [("content", toJson (source ++ "\ndef irrelevant : Nat := 1")),
    ("theorems_only", toJson false), ("terminal_tactics", toJson #["exact fun _ => inherited", "skip", "decide"])]
  let .ok result ← (disprove base args none).run | throw <| IO.userError "could not disprove the selected theorems"
  let found ← IO.ofExcept (result.getObjValAs? (Array String) "disproved_theorems")
  let outcomes ← IO.ofExcept (result.getObjVal? "disproof_outcomes")
  let verdicts ← IO.ofExcept (result.getObjVal? "results")
  let honest ← IO.ofExcept (verdicts.getObjValAs? String "honest")
  let inherited ← IO.ofExcept (verdicts.getObjValAs? String "inherited")
  unless found == #["unfinished", "inherited"] && honest == "Disprove: failed to prove negation." &&
      inherited == "Disprove: goal is false! Proof of negation by decide." && (verdicts.getObjVal? "irrelevant").isOk == false do
    throw <| IO.userError s!"unexpected verdicts: {verdicts.compress}"
  unless outcomes == Json.mkObj [("unfinished", toJson "negation_proved"),
      ("inherited", toJson "negation_proved"), ("honest", toJson "inconclusive"),
      ("conditional", toJson "inconclusive")] do
    throw <| IO.userError s!"unexpected disproof outcomes: {outcomes.compress}"
  let witnessSource := tacticSource ++ s!"throwError {reprStr witnessReport}\n" ++
    "theorem falseClaim : False := sorry\ntheorem malformed : Nat.zero := by trivial"
  let witnessArgs := Json.mkObj [("content", toJson witnessSource),
    ("ignore_imports", toJson false), ("terminal_tactics", toJson (#[] : Array String))]
  let .ok witness ← (disprove tacticBase witnessArgs none).run
    | throw <| IO.userError "disproof did not return its counterexample"
  let evidence ← IO.ofExcept (witness.getObjVal? "disproof_outcomes")
  let messages ← IO.ofExcept (witness.getObjValAs? Msgs "lean_messages")
  let verdicts ← IO.ofExcept (witness.getObjVal? "results")
  let report ← IO.ofExcept (verdicts.getObjValAs? String "falseClaim")
  unless evidence == Json.mkObj [("falseClaim", toJson "counterexample")] &&
      !messages.errors.isEmpty && report == "Disprove: Plausible reported a counterexample.\n\n" ++ witnessReport do
    throw <| IO.userError s!"disproof lost the witness or reported an invalid statement: {witness}"

def disproofAuditsCheckedStatement (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let source := "import Init\naxiom premise : Nat\ndef unfinished : Nat := sorry\n" ++
    "noncomputable def honest : Nat := Classical.choice ⟨0⟩\n" ++
    "abbrev impossible (_ : Nat) : Prop := False\n" ++
    "theorem conditional : impossible premise := sorry\n" ++
    "theorem incomplete : impossible unfinished := sorry\n" ++
    "theorem independent : impossible honest := sorry\n"
  let p ← process base {} source
  unless !p.hasErrors do throw <| IO.userError "the statement fixture did not elaborate"
  for (name, expected) in [
      (`conditional, some "proof depends on nonstandard axiom 'premise'"),
      (`incomplete, some "proof is incomplete"),
      (`independent, none)] do
    let some info := p.state.env.find? name | throw <| IO.userError s!"missing theorem {name}"
    let actual ← runTacticOn p (mkNot info.type) "exact @id False"
    match actual, expected with
    | .proved, none => pure ()
    | .failed message, some reason =>
      unless message == reason do throw <| IO.userError s!"wrong audit result for {name}: {message}"
    | .proved, some _ => throw <| IO.userError s!"disproof overlooked an assumption in {name}"
    | .failed message, none => throw <| IO.userError s!"disproof rejected {name}: {message}"

def disproofSharesDependencyAudit (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let measure (count : Nat) : IO Nat := do
    let definitions := (List.range (count - 1)).map fun i => s!"def stage{i+1} : Nat := stage{i}\n"
    let p ← process base {} ("import Init\ndef stage0 : Nat := 0\n" ++ String.join definitions)
    unless !p.hasErrors do throw <| IO.userError "the shared dependency chain did not elaborate"
    let names := (List.range count).map fun i => s!"stage{i}"
    let tactic := "exact fun h => let items : List Nat := [" ++ ",".intercalate names ++
      "]; if items.isEmpty then h else h"
    let before ← IO.getNumHeartbeats
    let outcome ← runTacticOn p (mkNot (mkConst ``False)) tactic
    let cost := (← IO.getNumHeartbeats) - before
    let .proved := outcome
      | throw <| IO.userError s!"could not check the proof with {count} shared dependencies"
    return cost
  let small ← measure 128
  let large ← measure 512
  -- A fourfold larger chain should stay well below a separate walk for each reference.
  unless large < 7 * small do
    throw <| IO.userError s!"shared dependency audit allocations grew from {small} to {large}"

def disproofTacticDiagnostics (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let source := "import Lean\nopen Lean Elab Tactic\n" ++
    "elab \"diagnosedProof\" : tactic => do\n" ++
    "  evalTactic (← `(tactic| exact True.intro))\n" ++
    "  logError \"first proof diagnostic\"\n  logWarning \"fixture warning\"\n" ++
    "  logError \"second proof diagnostic\"\n" ++
    "elab \"interruptedProof\" : tactic => Lean.throwInterruptException\n" ++
    "elab \"droppedGoal\" : tactic => replaceMainGoal []\n" ++
    "elab \"illTypedAssignment\" : tactic => do\n" ++
    "  let goal ← getMainGoal\n  goal.assign (mkConst ``True.intro)\n  replaceMainGoal []\n"
  let base ← loadStrictHeaders base {} #[source]
  let p ← process base { ignoreImports := false } source
  unless !p.hasErrors do
    throw <| IO.userError s!"the tactic fixtures did not elaborate: {(← p.leanMessages).errors}"
  let .failed reason ← runTacticOn p (mkConst ``True) "diagnosedProof"
    | throw <| IO.userError "disproof accepted a proof with logged errors"
  unless reason == "first proof diagnostic\nsecond proof diagnostic" do
    throw <| IO.userError s!"wrong diagnostics from the tactic: {reason}"
  let .failed "proof is incomplete" ← runTacticOn p (mkConst ``True) "droppedGoal"
    | throw <| IO.userError "disproof accepted an unassigned goal"
  for skipKernelTC in [false, true] do
    let candidate := { p with opts := p.opts.setBool `debug.skipKernelTC skipKernelTC }
    let .failed message ← runTacticOn candidate (mkNot (mkConst ``True)) "illTypedAssignment"
      | throw <| IO.userError "disproof accepted a tactic with an ill-typed assignment"
    unless (message.toLower.splitOn "kernel").length > 1 do
      throw <| IO.userError s!"missing kernel diagnostic: {message}"
    let .proved ← runTacticOn candidate (mkNot (mkConst ``False)) "decide"
      | throw <| IO.userError "disproof rejected a valid proof after an ill-typed assignment"
  let .error (.runtime "lean worker timeout after 1.0s" (some "LeanTimeout")) ←
    (tryLeanIO 1 (runTacticOn p (mkConst ``True) "interruptedProof")).run
    | throw <| IO.userError "tactic evaluation consumed the interrupt"

def disproofTacticScripts (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let p ← process base {} "import Init\ntheorem ready : True := trivial\n"
  let goal := mkNot (mkConst ``False)
  let literal := "intro h\nlet label := \"α\nβ\"\nhave : label = \"α\\nβ\" := rfl\nexact h"
  for script in ["intro h; exact h", "intro h\nexact h", "  intro h\n  exact h",
      "intro h -- α\r\nexact h -- close β", literal] do
    match ← runTacticOn p goal script with
    | .proved => pure ()
    | .failed message => throw <| IO.userError s!"script {repr script} failed: {message}"
  for (script, expected) in [("intro h\nskip", "goals remain"),
      ("intro h\nsorry", "proof is incomplete"), ("intro h\nexact", "could not parse tactic")] do
    let .failed message ← runTacticOn p goal script
      | throw <| IO.userError s!"accepted incomplete or malformed script {repr script}"
    unless (message.splitOn expected).length > 1 do
      throw <| IO.userError s!"wrong diagnostic for {repr script}: {message}"

def disproofCancellation (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let p ← process base {} "import Init\ntheorem ready : True := trivial\n"
  let token ← IO.CancelToken.new
  token.set
  let .error (.runtime "lean worker timeout after 0.125s" (some "LeanTimeout")) ←
    (tryLeanIO 0.125 (runTacticOn p (mkConst ``True) "exact ready" (some token))).run
    | throw <| IO.userError "an interrupted tactic returned an ordinary proof result"
  let .proved ← runTacticOn p (mkConst ``True) "exact ready"
    | throw <| IO.userError "cancellation leaked into the next scratch tactic"
  let args := Json.mkObj [("content", toJson "import Init\ntheorem candidate : False := sorry"),
    ("terminal_tactics", toJson #["decide"]), ("timeout_seconds", toJson (0.125 : Float))]
  let .error (.runtime "lean worker timeout after 0.125s" (some "LeanTimeout")) ←
    (disprove base args (some token)).run
    | throw <| IO.userError "a cancelled disproof request did not return the timeout"
  let .ok retry ← (disprove base args none).run
    | throw <| IO.userError "could not retry the cancelled disproof"
  let disproved ← IO.ofExcept (retry.getObjValAs? (Array String) "disproved_theorems")
  unless disproved == #["candidate"] do
    throw <| IO.userError s!"cancellation affected the next disproof: {retry}"

def disproofUniverses (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let claim := "theorem impossible.{u} : ∀ α : Type u, α → False := sorry\n"
  let tactic := "exact fun h => h PUnit.{u + 1} PUnit.unit"
  let args := Json.mkObj [("content", toJson ("import Init\n" ++ claim)),
    ("terminal_tactics", toJson #[tactic])]
  let .ok result ← (disprove base args none).run
    | throw <| IO.userError "could not disprove the universe-polymorphic theorem"
  let outcomes ← IO.ofExcept (result.getObjVal? "disproof_outcomes")
  let negated ← IO.ofExcept (result.getObjVal? "negated")
  let statement ← IO.ofExcept (negated.getObjValAs? String "impossible")
  let checked ← process base {} ("import Init\nuniverse u\nexample : " ++ statement ++
    " := by " ++ tactic ++ "\n")
  unless outcomes == Json.mkObj [("impossible", toJson "negation_proved")] &&
      !checked.hasErrors do
    let errors := (← checked.leanMessages).errors
    throw <| IO.userError s!"could not reuse the negation {statement}: {errors}\n{result}"

def disproofNumeralTypes (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let source := "import Init\ntheorem answer : (1 : Int) - 2 = 0 := sorry\n"
  let args := Json.mkObj [("content", toJson source), ("terminal_tactics", toJson #["decide"])]
  let .ok result ← (disprove base args none).run
    | throw <| IO.userError "could not disprove the integer theorem"
  let outcomes ← IO.ofExcept (result.getObjVal? "disproof_outcomes")
  let negated ← IO.ofExcept (result.getObjVal? "negated")
  let statement ← IO.ofExcept (negated.getObjValAs? String "answer")
  let checked ← process base {} ("import Init\nexample : " ++ statement ++ " := by decide\n")
  unless outcomes == Json.mkObj [("answer", toJson "negation_proved")] && !checked.hasErrors do
    throw <| IO.userError s!"could not prove the returned integer negation: {statement}"

def disproofDeclarationScope (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let source := "import Init\nnamespace Scoped\n" ++
    "private theorem witness : ¬ (0 < 0) := Nat.lt_irrefl 0\n" ++
    "local notation \"proofHere\" => witness\n" ++
    "theorem inside : 0 < 0 := sorry\nend Scoped\n" ++
    "theorem outside : 0 < 0 := sorry\n" ++
    "theorem provedLater : ¬ (0 < 0) := Nat.lt_irrefl 0\n" ++
    "namespace Refutations\ntheorem opened : ¬ (0 < 0) := Nat.lt_irrefl 0\nend Refutations\n" ++
    "open Refutations in\nmutual\n  theorem first : 0 < 0 := sorry\n" ++
    "  theorem second : 0 < 0 := sorry\nend\n"
  for (tactic, targets, expected) in [
      ("exact proofHere", #["Scoped.inside", "outside"], #["Scoped.inside"]),
      ("exact provedLater", #["Scoped.inside"], #["Scoped.inside"]),
      ("exact opened", #["first", "second", "outside"], #["first", "second"])] do
    let args := Json.mkObj [("content", toJson source), ("names", toJson targets),
      ("terminal_tactics", toJson #[tactic])]
    let .ok result ← (disprove base args none).run | throw <| IO.userError "disprove failed"
    let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    let proved ← IO.ofExcept (result.getObjValAs? (Array String) "disproved_theorems")
    unless lean.errors.isEmpty && proved == expected do
      throw <| IO.userError s!"disproof with {tactic} returned {result}"

def disproofLargeMutualScopes (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let header := r#"import Init
namespace Evidence
scoped syntax "refute_local" : tactic
macro_rules | `(tactic| refute_local) => `(tactic| exact id)
end Evidence
"#
  let targets (stem : String) := (List.range 128).toArray.map fun n => s!"{stem}{n}"
  let block (names : Array String) := "mutual\n" ++
    "\n".intercalate (names.toList.map fun name => s!"  theorem {name} : False := sorry") ++ "\nend\n"
  let localNames := targets "localClaim"
  let ambientNames := targets "ambientClaim"
  let source := header ++ "open scoped Evidence in\n" ++ block localNames ++ block ambientNames
  let args := Json.mkObj [("content", toJson source),
    ("terminal_tactics", toJson #["refute_local"])]
  let .ok result ← (disprove base args none).run
    | throw <| IO.userError "disproof failed for the mutual blocks"
  let messages ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
  let disproved ← IO.ofExcept (result.getObjValAs? (Array String) "disproved_theorems")
  let outcomes ← IO.ofExcept (result.getObjVal? "disproof_outcomes")
  let fields (names : Array String) (verdict : String) :=
    names.toList.map fun name => (name, toJson verdict)
  unless messages.errors.isEmpty && disproved == localNames &&
      outcomes == Json.mkObj (fields localNames "negation_proved" ++ fields ambientNames "inconclusive") do
    throw <| IO.userError s!"mutual disproofs lost a declaration scope: {result}"

def disproofProofOnlyUniverses (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let source := "import Init\nsection\nuniverse v\n" ++
    "theorem sectionTarget : False := sorry\n" ++
    "theorem explicitTarget.{u} : False := by\n  let T := Type u\n  sorry\n" ++
    "end\ntheorem outside : False := sorry\n"
  for (level, expected) in [("u", #["explicitTarget"]), ("v", #["sectionTarget", "explicitTarget"])] do
    let tactic := s!"exact (by let T := Type {level}; exact id)"
    let args := Json.mkObj [("content", toJson source), ("terminal_tactics", toJson #[tactic])]
    let .ok result ← (disprove base args none).run
      | throw <| IO.userError "disproof with a local universe failed"
    let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    let proved ← IO.ofExcept (result.getObjValAs? (Array String) "disproved_theorems")
    unless lean.errors.isEmpty && proved == expected do
      throw <| IO.userError s!"unexpected disproofs with universe {level}: {result}"

def disproofCommandLocalUniverses (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let source := r#"import Init
open Lean
macro "claims " level:ident first:ident second:ident : command => do
  let scopedClaim ← `(command| universe $level in theorem $first : False := sorry)
  let sibling ← `(command| theorem $second : False := sorry)
  return ⟨mkNullNode #[scopedClaim, sibling]⟩
macro "localLevel " level:ident : command => `(command| universe $level)
universe u in
set_option pp.universes true in
universe v w in
mutual
  theorem insideA : False := sorry
  theorem insideB : False := sorry
end
claims u generated sibling
localLevel u in
theorem fromMacro : False := sorry
theorem outside : False := sorry
"#
  for (level, names, expected) in [
      ("u", #[], #["insideA", "insideB", "generated", "fromMacro"]),
      ("(max u v w)", #[], #["insideA", "insideB"]),
      ("(max u v w)", #["insideB"], #["insideB"]),
      ("u", #["generated"], #["generated"]),
      ("u", #["sibling"], #[])] do
    let tactic := s!"exact (by let T := Type {level}; exact id)"
    let selection := if names.isEmpty then [] else [("names", toJson names)]
    let args := Json.mkObj (selection ++ [("content", toJson source), ("terminal_tactics", toJson #[tactic])])
    let .ok result ← (disprove base args none).run
      | throw <| IO.userError "disproof with a command-local universe failed"
    let messages ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    let proved ← IO.ofExcept (result.getObjValAs? (Array String) "disproved_theorems")
    unless messages.errors.isEmpty && proved == expected do
      throw <| IO.userError s!"unexpected disproofs with universe {level}: {result}"

def disproofMacroUniverseScopes (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let source := r#"import Init
open Lean
macro "pairUniverses " u:ident v:ident : command => do
  let first ← `(command| universe $u)
  let second ← `(command| universe $v)
  return ⟨mkNullNode #[first, second]⟩
macro "scopedClaim " u:ident a:ident b:ident : command => do
  let start ← `(command| section)
  let levels ← `(command| universe $u)
  let inside ← `(command| theorem $a : False := sorry)
  let close ← `(command| end)
  let outside ← `(command| theorem $b : False := sorry)
  return ⟨mkNullNode #[start, levels, inside, close, outside]⟩
macro "closeAndClaim " name:ident a:ident b:ident : command => do
  let inside ← `(command| theorem $a : False := sorry)
  let close ← `(command| end $name)
  let outside ← `(command| theorem $b : False := sorry)
  return ⟨mkNullNode #[inside, close, outside]⟩
pairUniverses u v in
theorem wrapped : False := sorry
scopedClaim u generated sibling
section Outer
universe w
closeAndClaim Outer beforeClose afterClose
theorem outside : False := sorry
"#
  for (level, names, expected) in [
      ("(max u v)", #[], #["wrapped"]),
      ("u", #[], #["wrapped", "generated"]),
      ("w", #[], #["beforeClose"]),
      ("u", #["generated"], #["generated"]),
      ("w", #["afterClose"], #[])] do
    let tactic := s!"exact (by let T := Type {level}; exact id)"
    let selection := if names.isEmpty then [] else [("names", toJson names)]
    let args := Json.mkObj (selection ++ [("content", toJson source), ("terminal_tactics", toJson #[tactic])])
    let .ok result ← (disprove base args none).run
      | throw <| IO.userError "disproof with a universe in a command macro failed"
    let messages ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    let proved ← IO.ofExcept (result.getObjValAs? (Array String) "disproved_theorems")
    unless messages.errors.isEmpty && proved == expected do
      throw <| IO.userError s!"unexpected macro disproofs with universe {level}: {result}"

  let customized := r#"import Lean
open Lean Elab Command
@[command_elab Lean.Parser.Command.declaration]
def passthroughDecl : CommandElab := fun stx => elabDeclaration stx
universe u in
theorem customized : False := sorry
theorem outside : False := sorry
"#
  let base ← loadStrictHeaders base {} #[customized]
  let args := Json.mkObj [("content", toJson customized), ("ignore_imports", toJson false),
    ("terminal_tactics", toJson #["exact (by let T := Type u; exact id)"])]
  let .ok result ← (disprove base args none).run
    | throw <| IO.userError "disproof with a custom declaration elaborator failed"
  let messages ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
  let proved ← IO.ofExcept (result.getObjValAs? (Array String) "disproved_theorems")
  unless messages.errors.isEmpty && proved == #["customized"] do
    throw <| IO.userError s!"unexpected disproofs with a custom declaration elaborator: {result}"

def disproofGeneratedDeclarations (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let source := r#"import Init
namespace Evidence
scoped syntax "refute_here" : tactic
macro_rules | `(tactic| refute_here) => `(tactic| exact id)
end Evidence
open Lean
macro (name := verdict_macro) "claims " first:ident second:ident value:ident : command => do
  let support ← `(command| syntax "claimSupportWord" : term)
  let scopedClaim ← `(command| open scoped Evidence in theorem $first : False := sorry)
  let otherClaim ← `(command| theorem $second : False := sorry)
  let definition ← `(command| def $value : Nat := 42)
  return ⟨mkNullNode #[support, scopedClaim, otherClaim, definition]⟩
namespace Trials
claims disputed sibling dataValue
end Trials
theorem outside : False := sorry
"#
  let disputed := ("Trials.disputed", "negation_proved")
  let sibling := ("Trials.sibling", "inconclusive")
  let outside := ("outside", "inconclusive")
  for (selection, expected) in [([], #[disputed, sibling, outside]),
      ([("names", toJson #["Trials.disputed"])], #[disputed]),
      ([("names", toJson #["sibling"])], #[sibling]),
      ([("indices", toJson (#[-2] : Array Int))], #[sibling]),
      ([("indices", toJson (#[-4, 0] : Array Int)), ("theorems_only", toJson false)], #[disputed]),
      ([("indices", toJson (#[2] : Array Int)), ("theorems_only", toJson false)], #[])] do
    let args := Json.mkObj <| [("content", toJson source), ("terminal_tactics", toJson #["refute_here"])] ++ selection
    let .ok result ← (disprove base args none).run
      | throw <| IO.userError s!"could not select a generated theorem: {selection}"
    let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    let outcomes ← IO.ofExcept (result.getObjVal? "disproof_outcomes")
    let disproved ← IO.ofExcept (result.getObjValAs? (Array String) "disproved_theorems")
    unless lean.errors.isEmpty && outcomes == Json.mkObj (expected.toList.map fun (name, outcome) => (name, toJson outcome)) &&
        disproved == (expected.filter (·.2 == "negation_proved")).map (·.1) do
      throw <| IO.userError s!"unexpected generated disproofs for {selection}: {result}"

  let namedMacro := r#"import Init
macro (name := refutation_lemma) "claim " n:ident : command => `(command| theorem $n : False := sorry)
claim disputed
"#
  let args := Json.mkObj [("content", toJson namedMacro), ("terminal_tactics", toJson #["exact id"])]
  let .ok result ← (disprove base args none).run
    | throw <| IO.userError "could not process the macro named refutation_lemma"
  let disproved ← IO.ofExcept (result.getObjValAs? (Array String) "disproved_theorems")
  unless disproved == #["disputed"] do
    throw <| IO.userError s!"the command named refutation_lemma lost its theorem: {result}"

def disproofHygienicDeclarations (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let source := "import Init\nmacro \"emit_claim\" : command => `(theorem hidden : False := sorry)\n" ++
    "emit_claim\nemit_claim\n"
  let checkArgs := Json.mkObj [("content", toJson source)]
  let .ok checked ← (EurekaEngine.check base checkArgs none).run
    | throw <| IO.userError "could not check the generated declarations"
  let names ← IO.ofExcept (checked.getObjValAs? (Array String) "failed_declarations")
  unless names == #["hidden", "hidden._generated_1"] do
    throw <| IO.userError s!"unexpected generated names in {checked}"
  let last := names[1]!
  let original ← collectElaboratedDecls (← process base {} source)
  let some legacy := original[1]? | throw <| IO.userError "missing generated declaration"
  unless legacy.userName.hasMacroScopes do throw <| IO.userError "invalid hygienic declaration fixture"
  for (fields, selected) in [([], names), ([("names", toJson #[last])], #[last]),
      ([("names", toJson #[legacy.userName.toString])], #[last]),
      ([("indices", toJson (#[-1] : Array Int))], #[last])] do
    let args := Json.mkObj <|
      [("content", toJson source), ("terminal_tactics", toJson #["exact id"])] ++ fields
    let .ok result ← (disprove base args none).run
      | throw <| IO.userError s!"disproof did not accept the selection {fields}"
    let names ← IO.ofExcept (result.getObjValAs? (Array String) "disproved_theorems")
    let outcomes ← IO.ofExcept (result.getObjVal? "disproof_outcomes")
    let negated ← IO.ofExcept (result.getObjVal? "negated")
    let messages ← IO.ofExcept (result.getObjVal? "results")
    let byName value := Json.mkObj (selected.toList.map fun name => (name, toJson value))
    unless names == selected && outcomes == byName "negation_proved" && negated == byName "¬False" &&
        messages == byName (DisproofOutcome.negationProved "exact id").describe.2 do
      throw <| IO.userError s!"disproof returned inconsistent names: {result}"

end Tests
