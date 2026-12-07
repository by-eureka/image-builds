import EurekaEngine.Extract

open Lean EurekaEngine

namespace Tests

private def extractResult (base : BaseEnv) (tool : Tool) (source : String)
    (options : List (String × Json) := []) : IO Json := do
  match ← (tool base (Json.mkObj (("content", toJson source) :: options)) none).run with
  | .ok r => pure r
  | .error e => throw <| IO.userError e.toJson.compress

def extraction (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let source := "import Init\nnamespace A\ndef num : Nat := 2\n" ++
    "theorem pair : num = 2 ∧ True := by\n  constructor\n  · rfl\n  · trivial\n" ++
    "theorem later : num + 1 = 3 := sorry\nattribute [simp] later\nend A"
  for tool in [extractDecls, extractTheorems] do
    let result ← extractResult base tool source
    let docs ← IO.ofExcept (result.getObjVal? "documents")
    let d ← IO.ofExcept (docs.getObjVal? "A.pair")
    let content ← IO.ofExcept (d.getObjValAs? String "content")
    let compiled ← process base {} content
    unless compiled.state.env.contains `A.pair && compiled.state.env.contains `A.num &&
        !compiled.state.env.contains `A.later && !compiled.cmds.any (fun c => c.messages.any (·.severity == .error)) do
      throw <| IO.userError s!"extracted file has the wrong declarations or errors: {content}"
    let deps ← IO.ofExcept (d.getObjValAs? (Array String) "local_type_dependencies")
    let tokens ← IO.ofExcept (d.getObjValAs? (Array String) "tokens")
    let actions ← IO.ofExcept (d.getObjValAs? Nat "proof_length")
    let unfinished ← IO.ofExcept ((← IO.ofExcept (docs.getObjVal? "A.later")).getObjValAs? Bool "is_sorry")
    unless deps.contains "A.num" && tokens.contains "constructor" && actions ≥ 3 && unfinished do
      throw <| IO.userError s!"wrong dependency, tokens, tactic count or proof status: {d}"
  let original ← process base {} ("def extra := 7\n" ++ source.replace "import Init\n" "")
  let declarations ← collectDecls original
  let some pair := declarations.find? (·.userName == `A.pair) | throw <| IO.userError "missing pair"
  let withExtra := selfContained original declarations pair #[`extra]
  unless (withExtra.splitOn "def extra").length == 2 do throw <| IO.userError "missing the requested local dependency"
  let opts : ExtractOptions := {
    names? := none, indices? := none, elaborateProofs := true, dependenciesOnly := false
    elaborate := true, theoremsOnly := false, ppOptions := {} }
  let doc ← documentOf original declarations pair opts false false
  let ordinary ← IO.ofExcept (doc.getObjValAs? String "content")
  unless (ordinary.splitOn "def extra").length == 1 do throw <| IO.userError "unrelated definition in standalone output"
  for options in [[("names", toJson #["A.pair"])], [("dependencies_only", toJson true)],
                  [("elaborate_proofs", toJson false)], [("elaborate", toJson false)]] do
    let result ← extractResult base extractDecls source options
    let docs ← IO.ofExcept (result.getObjVal? "documents")
    let d ← IO.ofExcept (docs.getObjVal? "A.pair")
    unless (← IO.ofExcept (d.getObjValAs? String "content")).isEmpty do
      throw <| IO.userError s!"unexpected source for {(Json.mkObj options).compress}"
  for (src, expected) in [("", #[0]), ("α\n", #[2]), ("a\r\nβ", #[2, 5])] do
    unless lineEnds src == expected do throw <| IO.userError s!"incorrect UTF-8 line ends for {src}"
  let states ← extractResult base extractProofStates source
  let rows ← IO.ofExcept (states.getObjValAs? (Array Json) "proof_states")
  let goals ← rows.mapM fun r => IO.ofExcept (r.getObjValAs? String "proof_state")
  unless goals.contains "no goals" && goals.any (fun s => (s.splitOn "⊢ True").length > 1) &&
      !(← IO.ofExcept (states.getObjValAs? Bool "truncated")) do
    throw <| IO.userError s!"missing intermediate or final proof state: {rows}"

/-- Test the public hashes without relying on a compiler-specific hash value. -/
def extractionTypeHashes (base : BaseEnv) : IO Unit := do
  let signature := "axiom sample.{u,v} (α : Type u) (β : Type v) (x : α) : x = x"
  let getHashes (src : String) := do
    let r ← extractResult base extractDecls src
    let docs ← IO.ofExcept (r.getObjVal? "documents")
    let d ← IO.ofExcept (docs.getObjVal? "sample")
    let raw ← IO.ofExcept (d.getObjValAs? Nat "type_hash")
    let unfolded ← IO.ofExcept (d.getObjValAs? Nat "unfolded_type_hash")
    return (raw, unfolded)
  let original ← getHashes signature
  let renamed := "axiom sample.{v,u} (α : Type v) (β : Type u) (a : α) : a = a"
  unless (← getHashes renamed) == original do throw <| IO.userError "renaming a bound universe changed the type hashes"
  for changed in [signature.replace "{u,v}" "{v,u}", signature.replace "Type u)" "Type (u+1))",
      signature.replace "(x : α) : x = x" "(x : β) : x = x"] do
    let (raw, unfolded) ← getHashes changed
    unless raw != original.1 && unfolded != original.2 do
      throw <| IO.userError s!"lost a type distinction in {changed}"

/-- Anonymous examples need kernel metadata without introducing names into the user's file. -/
def extractAnonymousExamples (base : BaseEnv) : IO Unit := do
  let src := "import Init\nnamespace Samples\ndef answer : Nat := 1\n" ++
    "example : Nat := answer\nset_option pp.universes true in\n  example : answer = 1 := rfl\n" ++
    "example : Nat := sorry\nend Samples"
  let processed ← process base { elaborateExamples := true } src
  let examples := (← collectDecls processed).filter (fun d => d.syn.kind == "example")
  let names := #[`_example_4_0, `_example_6_2, `_example_7_0]
  unless !processed.hasErrors && examples.map (·.userName) == names do
    throw <| IO.userError s!"unexpected anonymous declaration positions: {examples.map (·.userName)}"
  for d in examples do
    let some n := d.name? | throw <| IO.userError s!"missing metadata for {d.userName}"
    unless d.env.contains n && !processed.state.env.contains n do
      throw <| IO.userError s!"unexpected scope for {n}"
  let result ← extractResult base extractDecls src
  let docs ← IO.ofExcept (result.getObjVal? "documents")
  for (name, expectedType, valueDeps, hasSorry) in [
      ("_example_4_0", "Nat", #["Samples.answer"], false),
      ("_example_6_2", "Samples.answer = 1", #["Samples.answer"], false),
      ("_example_7_0", "Nat", #[], true)] do
    let d ← IO.ofExcept (docs.getObjVal? name)
    unless (← IO.ofExcept (d.getObjValAs? String "type")) == expectedType &&
        (← IO.ofExcept (d.getObjValAs? (Array String) "local_value_dependencies")) == valueDeps &&
        (← IO.ofExcept (d.getObjValAs? Bool "is_sorry")) == hasSorry do
      throw <| IO.userError s!"wrong metadata for {name}: {d}"

/-- Skipping theorem bodies must preserve definition bodies and the theorem's statement edges. -/
def extractionWithoutProofs (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let source := "def seed : Nat := 3\ndef value : Nat := seed\ndef hole : Nat := sorry\n" ++
    "theorem fact : value = seed := rfl\ntheorem witness : value = seed := fact"
  for proofs in [true, false] do
    for depsOnly in [true, false] do
      let result ← extractResult base extractDecls source [
        ("elaborate_proofs", toJson proofs), ("dependencies_only", toJson depsOnly)]
      let docs ← IO.ofExcept (result.getObjVal? "documents")
      let witness ← IO.ofExcept (docs.getObjVal? "witness")
      let hole ← IO.ofExcept (docs.getObjVal? "hole")
      let value ← IO.ofExcept (docs.getObjVal? "value")
      let names (d : Json) (key : String) := IO.ofExcept (d.getObjValAs? (Array String) key)
      let types ← names witness "local_type_dependencies"
      let values ← names witness "local_value_dependencies"
      unless types.size == 2 && types.contains "value" && types.contains "seed" &&
          values == (if proofs then #["fact"] else #[]) && (← names witness "external_value_dependencies").isEmpty do
        throw <| IO.userError s!"wrong statement or proof dependencies (proofs={proofs}, depsOnly={depsOnly}): {witness}"
      unless (← IO.ofExcept (hole.getObjValAs? Bool "is_sorry")) &&
          (← names hole "external_value_dependencies").contains "sorryAx" &&
          (← names value "local_value_dependencies") == #["seed"] do
        throw <| IO.userError s!"definition bodies changed under extraction options: {hole}, {value}"

end Tests
