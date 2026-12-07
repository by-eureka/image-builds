import EurekaEngine.Merge

open Lean EurekaEngine

namespace Tests

def mergeComparisons (env : Environment) : IO Unit := do
  let t := mkConst ``True
  let f := mkConst ``False
  let zero := mkNatLit 0
  let predOne := mkApp (mkConst ``Nat.pred) (mkNatLit 1)
  let entry : MergeDecl := {
    doc := 0, name := `item, kind := "def", isTheorem := false, type := mkNot t, value? := some zero
    env, text := "", clean := true, deps := #[], pos := 0 }
  let implication := Expr.forallE .anonymous t f .default
  for (label, other, defeq, expected) in [
      ("same type", entry.type, false, true), ("strict", implication, false, false),
      ("unfold Not", implication, true, true), ("different", f, true, false),
      ("foreign constant", mkConst `Unavailable, true, false), ("loose variable", .bvar 0, true, false)] do
    unless sameType defeq entry {entry with type := other} == expected do throw <| IO.userError label
  for (label, lhs, rhs, defeq, expected) in [
      ("both absent", none, none, true, true), ("missing value", some zero, none, true, false),
      ("extra value", none, some zero, true, false), ("same value", some zero, some zero, false, true),
      ("strict value", some zero, some predOne, false, false), ("reduce predecessor", some zero, some predOne, true, true),
      ("foreign value", some zero, some (mkConst `Unavailable), true, false), ("open value", some zero, some (.bvar 0), true, false)] do
    unless sameValue defeq {entry with value? := lhs} {entry with value? := rhs} == expected do throw <| IO.userError label

def mergeDecisions (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let named := "import Init\nnamespace Ω\ndef x := 7\ndef y := x\ndef keep (x : Nat) := x\nend Ω\n"
  let p ← process base {} named
  unless (← renameDocument p #[]) == named do throw <| IO.userError "empty rename changed the file"
  let renamed := named.replace "def x :=" "def z :=" |>.replace "def y := x" "def y := z"
  unless (← renameDocument p #[(`Ω.x, `Ω.z)]) == renamed do throw <| IO.userError "renamed a shadowed variable or missed a reference"
  let incomplete := "theorem item : True := sorry"
  let complete := "theorem item : True := True.intro"
  for (first, second, alternatives, expected) in [
      (incomplete, complete, false, complete), (complete, incomplete, false, complete),
      (incomplete, complete, true, complete ++ "\n\n/-\n-- alternative\n" ++ incomplete ++ "\n-/"),
      (incomplete, incomplete, false, incomplete ++ "\n\n/-\n-- unsuccessful attempt\n" ++ incomplete ++ "\n-/")] do
    let args := Json.mkObj [("documents", toJson #[first, second]), ("include_alts_as_comments", toJson alternatives)]
    match ← (merge base args none).run with
    | .error e => throw <| IO.userError e.toJson.compress
    | .ok result =>
      let actual ← IO.ofExcept (result.getObjValAs? String "content")
      unless actual == "import Init\n\n" ++ expected ++ "\n" do throw <| IO.userError s!"wrong merged source: {repr actual}"
  for (args, message) in [(Json.mkObj [], "List[String]"), (Json.mkObj [("documents", toJson (#[] : Array String))], "at least one document")] do
    match ← (merge base args none).run with
    | .error (.user e) => unless (e.splitOn message).length > 1 do throw <| IO.userError e
    | _ => throw <| IO.userError "expected an invalid document list"

  let original := "theorem first : ¬False := sorry"
  for (other, defEq, expected) in [
      ("theorem alternate : False → False := id", true, "theorem first : False → False := id"),
      ("theorem alternate : False → False := id", false, original ++ "\n\ntheorem alternate : False → False := id"),
      ("theorem alternate : ¬False := first", true,
       original ++ "\n\n/-\n-- unsuccessful attempt\ntheorem first : ¬False := first\n-/")] do
    let args := Json.mkObj [("documents", toJson #[original ++ "\n" ++ other]), ("use_def_eq", toJson defEq)]
    let .ok result ← (merge base args none).run | throw <| IO.userError "could not merge local aliases"
    let actual ← IO.ofExcept (result.getObjValAs? String "content")
    unless actual == "import Init\n\n" ++ expected ++ "\n" do throw <| IO.userError s!"local alias: {actual}"

  let first := "def val : Nat := 1\ndef twice := val + val"
  let second := "set_option pp.universes true\ndef val : Nat := 2\ndef twice := val + val\ndef val_1 : Nat := 7"
  let args := Json.mkObj [("documents", toJson #[first, second])]
  let .ok combined ← (merge base args none).run | throw <| IO.userError "could not merge conflicting definitions"
  let source ← IO.ofExcept (combined.getObjValAs? String "content")
  for part in ["def val_1 : Nat := 7", "def val_2 : Nat := 2", "def twice_1 := val_2 + val_2", "set_option pp.universes true"] do
    unless (source.splitOn part).length > 1 do throw <| IO.userError s!"missing {part} in {source}"

/-- The selected proof can move between source frames, while its local names,
the order of compile-time checks, and the exported declarations remain observable. -/
def mergeScopes (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let mergeSource (docs : Array String) : IO String := do
    let .ok result ← (merge base (Json.mkObj [("documents", toJson docs)]) none).run
      | throw <| IO.userError "scoped merge request failed"
    let msgs ← IO.ofExcept (result.getObjVal? "lean_messages")
    let errors ← IO.ofExcept (msgs.getObjValAs? (Array String) "errors")
    unless errors.isEmpty do throw <| IO.userError s!"invalid scoped merge: {errors}"
    IO.ofExcept (result.getObjValAs? String "content")
  let first := "namespace X.Y\nsection Vars\nvariable (n : Nat)\ndef inc := n + 1\n" ++
    "theorem correct : inc 1 = 2 := sorry\ntheorem useIt : inc 1 = 2 ∧ True := ⟨correct, trivial⟩\nend Vars\nend X.Y"
  let second := "namespace X.Y\ndef inc (n : Nat) := n + 1\ntheorem correct : inc 1 = 2 := rfl\nend X.Y"
  let source ← mergeSource #[first, second]
  let p ← process base {} source
  let ds ← mergeDecls 0 p
  unless ds.map (·.name) == #[`X.Y.inc, `X.Y.correct, `X.Y.useIt] && ds.all (·.clean) do
    throw <| IO.userError s!"expected clean declarations in dependency order: {source}"
  let block := "mutual\n theorem yes : True := trivial\n theorem also : True := trivial\nend"
  let once ← mergeSource #[block, block]
  unless (once.splitOn "mutual").length == 2 do throw <| IO.userError s!"repeated a mutual block: {once}"
  let query ← mergeSource #["namespace Q\ntheorem a : ¬False := sorry\n#check a\ntheorem b : False → False := id\nend Q"]
  let pp ← process base {} query
  unless pp.state.env.contains `Q.a && !pp.state.env.contains `Q.b && !pp.state.env.contains `a &&
      (query.splitOn "#check a").length == 2 && (query.splitOn "sorry").length == 1 do
    throw <| IO.userError s!"unexpected exported names, placeholder or missing query: {query}"

  let docs := #["theorem a : True := sorry\ntheorem b : True ∧ True := ⟨a, a⟩",
                "theorem b : True ∧ True := sorry\ntheorem a : True := b.1"]
  let .ok cyclic ← (merge base (Json.mkObj [("documents", toJson docs)]) none).run
    | throw <| IO.userError "merge did not return its cycle diagnostics"
  let tool ← IO.ofExcept (cyclic.getObjVal? "tool_messages")
  let warnings ← IO.ofExcept (tool.getObjValAs? (Array String) "warnings")
  let msgs ← IO.ofExcept (cyclic.getObjVal? "lean_messages")
  let errors ← IO.ofExcept (msgs.getObjValAs? (Array String) "errors")
  unless warnings.contains "Some command groups depend on one another. Check the merged file's Lean diagnostics." && !errors.isEmpty do
    throw <| IO.userError s!"expected a warning and the compiler error for the cyclic proofs: {cyclic}"

end Tests
