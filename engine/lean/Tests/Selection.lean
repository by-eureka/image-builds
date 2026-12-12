import EurekaEngine.Repair

open Lean EurekaEngine

namespace Tests

private def entry (index start : Nat) (name : Name) (theoremKind : Bool := true) : SynDecl × Name :=
  let decl := Syntax.atom (.synthetic (RawPos.ofIdx start) (RawPos.ofIdx (start + 1))) "declaration"
  ({ (default : SynDecl) with cmdIndex := index, isTheorem := theoremKind, decl }, name)

private def choices := #[entry 1 11 `A.same, entry 3 31 `A.helper false, entry 4 41 `B.same,
  entry 6 61 `same, entry 7 71 `A.«lemma.part»]

private def selected (sel : Selection) (expected : Array Nat) : IO Unit := do
  let actual ← IO.ofExcept (resolveSelection sel choices)
  unless actual.declarationStarts.toList.eraseDups.toArray == expected do
    throw <| IO.userError s!"selection returned {actual.declarationStarts.toList}"

private def rejected (sel : Selection) (message : String) : IO Unit := do
  match resolveSelection sel choices with
  | .error actual => unless actual == message do throw <| IO.userError actual
  | .ok result => throw <| IO.userError s!"unexpected selection: {result.declarationStarts.toList}"

def selection : IO Unit := do
  selected { names? := some #["same", "«lemma.part»"] } #[61, 71]
  selected { names? := some #["A.same"], indices? := some #[-1, 0, -4] }
    #[11, 71]
  selected { indices? := some #[1, -2], theoremsOnly := false } #[31, 61]
  selected { names? := some #[], indices? := some #[] } #[]
  rejected { names? := some #["helper"] } "No declaration named 'helper' found"
  for i in [-5, 4] do
    rejected { indices? := some #[i] } s!"Index {i} out of range: the file has 4 selectable declarations"
  let ambiguous := resolveSelection { names? := some #["same"] }
    #[entry 1 11 `A.same, entry 4 41 `B.same]
  match ambiguous with
  | .error "Ambiguous name 'same': matches A.same, B.same" => pure ()
  | _ => throw <| IO.userError "an ambiguous suffix must identify both candidates"
  let sharedCommand := #[entry 1 11 `repeated, entry 4 41 `repeated, entry 4 51 `selected]
  let result ← IO.ofExcept (resolveSelection { indices? := some #[0, 2] } sharedCommand)
  unless result.includes sharedCommand[0]!.1 &&
      result.includes sharedCommand[2]!.1 &&
      !result.includes sharedCommand[1]!.1 do
    throw <| IO.userError "a shared command index or name widened the selection"
  let many := (Array.range 48).map fun i => entry 7 (3 * i + 1) (.num `Group i)
  let indices := (Array.range 24).map fun i => (46 - 2 * i : Nat)
  let result ← IO.ofExcept (resolveSelection { indices? := some (indices.map Int.ofNat) } many)
  unless (Array.range many.size).all (fun i => result.includes many[i]!.1 == (i % 2 == 0)) do
    throw <| IO.userError "a large, reverse-order selection included the wrong declarations"

  let instances := #[entry 1 11 `_instance_2_0 false, entry 4 41 `_instance_5_0 false,
    entry 5 53 `Other.instValue]
  let aliases := (({} : Std.HashMap Nat Name).insert 11 `instValue).insert 41 `Scoped.instValue
  let named : Selection := { names? := some #["instValue"], theoremsOnly := false }
  let exact ← IO.ofExcept (resolveSelection named instances aliases)
  unless exact.declarationStarts == #[11] do
    throw <| IO.userError "an exact generated name lost to a suffix match"
  let across ← IO.ofExcept (resolveSelection
    { named with names? := some #["_instance_2_0", "Scoped.instValue"], indices? := some #[-1] }
    instances aliases)
  unless across.declarationStarts == #[11, 41, 53] do
    throw <| IO.userError "reported names changed the source order for indices or displaced a position selector"
  match resolveSelection named instances (aliases.insert 11 `Root.instValue) with
  | .error "Ambiguous name 'instValue': matches Root.instValue, Scoped.instValue, Other.instValue" => pure ()
  | _ => throw <| IO.userError "ambiguous generated names must identify all matching declarations"

def indexedNameSelection : IO Unit := do
  let generated := Lean.addMacroScope `Fixture `Macro.«lemma.part» 42
  let numeric := Name.num `Numbers 1
  let decls := #[entry 2 21 `Source.«lemma.part», entry 3 31 `Numbers.«1», entry 4 41 numeric]
  let reported := ({} : Std.HashMap Nat Name).insert 21 generated
  let names := #[numeric.toString, "1", "«1»", generated.toString, "«lemma.part»"]
  let selected ← IO.ofExcept (resolveSelectionIndices { names? := some names } decls reported)
  unless selected == #[0, 0, 1, 2, 2] do
    throw <| IO.userError s!"quoted, numeric, or hygienic selectors picked the wrong declarations: {selected}"

  let collisions := decls.push (entry 2 21 `Other.«lemma.part»)
  let selection : Selection := { names? := some #["«lemma.part»"] }
  match resolveSelectionIndices selection collisions reported with
  | .error actual =>
    unless actual == s!"Ambiguous name '«lemma.part»': matches {generated}, {generated}" do
      throw <| IO.userError actual
  | .ok indices => throw <| IO.userError s!"declarations with a shared position were collapsed: {indices}"
  let deferred ← IO.ofExcept (resolveSelectionIndices
    { selection with names? := some #["missing", "«lemma.part»", "«1»"] } collisions reported
    (fun name => name == `missing || name == `«lemma.part»))
  unless deferred == #[1] do
    throw <| IO.userError s!"failed to defer missing and ambiguous names: {deferred}"

  let anonymousAlias := Lean.addMacroScope `Fixture .anonymous 42
  let anonymous ← IO.ofExcept (resolveSelectionIndices { names? := some #[""] } decls
    (reported.insert 21 anonymousAlias))
  unless anonymous == #[0] do
    throw <| IO.userError s!"failed to match a normalized anonymous name: {anonymous}"

def reportedInstanceSelection (base : BaseEnv) : IO Unit := do
  let header := "import Init\nclass Weight where\n  value : Nat\n"
  let leftBody := "instance : Weight := by\n  have spare : True := trivial\n  exact ⟨7⟩\n"
  let right := "namespace Right\n" ++ leftBody.replace "⟨7⟩" "⟨9⟩" ++ "end Right\n"
  let withLeft (body : String) := header ++ "namespace Left\n" ++ body ++ "end Left\n" ++ right
  let source := withLeft leftBody
  let original ← process base {} source
  let instances := (← collectDecls original).filter (·.syn.isAnonymousInstance)
  let #[left, rightDecl] := instances | throw <| IO.userError source
  let options := [("theorems_only", toJson false), ("names", toJson #[left.userName.toString])]
  let run (tool : Tool) (text : String) (opts : List (String × Json) := []) := do
    let args := Json.mkObj (("content", toJson text) :: options ++ opts)
    match ← (tool base args none).run with
    | .ok result => pure result
    | .error e => throw <| IO.userError e.toJson.compress
  let consumer := s!"example : Weight := {left.userName}\nexample : Weight := {rightDecl.userName}\n"
  for (tool, body, opts) in [
      (theorem2sorry, "instance : Weight := sorry\n", []),
      (have2sorry, leftBody.replace "True := trivial" "True := sorry", []),
      (simplifyTheorems, "instance : Weight := by\n  exact ⟨7⟩\n",
        [("simplifications", toJson #["remove_unused_haves"])])] do
    let result ← run tool source opts
    let actual ← IO.ofExcept (result.getObjValAs? String "content")
    let messages ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    unless actual == withLeft body && messages.errors.isEmpty && !(← process base {} (actual ++ consumer)).hasErrors do
      throw <| IO.userError s!"incorrect transform for the reported instance name: {result}"

  let broken := withLeft "instance : Weight := by sorry\n"
  let checked ← run check (broken ++ "theorem ignored : True := by exact Nat.zero\n")
  let failed ← IO.ofExcept (checked.getObjValAs? (Array String) "failed_declarations")
  unless (← IO.ofExcept (checked.getObjValAs? Bool "okay")) && failed == #[left.userName.toString] do
    throw <| IO.userError s!"check skipped the wrong declarations: {checked}"
  let repaired ← run repairProofs broken [("repairs", toJson #["apply_terminal_tactics"]),
    ("terminal_tactics", toJson #["exact ⟨7⟩"])]
  let content ← IO.ofExcept (repaired.getObjValAs? String "content")
  let witness := s!"example : @Weight.value {left.userName} = 7 ∧ @Weight.value {rightDecl.userName} = 9 := ⟨rfl, rfl⟩\n"
  unless (← IO.ofExcept (repaired.getObjValAs? Bool "okay")) && content.endsWith right &&
      !(← process base {} (content ++ witness)).hasErrors do
    throw <| IO.userError s!"repair changed the wrong instance: {repaired}"

  let short := left.userName.getString!
  let ambiguous := Json.mkObj [("content", toJson source), ("theorems_only", toJson false), ("names", toJson #[short])]
  let .error (.user error) ← (check base ambiguous none).run | throw <| IO.userError "an ambiguous name was accepted"
  unless error == s!"Ambiguous name '{short}': matches {left.userName}, {rightDecl.userName}" do
    throw <| IO.userError error
  let custom := "macro \"asOne\" first:command _second:command : command => pure first\n" ++
    "asOne #check Nat #check Int\n"
  for commands in ["", custom] do
    let collision := header ++ commands ++
      s!"namespace Other\ntheorem {short} : True := by exact Nat.zero\nend Other\n" ++ leftBody
    let exactName := Json.mkObj [("content", toJson collision), ("theorems_only", toJson false), ("names", toJson #[short])]
    let .ok exactResult ← (check base exactName none).run | throw <| IO.userError "exact instance name was rejected"
    let failed ← IO.ofExcept (exactResult.getObjValAs? (Array String) "failed_declarations")
    unless (← IO.ofExcept (exactResult.getObjValAs? Bool "okay")) && failed.isEmpty do
      throw <| IO.userError s!"an unselected suffix proof blocked the exact instance: {exactResult}"

end Tests
