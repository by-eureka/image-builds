import EurekaEngine.Check

open Lean EurekaEngine

namespace Tests

private def entry (index : Nat) (name : Name) (theoremKind : Bool := true) : SynDecl × Name :=
  ({ (default : SynDecl) with cmdIndex := index, isTheorem := theoremKind }, name)

private def choices := #[entry 1 `A.same, entry 3 `A.helper false, entry 4 `B.same,
  entry 6 `same, entry 7 `A.«lemma.part»]

private def selected (sel : Selection) (expected : Array Name) (commands : List Nat) : IO Unit := do
  let (indices, names) ← IO.ofExcept (resolveSelection sel choices)
  unless names == expected && indices.toList.mergeSort == commands do
    throw <| IO.userError s!"selection returned {names} at {indices.toList}"

private def rejected (sel : Selection) (message : String) : IO Unit := do
  match resolveSelection sel choices with
  | .error actual => unless actual == message do throw <| IO.userError actual
  | .ok (_, names) => throw <| IO.userError s!"unexpected selection: {names}"

def selection : IO Unit := do
  selected { names? := some #["same", "«lemma.part»"] } #[`same, `A.«lemma.part»] [6, 7]
  selected { names? := some #["A.same"], indices? := some #[-1, 0, -4] }
    #[`A.same, `A.«lemma.part», `A.same, `A.same] [1, 7]
  selected { indices? := some #[1, -2], theoremsOnly := false } #[`A.helper, `same] [3, 6]
  selected { names? := some #[], indices? := some #[] } #[] []
  rejected { names? := some #["helper"] } "No declaration named 'helper' found"
  for i in [-5, 4] do
    rejected { indices? := some #[i] } s!"Index {i} out of range: the file has 4 selectable declarations"
  let ambiguous := resolveSelection { names? := some #["same"] } #[entry 1 `A.same, entry 4 `B.same]
  match ambiguous with
  | .error "Ambiguous name 'same': matches A.same, B.same" => pure ()
  | _ => throw <| IO.userError "an ambiguous suffix must identify both candidates"
end Tests
