import EurekaEngine.Extract
import EurekaEngine.Lemmas

open Lean EurekaEngine

namespace Tests

private def eqValue [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual == expected do
    throw <| IO.userError s!"{label}: expected {repr expected}, got {repr actual}"

private structure CollidingKey where
  id : Nat
deriving BEq, Repr

private instance : Hashable CollidingKey where
  hash _ := 0

private def expectAddedKeys [BEq α] [Hashable α] [Repr α] (label : String)
    (before after : PHashMap α Nat) : IO Unit := do
  let expected := (after.toArray.filter (!before.contains ·.1)).map Prod.fst
  eqValue label (addedMapKeys before after) expected

def addedPersistentMapKeys : IO Unit := do
  let names := (Array.range 64).map (Name.num `Fixture ·)
  let initial := names.foldl (fun (map : PHashMap Name Nat) name => map.insert name 1) {}
  let changed := (initial.insert names[15]! 2).insert `Fixture.added 3
  let separate : PHashMap Name Nat := ({} : PHashMap Name Nat).insert `Fixture.added 4
    |>.insert names[0]! 1 |>.insert `Fixture.unrelated 5
  expectAddedKeys "a shared map has no added keys" initial initial
  expectAddedKeys "only new keys from a changed branch" initial changed
  expectAddedKeys "keys across independent maps" changed separate
  expectAddedKeys "all keys from an empty baseline" {} initial
  expectAddedKeys "a removed branch adds no keys" initial {}

  let insert (map : PHashMap CollidingKey Nat) (i : Nat) := map.insert ⟨i⟩ i
  let singleton := insert {} 0
  let colliding := (Array.range 12).foldl insert singleton
  expectAddedKeys "an entry becomes a collision subtree" singleton colliding
  expectAddedKeys "new and replaced keys in a collision"
    colliding ((insert colliding 12).insert ⟨3⟩ 50)
  expectAddedKeys "collision traversal retains the new map's order" {} colliding

def sourceEdits : IO Unit := do
  let src := "αβ\n  x𝔸y\n"
  let pos := RawPos.ofIdx
  eqValue "byte slice" (sliceStr src (pos 2) (pos 4)) "β"
  eqValue "line after a multibyte prefix" (lineStartIdx src (pos 12)) 5
  eqValue "line indentation" (lineIndent src (pos 12)) 2
  eqValue "blank line at EOF" (lineIndent src (pos src.utf8ByteSize)) 0
  let fm := FileMap.ofString src
  let point := toPosition fm (pos 12)
  eqValue "Unicode position" (point.line, point.column) (2, 4)
  eqValue "replace one supplementary character" (splice src (pos 8) (pos 12) "∀") "αβ\n  x∀y\n"
  eqValue "empty edit list" (applyEdits src #[]) src
  eqValue "separate byte edits in reverse order" (applyEdits src #[⟨8, 12, "∀"⟩, ⟨0, 2, "a"⟩]) "aβ\n  x∀y\n"
  eqValue "insertion, deletion and append" (applyEdits src #[⟨14, 14, "end"⟩, ⟨5, 7, ""⟩, ⟨0, 0, "!"⟩])
    "!αβ\nx𝔸y\nend"
  eqValue "overlapping edit skipped, adjacent edit applied"
    (applyEdits "abcdef" #[⟨2, 5, "bad"⟩, ⟨0, 3, "A"⟩, ⟨3, 4, "B"⟩]) "ABef"
  let edits := orderedEdits #[⟨2, 5, "bad"⟩, ⟨4, 4, "𝔸"⟩, ⟨0, 3, "A"⟩, ⟨3, 4, "B"⟩]
  eqValue "position inside a replacement disappears" (editedPosition? edits 2) none
  eqValue "position at a multibyte insertion moves with its original text" (editedPosition? edits 4) (some 6)
  eqValue "surviving position after a skipped edit" (editedPosition? edits 5) (some 7)

  eqValue "line ends are byte offsets including the final empty line" (lineEnds src) #[4, 13, 14]
  eqValue "initial empty line and mixed line endings" (lineEnds "\nα\r\n\n") #[0, 3, 5, 6]
  eqValue "unterminated final line" (lineEnds "a\nβ") #[1, 4]
  eqValue "empty file" (lineEnds "") #[0]
  eqValue "preserve field after short identifier" (rewrittenIdent `item.proof `A.item `A.renamed) "renamed.proof"
  eqValue "rename across namespaces" (rewrittenIdent `item.proof `A.item `B.«item.with.dot») "B.«item.with.dot».proof"
  eqValue "fully qualified fallback" (rewrittenIdent `alias `A.item `B.renamed) "B.renamed"
  eqValue "expanding a short field access" (expandedIdent `item.proof `A.item) "A.item.proof"
  eqValue "unrelated identifier" (expandedIdent `alias `A.item) "alias"
  let renames := #[(`A, `B), (`A.item, `C.renamed)]
  for order in [renames, renames.reverse] do
    eqValue "most specific rename wins" (renamedConst order `A.item.proof) (some `C.renamed.proof)
    eqValue "outer rename still applies" (renamedConst order `A.other) (some `B.other)
    eqValue "unrelated declaration survives" (renamedConst order `D.item) none
  eqValue "short rename suffix" (renameSuffix `A.old `old `newName) (some `A.newName)
  eqValue "no partial suffix match" (renameSuffix `A.older `old `newName) none
  eqValue "generated lemma avoids existing names" (freshLemmaName #["h", "h_2", "h_1"] "h") "h_3"
  eqValue "free lemma name" (freshLemmaName #["h_1"] "h") "h"

def indexedSourceRanges : IO Unit := do
  let rows : Array (String × Option (RawPos × RawPos)) := #[
    ("outer", some (⟨4⟩, ⟨9⟩)), ("first", some (⟨6⟩, ⟨6⟩)),
    ("before", some (⟨2⟩, ⟨3⟩)), ("second", some (⟨4⟩, ⟨5⟩)),
    ("generated", none), ("third", some (⟨4⟩, ⟨5⟩)), ("after", some (⟨7⟩, ⟨8⟩))]
  let index := LocatedInfo.index rows Prod.snd
  let names (found : Array (LocatedInfo (String × Option (RawPos × RawPos)))) :=
    found.map (·.info.1)
  eqValue "contained ranges keep elaboration order and both boundaries"
    (names (LocatedInfo.within index 4 6)) #["first", "second", "third"]
  eqValue "a diagnostic may extend beyond the end of the body"
    (names (LocatedInfo.within index 4 6 (containEnd := false)))
    #["outer", "first", "second", "third"]
  eqValue "a range beyond the last source position is empty"
    (names (LocatedInfo.within index 10 14)) #[]

def coveredDiagnosticPositions : IO Unit := do
  let ranges : Array (RawPos × RawPos) := #[(⟨8⟩, ⟨12⟩), (⟨4⟩, ⟨9⟩), (⟨7⟩, ⟨7⟩),
    (⟨4⟩, ⟨6⟩), (⟨12⟩, ⟨14⟩), (⟨17⟩, ⟨17⟩), (⟨20⟩, ⟨19⟩)]
  let index := SourceRangeIndex.ofRanges ranges
  for i in [:22] do
    let point := RawPos.ofIdx i
    let expected := (4 ≤ i && i ≤ 14) || i == 17
    eqValue s!"overlapping, nested or disjoint diagnostic range at byte {i}" (index.contains point) expected
  eqValue "empty selection has no visible diagnostic positions" ((SourceRangeIndex.ofRanges #[]).contains 0) false

private def renameSource (base : BaseEnv) (body : String) (mapping : List (String × String)) :
    IO (String × Array String) := do
  let args := Json.mkObj [("content", "import Init\n" ++ body),
    ("declarations", Json.mkObj (mapping.map fun (a, b) => (a, toJson b)))]
  let .ok result ← (rename base args none).run | throw <| IO.userError "rename failed"
  let source ← IO.ofExcept (result.getObjValAs? String "content")
  let messages ← IO.ofExcept (result.getObjVal? "tool_messages")
  let errors ← IO.ofExcept (messages.getObjValAs? (Array String) "errors")
  return (source, errors)

def renameOpenSelectors (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let source := "namespace Outer.Values\ndef old := 7\ndef keep := 11\nend Outer.Values\n" ++
    "def read : Nat :=\n  open Outer Values in\n" ++
    "  open _root_.Outer.Values (old /- keep this -/ keep) in by exact old + keep\n" ++
    "def Outer.aliased : Nat := open Values renaming old -> chosen in by exact chosen\n"
  let consumer := "example : read = 18 := rfl\nexample : Outer.aliased = 7 := rfl\n"
  for dest in ["Outer.Values.fresh", "rootName"] do
    let (rewritten, errors) ← renameSource base source [("Outer.Values.old", dest)]
    eqValue "rename open selector diagnostics" errors #[]
    eqValue "open selector trivia" (rewritten.splitOn "/- keep this -/").length 2
    let checked ← process base {} (rewritten ++ consumer ++ s!"example : {dest} = 7 := rfl\n")
    if checked.hasErrors then
      throw <| IO.userError s!"renaming broke an open clause: {rewritten}\n{(← checked.leanMessages).errors}"

def generatedDeclarationRenames (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let invocation := r#"macro "emitClaim " claim:ident : command =>
  `(command| theorem $claim : True := trivial)
namespace Claims
emitClaim α
theorem dependent : True := α
end Claims
"#
  let (source, errors) ← renameSource base invocation [("Claims.α", "Claims.renamed")]
  eqValue "macro argument rename errors" errors #[]
  let expected := invocation.replace "emitClaim α" "emitClaim renamed"
    |>.replace "dependent : True := α" "dependent : True := renamed"
  eqValue "rename the macro argument and its use" source ("import Init\n" ++ expected)
  let checked ← process base {} (source ++ "\nexample : True := Claims.renamed\n")
  unless !checked.hasErrors && checked.state.env.contains `Claims.renamed &&
      !checked.state.env.contains `Claims.α do
    throw <| IO.userError s!"renamed generated declaration did not compile: {source}"
  let shared := r#"open Lean
macro "emitBoth " claim:ident : command => do
  let left := mkIdent `First
  let right := mkIdent `Second
  let a ← `(command| namespace $left)
  let b ← `(command| namespace $right)
  let d ← `(command| theorem $claim : True := trivial)
  let e₁ ← `(command| end $left)
  let e₂ ← `(command| end $right)
  return ⟨mkNullNode #[a, d, e₁, b, d, e₂]⟩
emitBoth original
theorem retrieveFirst : True := First.original
theorem retrieveSecond : True := Second.original
"#
  let (unchanged, errors) ← renameSource base shared [("First.original", "First.renamed")]
  eqValue "keep a shared macro argument for an individual rename" unchanged ("import Init\n" ++ shared)
  eqValue "shared argument diagnostic" errors #["Declaration 'First.original' shares its written macro argument"]
  let (source, errors) ← renameSource base shared [
    ("First.original", "First.renamed"), ("Second.original", "Second.renamed")]
  eqValue "compatible shared argument rename" errors #[]
  let checked ← process base {} source
  unless !checked.hasErrors && checked.state.env.contains `First.renamed &&
      checked.state.env.contains `Second.renamed && !checked.state.env.contains `First.original &&
      !checked.state.env.contains `Second.original do
    throw <| IO.userError s!"the shared macro argument did not rename both declarations: {source}"
  let fixed := r#"open Lean
macro "emitFixed" : command => do
  let name := mkIdent `fixedProof
  `(command| theorem $name : True := trivial)
emitFixed
theorem usesFixed : True := fixedProof
"#
  let (unchanged, errors) ← renameSource base fixed [("fixedProof", "renamed")]
  eqValue "keep a macro invocation with no written name" unchanged ("import Init\n" ++ fixed)
  eqValue "unwritten declaration diagnostic" errors #["Declaration 'fixedProof' has no written macro argument"]

def declarationRenames (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let run := renameSource base
  let original := "namespace P\ndef left := 7\ndef right := 3\n" ++
    "def read (right : Nat) := (left, right)\ndef pair := (left, right)\nend P"
  let (source, errors) ← run original [("P.left", "P.right"), ("P.right", "P.left")]
  eqValue "simultaneous rename errors" errors #[]
  let checked ← process base {} (source ++ "\nexample : P.pair = (7, 3) := rfl\nexample : P.read 1 = (7, 1) := rfl")
  let some v := (checked.state.env.find? `P.read).bind constValue? | throw <| IO.userError source
  unless !checked.hasErrors && v.getUsedConstants.contains `P.right && !v.getUsedConstants.contains `P.left do
    throw <| IO.userError s!"renamed proof depends on the wrong declaration: {source}"
  let (untouched, errors) ← run original [("P.left", "P.left")]
  eqValue "identity rename" untouched ("import Init\n" ++ original ++ "\n")
  eqValue "identity rename errors" errors #[]
  let imported := "def next := Nat.succ 2"
  let (untouched, errors) ← run imported [("Nat.succ", "other")]
  eqValue "import-only name does not rewrite references" untouched ("import Init\n" ++ imported ++ "\n")
  eqValue "missing declaration" errors #["Declaration 'Nat.succ' not found"]

  let renamedExports := "namespace Original\ndef old : Nat := 7\ndef stay : Nat := 8\n" ++
    "def oldRoot : Nat := 5\nend Original\nnamespace Publication\n" ++
    "export Original (old stay) -- keep this comment\nexport Original (oldRoot)\nend Publication\n" ++
    "namespace Forwarded\nexport Original (old oldRoot)\nend Forwarded\n"
  let readers := "example : Publication.renamed = 7 := rfl\n" ++
    "example : Publication.stay = 8 := rfl\nexample : Publication.rootName = 5 := rfl\n" ++
    "example : Forwarded.renamed = 7 := rfl\nexample : Forwarded.rootName = 5 := rfl\n"
  for ending in ["\n", "\r\n"] do
    let (renamed, messages) ← run (renamedExports.replace "\n" ending)
      [("Original.old", "Destination.renamed"), ("Original.oldRoot", "rootName")]
    eqValue "moved export diagnostics" messages #[]
    let compiled ← process base {} (renamed ++ readers)
    unless !compiled.hasErrors && (renamed.splitOn "-- keep this comment").length == 2 do
      throw <| IO.userError s!"moving a declaration broke its export: {renamed}\n{(← compiled.leanMessages).errors}"

  let declarations := "namespace Origin\ndef first : Nat := 7\ndef second : Nat := 8\nend Origin\n"
  for (exports, mapping, readers) in [
      ("export Origin (first second)",
        [("Origin.first", "One.renamed"), ("Origin.second", "Two.next")],
        "example : (renamed, next) = (7, 8) := rfl\n"),
      ("namespace Public\nexport Origin (first second)\nend Public\n",
        [("Origin.first", "Public.renamed")],
        "example : (Public.renamed, Public.second) = (7, 8) := rfl\n")] do
    let (renamed, messages) ← run (declarations ++ exports) mapping
    eqValue "moved export diagnostics" messages #[]
    let compiled ← process base {} (renamed ++ readers)
    if compiled.hasErrors then
      throw <| IO.userError s!"moving a declaration broke its export: {renamed}\n{(← compiled.leanMessages).errors}"

  let inRoot := "namespace RootTest\ndef old : Nat := 5\nend RootTest\n" ++
    "export RootTest (old /- retain inside -/) -- retain after\n"
  let (renamed, messages) ← run inRoot [("RootTest.old", "rootName")]
  eqValue "redundant export diagnostics" messages #[]
  let compiled ← process base {} (renamed ++ "example : rootName = 5 := rfl\n")
  unless !compiled.hasErrors && (renamed.splitOn "/- retain inside -/").length == 2 &&
      (renamed.splitOn "-- retain after").length == 2 do
    throw <| IO.userError s!"the redundant export survived or lost comments: {renamed}"

  let scopedSource := "namespace Fixture\nsection\nlocal notation \"widget\" => (42 : Nat)\n" ++
    "def old := 7\ndef read := old\nend\n" ++
    "section\nlocal notation \"_root_.Fixture.widget\" => (99 : Nat)\n" ++
    "def rooted := _root_.Fixture.old\nend\nend Fixture\n"
  let (renamed, errors) ← run scopedSource [("Fixture.old", "Fixture.widget")]
  eqValue "rename under local notation diagnostics" errors #[]
  let reader := "example : Fixture.read = 7 := rfl\nexample : Fixture.rooted = 7 := rfl\n"
  let compiled ← process base {} (renamed ++ reader)
  unless !compiled.hasErrors && compiled.state.env.contains `Fixture.widget do
    throw <| IO.userError s!"renaming under notation changed the proof: {renamed}\n{(← compiled.leanMessages).errors}"

  let exports := "namespace Values\ndef old : Nat × Nat := (7, 8)\nend Values\n" ++
    "namespace Public\nexport Values (old)\nend Public\n" ++
    "namespace old\nexport Public (old)\nend old\n" ++
    "def fromExport (Values : Nat) := Public.old.snd\n" ++
    "def fromForwarded := old.old.fst\n" ++
    "open Public renaming old -> chosen in\ndef fromLocal := chosen.fst\n"
  let consumer := "example : fromExport 0 = 8 := rfl\n" ++
    "example : fromForwarded = 7 := rfl\nexample : fromLocal = 7 := rfl\n" ++
    "example : Public.renamed = old.renamed := rfl\n"
  let original ← process base {} ("import Init\n" ++ exports ++ consumer.replace ".renamed" ".old")
  unless !original.hasErrors do
    throw <| IO.userError s!"the export fixture did not compile: {(← original.leanMessages).errors}"
  let (renamed, errors) ← run exports [("Values.old", "Values.renamed")]
  eqValue "exported rename diagnostics" errors #[]
  let checked ← process base {} (renamed ++ consumer)
  unless !checked.hasErrors && (renamed.splitOn "chosen.fst").length == 2 do
    throw <| IO.userError s!"renaming broke an exported reference: {renamed}\n{(← checked.leanMessages).errors}"

  let quoted := "namespace Values\ndef old : Nat := 5\nend Values\n" ++
    "structure Box where\n  old : Nat\nopen Values in\n" ++
    "macro \"openedFive\" : term => `(old)\n" ++
    "macro \"localValue\" : term => `(let Values : Box := ⟨9⟩; Values.old)\n"
  let (renamed, errors) ← run quoted [("Values.old", "Values.renamed")]
  eqValue "rename in a macro quotation" errors #[]
  let reader := "example : openedFive = 5 := rfl\nexample : localValue = 9 := rfl\n"
  let compiled ← process base {} (renamed ++ reader)
  unless !compiled.hasErrors && compiled.state.env.contains `Values.renamed do
    throw <| IO.userError s!"renaming changed macro bindings: {renamed}\n{(← compiled.leanMessages).errors}"

  let recursiveSrc := "def tally (count count_1 : Nat) : Nat → Nat\n" ++
    "  | 0 => count_1\n  | n + 1 => tally count (count_1 + count) n -- preserve this comment\n"
  let (renamed, messages) ← run recursiveSrc [("tally", "count")]
  eqValue "recursive rename diagnostics" messages #[]
  let consumers := "example : count (count := 2) (count_1 := 3) 4 = 11 := rfl\n" ++
    "example : count (count := 5) (count_1 := 7) 0 = 7 := rfl\n"
  let checked ← process base {} (renamed ++ consumers)
  let some value := (checked.state.env.find? `count).bind constValue? | throw <| IO.userError renamed
  unless !checked.hasErrors && !value.hasSorry && (renamed.splitOn "-- preserve this comment").length == 2 do
    throw <| IO.userError s!"renamed recursion changed its value or lost the original comment: {renamed}"

  let indexed := "structure Box {α : Type u} (v : α) where\n  item : α\n" ++
    "def original {α : Type u} {v : α} (pick recursiveCall : Box v) : Nat → Box v\n" ++
    "  | 0 => pick\n  | n+1 => @ /- self -/ original α v (@original α v pick recursiveCall n) recursiveCall n\n"
  let (renamed, messages) ← run indexed [("original", "pick"), ("Box", "Crate")]
  eqValue "indexed explicit recursive call" messages #[]
  let checked ← process base {} (renamed ++ "example : (pick (v := true) ⟨false⟩ ⟨true⟩ 3).item = false := rfl")
  unless !checked.hasErrors && (renamed.splitOn "/- self -/").length == 2 do
    throw <| IO.userError s!"indexed call or its source comment changed: {renamed}"

  let cases := [
    ("dependent projection",
      "def old (pick : Nat) : (n : Nat) → Fin (n + 1)\n  | 0 => 0\n  | n+1 => (old pick n).castSucc\n",
      "example : (pick 4 3).val = 0 := rfl"),
    ("section parameter shadowed by a local definition",
      "section\nvariable {α : Type u}\ndef old (pick : α) : Nat → α\n" ++
        "  | 0 => pick\n  | n+1 => let α := true; if α then old pick n else pick\nend\n",
      "example : pick 7 3 = 7 := rfl")]
  for (label, declaration, consumer) in cases do
    let (renamed, messages) ← run declaration [("old", "pick")]
    eqValue label messages #[]
    let compiled ← process base {} (renamed ++ consumer ++ "\n")
    unless !compiled.hasErrors && compiled.state.env.contains `pick do
      throw <| IO.userError s!"renaming lost the {label}: {renamed}\n{(← compiled.leanMessages).errors}"

end Tests
