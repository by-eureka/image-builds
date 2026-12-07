import EurekaEngine.Extract
import EurekaEngine.Lemmas

open Lean EurekaEngine

namespace Tests

private def eqValue [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual == expected do
    throw <| IO.userError s!"{label}: expected {repr expected}, got {repr actual}"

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

  eqValue "line ends are byte offsets" (lineEnds src) #[4, 13]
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

def declarationRenames (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let run (body : String) (mapping : List (String × String)) := do
    let args := Json.mkObj [("content", "import Init\n" ++ body),
      ("declarations", Json.mkObj (mapping.map fun (a, b) => (a, toJson b)))]
    let .ok r ← (rename base args none).run | throw <| IO.userError "rename failed"
    let source ← IO.ofExcept (r.getObjValAs? String "content")
    let messages ← IO.ofExcept (r.getObjVal? "tool_messages")
    let errors ← IO.ofExcept (messages.getObjValAs? (Array String) "errors")
    return (source, errors)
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

end Tests
