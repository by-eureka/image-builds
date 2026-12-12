import EurekaEngine.Merge

open Lean EurekaEngine

namespace Tests

def mergeHeaders : IO Unit := do
  let check (documents : Array String) (text : String) (combinesImports : Bool) := do
    let .ok result ← (strictMergeHeader documents).run
      | throw <| IO.userError s!"could not combine headers: {documents}"
    unless result.text == text && result.combinesImports == combinesImports do
      throw <| IO.userError s!"unexpected combined header: {repr result.text}"
  check #["def a := 1", "def b := 2"] "" false
  check #["-- α\r\nimport   First -- keep\r\ndef a := 1", "import First\ndef b := 2"]
    "-- α\nimport   First -- keep" false
  check #["module\nprelude\nimport all First  -- keep all\ndef a := 1",
      "module\nprelude\nimport First\nimport Second\ndef b := 2"]
    "module\nprelude\nimport all First  -- keep all\nimport First\nimport Second" true
  check #["import First\nimport Second\ndef a := 1",
      "import Third\nimport First\nimport First\ndef b := 2"]
    "import Third\nimport First\nimport Second" true
  for (documents, diagnostic) in [
      (#["import First\nimport Second", "import Second\nimport First"], "conflicting import order"),
      (#["module\nimport First", "import First"], "module and prelude directives"),
      (#["prelude\nimport First", "import First"], "module and prelude directives"),
      (#["import First", "import"], "document 2")] do
    let .error error ← (strictMergeHeader documents).run
      | throw <| IO.userError s!"accepted incompatible headers: {documents}"
    unless (error.splitOn diagnostic).length > 1 do
      throw <| IO.userError s!"unexpected header error: {error}"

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

  let sortAt (name : Name) := Expr.sort (.param name)
  let poly := { entry with levelParams := [`u, `v], type := sortAt `v, value? := some (sortAt `u) }
  let renamed := { poly with levelParams := [`a, `b], type := sortAt `b, value? := some (sortAt `a) }
  let reordered := { poly with levelParams := [`v, `u] }
  let extra := { poly with levelParams := [`u, `v, `w] }
  for useDefEq in [false, true] do
    unless sameType useDefEq poly renamed && sameValue useDefEq poly renamed do
      throw <| IO.userError "the names of bound universes changed the comparison"
    for other in [reordered, extra] do
      if sameType useDefEq poly other || sameValue useDefEq poly other then
        throw <| IO.userError "the comparison ignored a change to the universe signature"
    if sameValue useDefEq { poly with value? := none } { extra with value? := none } then
      throw <| IO.userError "declarations without values have different universe counts"

def mergeChallengeSignatures (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let explicit := "def claim_merge_proof := 7\n" ++
    "theorem claim.{u} {α : Type u} (x : α) : x = x := sorry"
  let alternate := "theorem proved.{v} {α : Type v} (x : α) : x = x := by\n" ++
    "  let localType := ULift.{v} Unit\n  exact rfl"
  let challenge := "namespace Examples\nsection\nuniverse original companion\n" ++
    "variable {α : Type original} {β : Type companion} [Inhabited β]\n" ++
    "theorem claim (x : α) : (x, (default : β)) = (x, default) := sorry\nend\nend Examples"
  let scopedProof := "namespace Examples\nsection\nuniverse candidate companion original\n" ++
    "variable {γ : Type candidate} {δ : Type companion} [Inhabited δ]\n" ++
    "local notation \"pick\" => (default : δ)\n" ++
    "theorem proved (y : γ) : (y, pick) = (y, pick) := by\n" ++
    "  let localType := ULift.{candidate} Unit\n  exact rfl\n" ++
    "theorem later (y : γ) : (y, pick) = (y, pick) ∧ True := ⟨proved y, trivial⟩\n" ++
    "end\nend Examples"
  let grouped := "mutual\ntheorem claim.{v} {α : Type v} (x : α) : x = x := rfl\n" ++
    "theorem later.{v} {α : Type v} (x : α) : x = x ∧ True := ⟨claim x, trivial⟩\nend"
  let protectedDecl := "namespace Exported\n" ++
    "protected theorem claim.{u} {α : Type u} (x : α) : x = x := sorry\nend Exported"
  let exportedProof := "namespace Exported\n" ++ alternate ++ "\nend Exported"
  let folded := "theorem first : ¬False := sorry"
  let unfolded := "theorem alternate : False → False := id"
  let dependent := folded ++
    "\ntheorem claim.{u} {α : Type u} (x : α) : x = x ∧ ¬False := sorry"
  let dependentProof := unfolded ++ "\ntheorem proved.{v} {β : Type v} (y : β) : " ++
    "y = y ∧ (False → False) := ⟨rfl, alternate⟩"
  let attributed := "namespace Q\ntheorem a : ¬False := sorry\nattribute [simp] a\n" ++
    "theorem b : False → False := id\n#print a\nend Q"
  for (documents, target) in
      [(#[explicit, alternate], `claim), (#[explicit, grouped], `claim),
       (#[challenge, scopedProof], `Examples.claim), (#[protectedDecl, exportedProof], `Exported.claim),
       (#[folded, unfolded], `first), (#[dependent, dependentProof], `claim), (#[attributed], `Q.a)] do
    let initial ← process base {} documents[0]!
    let args := Json.mkObj [("documents", toJson documents)]
    let .ok result ← (merge base args none).run
      | throw <| IO.userError "could not merge the challenge and its alternate proof"
    let content ← IO.ofExcept (result.getObjValAs? String "content")
    let tool ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
    unless tool.errors.isEmpty && tool.warnings.isEmpty do
      throw <| IO.userError s!"unexpected merge diagnostics: {tool.errors ++ tool.warnings}"
    let merged ← process base {} content
    unless !initial.hasErrors && !merged.hasErrors do
      throw <| IO.userError s!"merged source did not elaborate: {(← merged.leanMessages).errors}\n{content}"
    let some (.thmInfo before) := initial.state.env.find? target
      | throw <| IO.userError s!"missing challenge theorem {target}"
    let some (.thmInfo after) := merged.state.env.find? target
      | throw <| IO.userError s!"missing merged theorem {target}"
    unless before.toConstantVal == after.toConstantVal && !after.value.hasSorry do
      throw <| IO.userError s!"merge changed the challenge signature or left it unfinished: {content}"
    unless isProtected initial.state.env target == isProtected merged.state.env target do
      throw <| IO.userError s!"merge changed the challenge visibility: {content}"

def mergeAlternateComments (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  for (delimiter, complete) in [("-/", true), ("/-", true), ("-/", false), ("/-", false)] do
    let proof := if complete then "trivial" else "exact sorry"
    let winner := if complete then "True.intro" else "sorry"
    let alternate := s!"theorem answer : True := by\n  let marker := \"{delimiter}\"\n\n  {proof}"
    let documents := #[s!"theorem answer : True := {winner}", alternate ++ "\ndef after := 7"]
    let args := Json.mkObj [("documents", toJson documents),
      ("include_alts_as_comments", toJson complete)]
    let .ok result ← (merge base args none).run
      | throw <| IO.userError "could not merge the alternate proof"
    let content ← IO.ofExcept (result.getObjValAs? String "content")
    let messages ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    let replay ← process base {} (content ++ "\nexample : True := answer\nexample : after = 7 := rfl")
    let label := if complete then "alternative" else "unsuccessful attempt"
    let expected := "-- " ++ label ++ "\n" ++ "\n".intercalate ((alternate.splitOn "\n").map ("-- " ++ ·))
    let some (.thmInfo answer) := replay.state.env.find? `answer
      | throw <| IO.userError "the merged proof disappeared"
    unless messages.errors.isEmpty && !replay.hasErrors && answer.value.hasSorry == !complete &&
        (content.splitOn expected).length == 2 do
      throw <| IO.userError s!"alternate is not safely commented: {content}\n{messages.errors}"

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
  let replacement := "private theorem first_merge_proof : False → False := id\n\n" ++
    "theorem first : Not False :=\n  @_root_.first_merge_proof"
  for (other, defEq, expected) in [
      ("theorem alternate : False → False := id", true, replacement),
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

  let left := "def seed : Nat := 5\nmacro \"firstSeed\" : term => `(seed)\n"
  let right := "def seed : Nat := 7\nmacro \"secondSeed\" : term => `(seed)\n"
  let args := Json.mkObj [("documents", toJson #[left, right])]
  let .ok result ← (merge base args none).run | throw <| IO.userError "could not merge macro captures"
  let source ← IO.ofExcept (result.getObjValAs? String "content")
  let reader := "\nexample : firstSeed = 5 := rfl\nexample : secondSeed = 7 := rfl\n"
  let checked ← process base {} (source ++ reader)
  unless !checked.hasErrors do
    throw <| IO.userError s!"merge changed a macro capture: {source}\n{(← checked.leanMessages).errors}"

def mergeGeneratedProofs (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let mergeSource (documents : Array String) (alternates := false) : IO String := do
    let args := Json.mkObj [("documents", toJson documents), ("include_alts_as_comments", toJson alternates)]
    let .ok result ← (merge base args none).run
      | throw <| IO.userError "could not merge generated proofs"
    let actual ← IO.ofExcept (result.getObjValAs? String "content")
    let messages ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    unless messages.errors.isEmpty do
      throw <| IO.userError s!"merged generated declarations did not compile: {result}"
    return actual

  let macroSource := "import Init\nmacro \"prove_for \" n:ident \" from \" p:term : command =>\n" ++
    "  `(theorem $n : True := $p)\n"
  let openProof := macroSource ++ "prove_for target from sorry\n"
  let complete := macroSource ++ "prove_for target from True.intro\n"
  for docs in #[#[openProof, complete], #[complete, openProof]] do
    let rendered ← mergeSource docs
    let replay ← process base {} (rendered ++ "example : True := target\n")
    let some answer := replay.state.env.find? `target | throw <| IO.userError "target was lost"
    unless !replay.hasErrors && !(constValue? answer).any Expr.hasSorry &&
        (rendered.splitOn "prove_for target").length == 2 do
      throw <| IO.userError s!"the completed invocation was not retained exactly once: {rendered}"
  let withAlternates ← mergeSource #[openProof, complete] true
  unless (withAlternates.splitOn "-- alternative\nprove_for target from sorry").length == 2 do
    throw <| IO.userError s!"the unused invocation was not saved as an alternate: {withAlternates}"

  let pair := "import Init\nmacro \"pair_for \" a:ident b:ident \" from \" p:term \" and \" q:term : command =>\n" ++
    "  `(section\n    theorem $a : True := $p\n    theorem $b : 0 = 0 := $q\n  end)\n"
  let first := pair ++ "pair_for left right from sorry and rfl\n"
  let second := pair ++ "pair_for left right from True.intro and rfl\n"
  for docs in #[#[first, second], #[second, first]] do
    let rendered ← mergeSource docs
    let checked ← process base {} (rendered ++ "example : True ∧ 0 = 0 := ⟨left, right⟩\n")
    let names := #[`left, `right]
    if checked.hasErrors || names.any (fun name =>
      ((checked.state.env.find? name).bind constValue?).all Expr.hasSorry) ||
      (rendered.splitOn "pair_for left right").length != 2 then
      throw <| IO.userError s!"a shared invocation was split or lost its proof: {rendered}"

  for sibling in ["right", "left.pending"] do
    let first := pair ++ s!"pair_for left {sibling} from sorry and rfl\n"
    let mixed := pair ++ s!"pair_for left {sibling} from True.intro and sorry\n"
    for documents in [#[first, mixed], #[mixed, first]] do
      let arguments := Json.mkObj [("documents", toJson documents)]
      let .error (.user reason) ← (merge base arguments none).run
        | throw <| IO.userError s!"merge lost a completed proof from the invocation for {sibling}"
      unless (reason.splitOn "Cannot merge part of the command macro invocation").length > 1 do
        throw <| IO.userError reason

  let definition := "import Init\nmacro \"value_for \" n:ident \" is \" v:term : command =>\n" ++
    "  `(def $n : Nat := $v)\n"
  let both ← mergeSource #[definition ++ "value_for val is 1\n",
    definition ++ "value_for val is 2\ndef reader := val\n"]
  let checked ← process base {} (both ++ "example : val = 1 ∧ reader = 2 := ⟨rfl, rfl⟩\n")
  unless !checked.hasErrors && (both.splitOn "value_for val_1 is 2").length == 2 do
    throw <| IO.userError s!"a conflicting generated name did not survive renaming: {both}"

  let auxiliary := r#"import Init
open Lean
macro "emitOwned" : command => do
  let complete := mkIdent `root
  let pending := mkIdent `root.pending
  let a ← `(command| theorem $complete : True := trivial)
  let b ← `(command| theorem $pending : True := witness where witness : True := sorry)
  return ⟨mkNullNode #[a, b]⟩
emitOwned
"#
  let p ← process base {} auxiliary
  if p.hasErrors then throw <| IO.userError s!"could not elaborate auxiliary fixture: {(← p.leanMessages).errors}"
  let rows ← mergeDecls 0 p
  unless rows.map (fun d => (d.name, d.clean)) == #[(`root, true), (`root.pending, false)] do
    throw <| IO.userError "merge attributed the pending theorem's helper to its completed sibling"
  let unindexed ← collectElaboratedDecls p
  let flags := unindexed.map fun d =>
    ({ d with commandAuxiliaries? := none } : Decl).directlyUsesSorry
  unless flags == #[false, true] do
    throw <| IO.userError "declarations without the index lost their auxiliary ownership"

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
  let keywordScopes ← mergeSource #[
    "namespace «if».Nested\ndef val : Nat := 1\nend «if».Nested",
    "namespace «if».Nested\ndef val : Nat := 2\ntheorem result : val = 2 := rfl\nend «if».Nested"]
  let reader := "\nexample : «if».Nested.val = 1 := rfl\nexample : «if».Nested.val_1 = 2 := «if».Nested.result\n"
  let checked ← process base {} (keywordScopes ++ reader)
  if checked.hasErrors then
    throw <| IO.userError s!"could not use the merged keyword namespace: {keywordScopes}\n{(← checked.leanMessages).errors}"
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

  let root := "def seed : Nat := 5\n"
  let opened := "namespace Extra\ndef seed : Nat := 7\nend Extra\n" ++
    "open Extra in\nmacro \"otherSeed\" : term => `(seed)\nopen Extra in\ndef readSeed : Nat := seed\n"
  let merged ← mergeSource #[root, opened]
  let reader := "\nexample : otherSeed = 7 := rfl\nexample : readSeed = 7 := rfl\n"
  let checked ← process base {} (merged ++ reader)
  unless !checked.hasErrors do
    throw <| IO.userError s!"another document changed how an open name resolves: {merged}\n{(← checked.leanMessages).errors}"

  let declared := "namespace Values.seed\ndef fst : Nat := 100\nend Values.seed\n"
  let projected := "namespace Values\ndef seed : Nat × Nat := (7, 8)\nend Values\n" ++
    "open Values in\ndef readField : Nat := seed.fst\n"
  let merged ← mergeSource #[declared, projected]
  let checked ← process base {} (merged ++ "\nexample : readField = 7 := rfl\n")
  unless !checked.hasErrors do
    throw <| IO.userError s!"a new declaration took precedence over a field projection: {merged}\n{(← checked.leanMessages).errors}"

def mergeSimpRegistrations (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let swap := "theorem swap_for_merge (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
  let internal := "theorem uses_simp (a b : Nat) : a + b = b + a ∧ True := by simp\n"
  let caller := "example (a b : Nat) : a + b = b + a ∧ True := by simp\n"
  let noLeak := "example (a b : Nat) : a + b = b + a := by\n" ++
    "  fail_if_success solve | simp\n  exact Nat.add_comm a b\n"
  let cases := [
    (swap, "@[simp] " ++ swap ++ internal, caller),
    (swap, "open Nat in\nset_option maxRecDepth 128 in\n@[simp] " ++ swap ++ internal, caller),
    ("private " ++ swap, "@[simp] private " ++ swap ++ internal, ""),
    (swap, "section\n@[local simp] " ++ swap ++ internal ++ "end\n", noLeak),
    (swap, "section\nlocal notation \"pick\" => Nat\n@[local simp] " ++ swap ++
      internal.replace ": Nat" ": pick" ++ "end\n", noLeak),
    (swap, "namespace Scope\n@[scoped simp] " ++ swap ++ "end Scope\n" ++
      "open scoped Scope in\n" ++ internal, noLeak ++ "open scoped Scope in\n" ++ caller),
    ("@[simp] " ++ swap.replace "Nat.add_comm a b" "sorry" ++ internal, swap, caller)]
  for (first, second, witness) in cases do
    let documents := #[first, second].map ("import Init\n" ++ ·)
    let args := Json.mkObj [("documents", toJson documents)]
    let result ← (merge base args none).run
    let .ok result := result | throw <| IO.userError "merge could not preserve the simp registration"
    let rendered ← IO.ofExcept (result.getObjValAs? String "content")
    let checked ← process base {} (rendered ++ witness)
    if checked.hasErrors then
      throw <| IO.userError s!"merge changed the simp scope: {rendered}\n{(← checked.leanMessages).errors}"
    unless (rendered.splitOn "theorem swap_for_merge").length == 2 do
      throw <| IO.userError s!"merge repeated the simp theorem: {rendered}"

def mergeSimpPatterns (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let defs := "def mergeNode (x : Nat) : Nat := x\ndef mergeLeft (x : Nat) : Nat := x\n" ++
    "def mergeRight (x : Nat) : Nat := x\n"
  let rule := "theorem merge_rule (x : Nat) : mergeNode x = mergeLeft x := rfl\n"
  let rightRule := rule.replace "mergeLeft" "mergeRight"
  let other := "@[simp 1100] theorem competitor (x : Nat) : mergeNode (x + 1) = mergeRight (x + 1) := rfl\n"
  let witness (rhs : String) := "example (x : Nat) : mergeNode (x + 1) = x + 1 := by\n" ++
    "  conv => lhs; simp\n" ++ s!"  guard_target =ₛ {rhs} (x + 1) = x + 1\n  rfl\n"
  let aliasWitness := (witness "mergeRight").replace "lhs; simp" "lhs; simp only [right_rule]"
  let cases := [
    (defs ++ "@[simp 1000] " ++ rule ++ other ++ witness "mergeRight",
      defs ++ "@[simp 1200] " ++ rule ++ other ++ witness "mergeLeft", witness "mergeLeft"),
    (defs ++ "@[simp 1200] " ++ rule.replace "rfl" "sorry" ++ other ++ witness "mergeLeft",
      defs ++ "@[simp 1000] " ++ rule, witness "mergeLeft"),
    (defs ++ rule, defs ++ "@[simp] " ++ rightRule ++ witness "mergeRight", witness "mergeRight"),
    (defs ++ rule, defs ++ rightRule.replace "merge_rule" "right_rule" ++ aliasWitness, ""),
    (defs ++ rule, defs ++ rightRule.replace "merge_rule" "right_rule" ++
      "attribute [local simp] right_rule\n" ++
      (witness "mergeNode").replace "lhs; simp" "lhs; simp [-right_rule]" ++
      witness "mergeRight", witness "mergeNode"),
    (defs ++ rule, defs ++ "namespace Rules\nlocal notation \"node\" => mergeNode\n" ++
      rightRule.replace "mergeNode" "node" ++ aliasWitness.replace "right_rule" "merge_rule" ++
      "end Rules\n", ""),
    (defs ++ rule, defs ++ "@[simp] " ++ rightRule ++
      (witness "mergeRight").replace "lhs; simp" "lhs; simp only [merge_rule]" ++
      "attribute [-simp] merge_rule\n" ++ witness "mergeNode", witness "mergeRight"),
    (defs ++ rule, defs ++ "namespace Rules\nlocal notation \"node\" => mergeNode\n" ++
      "@[local simp] " ++ rightRule.replace "mergeNode" "node" ++
      witness "mergeRight" ++ "end Rules\n", "")]
  for (first, second, downstream) in cases do
    let documents := #[first, second].map ("import Init\n" ++ ·)
    for source in documents do
      let original ← process base {} source
      if original.hasErrors then
        throw <| IO.userError s!"invalid simp fixture: {(← original.leanMessages).errors}"
    let args := Json.mkObj [("documents", toJson documents)]
    let .ok result ← (merge base args none).run
      | throw <| IO.userError "could not merge the simp patterns"
    let rendered ← IO.ofExcept (result.getObjValAs? String "content")
    let checked ← process base {} (rendered ++ downstream)
    if checked.hasErrors || (rendered.splitOn "sorry").length > 1 then
      throw <| IO.userError s!"merge changed the simp pattern: {rendered}\n{(← checked.leanMessages).errors}"

end Tests
