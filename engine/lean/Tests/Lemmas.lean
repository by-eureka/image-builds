import EurekaEngine.Lemmas

open Lean Meta EurekaEngine

namespace Tests

def coreLemmaLifting (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let header := "import Init\nnamespace CoreProof\n"
  let suffix := "\nend CoreProof"
  for (tool, source, name, finished) in [
      (have2lemma, "theorem answer (n : Nat) : n = n := by\n  have h : n = n := rfl\n  exact h",
        `CoreProof.answer.h, true),
      (sorry2lemma, "theorem answer (n : Nat) : n = n ∧ True := by\n  constructor\n  · sorry\n  · trivial",
        `CoreProof.answer.sorried, false)] do
    let options := if finished then [("include_have_body", toJson true)] else []
    let args := Json.mkObj ([
      ("content", toJson (header ++ source ++ suffix)), ("reconstruct_callsite", toJson true)] ++ options)
    let .ok result ← (tool base args none).run | throw <| IO.userError "Core lemma lifting failed"
    let output ← IO.ofExcept (result.getObjValAs? String "content")
    let names ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
    let consumer := s!"\nexample (n : Nat) : n = n := {name} n"
    let p ← process base {} (output ++ consumer)
    unless names == #[name.toString] && !p.hasErrors do
      throw <| IO.userError s!"Core rejected the lifted declaration: {output}\n{(← p.leanMessages).errors}"
    let some proof := (p.state.env.find? `CoreProof.answer).bind constValue? | throw <| IO.userError output
    unless proof.getUsedConstants.contains name && !proof.hasSorry do
      throw <| IO.userError s!"the parent did not use the lifted declaration: {output}"
    let some lifted := (p.state.env.find? name).bind constValue? | throw <| IO.userError output
    unless lifted.hasSorry == !finished do
      throw <| IO.userError s!"the lifted declaration has the wrong proof status: {output}"

def generatedLemmaLifting (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let header := "import Init\nnamespace MacroLift\n" ++
    "macro \"claim \" name:ident arg:ident \" from \" proof:term : command =>\n" ++
    "  `(theorem $name ($arg : Nat) : $arg = $arg := $proof)\n"
  let sibling := "claim sibling n from (by rfl)\nend MacroLift\n"
  let run (tool : Tool) (source : String) (selection : List (String × Json)) := do
    let args := Json.mkObj ([("content", toJson source), ("reconstruct_callsite", toJson true),
      ("include_have_body", toJson true)] ++ selection)
    let .ok row ← (tool base args none).run | throw <| IO.userError s!"generated lifting failed: {source}"
    let names ← IO.ofExcept (row.getObjValAs? (Array String) "lemma_names")
    let output ← IO.ofExcept (row.getObjValAs? String "content")
    let messages ← IO.ofExcept (row.getObjValAs? Msgs "tool_messages")
    return (names, output, messages)
  for (tool, value, suffix) in [(have2lemma, "rfl", "localProof"), (sorry2lemma, "sorry", "sorried")] do
    let source := header ++ s!"claim chosen n from by\n  have localProof : n = n := {value}\n  exact localProof\n" ++ sibling
    for selection in [[], [("names", toJson #["MacroLift.chosen"])], [("indices", toJson #[(-2 : Int)])]] do
      let (names, output, messages) ← run tool source selection
      let name := s!"MacroLift.chosen.{suffix}"
      let complete := output.replace ":= sorry" ":= by rfl"
      let p ← process base {} (complete ++ s!"example (n : Nat) : n = n := {name} n\n")
      let some parent := (p.state.env.find? `MacroLift.chosen).bind constValue? | throw <| IO.userError output
      unless names == #[name] && output.startsWith header && output.endsWith sibling && messages.warnings.isEmpty &&
          !p.hasErrors && !parent.hasSorry && parent.getUsedConstants.contains name.toName do
        throw <| IO.userError s!"generated lifting did not preserve the invocation and its sibling: {output}"

    let shared := "import Init\nmacro \"both \" a:ident b:ident \" from \" p:term : command =>\n" ++
      "  `(section\n    theorem $a : True := $p\n    theorem $b : True := by exact $p\n  end)\n" ++
      s!"both first second from (by have localProof : True := {value.replace "rfl" "trivial"}; exact localProof)\n"
    let (names, output, messages) ← run tool shared [("names", toJson #["first"])]
    unless names.isEmpty && output == shared && messages.warnings.any (·.endsWith "shared by another declaration") do
      throw <| IO.userError s!"generated lifting altered a shared macro argument: {output}"

  let hygienic := "import Init\nmacro \"hidden_claim \" p:term : command =>\n" ++
    "  `(theorem hidden : True := $p)\n"
  let first := "hidden_claim (by have localProof : True := True.intro; exact localProof)\n"
  let second := "hidden_claim (by have localProof : True := trivial; exact localProof)\n"
  let hidden := "hidden._generated_1.localProof"
  let (names, output, messages) ← run have2lemma (hygienic ++ first ++ second)
    [("names", toJson #["hidden._generated_1"])]
  let p ← process base {} (output ++ s!"example : True := {hidden}\n")
  unless names == #[hidden] && output.startsWith (hygienic ++ first) && !p.hasErrors && messages.warnings.isEmpty do
    throw <| IO.userError s!"generated lifting did not retain the stable hygienic name: {output}"

  let synthetic := "import Init\nmacro \"fixed_claim \" n:ident : command =>\n" ++
    "  `(theorem $n : True := by\n    have localProof : True := sorry\n    exact localProof)\nfixed_claim chosen\n"
  for tool in [have2lemma, sorry2lemma] do
    let (names, output, _) ← run tool synthetic [("names", toJson #["chosen"])]
    unless names.isEmpty && output == synthetic do
      throw <| IO.userError s!"generated lifting moved proof syntax from the macro definition: {output}"

  let openGoal := header ++ "claim chosen n from (by skip)\n" ++ sibling
  let (names, output, _) ← run sorry2lemma openGoal [("indices", toJson #[(-2 : Int)])]
  let completed := output.replace "(by skip)" "(by rfl)" |>.replace ":= sorry" ":= by rfl"
  let p ← process base {} (completed ++ "example (n : Nat) : n = n := MacroLift.chosen.unsolved n\n")
  unless names == #["MacroLift.chosen.unsolved"] && output.endsWith ("claim chosen n from (by skip)\n" ++ sibling) && !p.hasErrors do
    throw <| IO.userError s!"generated lifting did not extract the written open goal: {output}"

  let changing := "import Init\nmacro \"changes \" n:ident \" from \" p:term : command => do\n" ++
    "  if p.raw.getKind == `Lean.Parser.Term.sorry then\n    `(theorem $n : True := $p)\n" ++
    "  else\n    `(theorem $n : True ∧ True := ⟨trivial, trivial⟩)\n"
  let ordinary := "theorem plain : True := by\n  have usual : True := sorry\n  exact usual\n"
  let source := changing ++ "changes chosen from sorry\n" ++ ordinary
  let (names, output, messages) ← run sorry2lemma source []
  unless names == #["plain.sorried"] && output.startsWith (changing ++ "changes chosen from sorry\n") &&
      messages.warnings.any (fun w => (w.splitOn "does not match expected signature").length == 2) do
    throw <| IO.userError s!"generated lifting changed the theorem's statement: {output}"

  let paired := "import Init\nmacro \"emitClaims \" first:ident second:ident \" from \" proof:term : command =>\n" ++
    "  `(section\n    theorem $first : True := True.intro\n    theorem $second : True := $proof\n  end)\n"
  let invocation := "emitClaims earlier later from (by\n  have linked : True := earlier\n  exact linked)\n"
  let independent := "theorem plain : True := by\n  have usual : True := True.intro\n  exact usual\n"
  let (names, output, messages) ← run have2lemma (paired ++ invocation ++ independent) []
  let replay ← process base {} (output ++ "\nexample : True := plain.usual\n")
  let some later := (replay.state.env.find? `later).bind constValue? | throw <| IO.userError output
  let some plain := (replay.state.env.find? `plain).bind constValue? | throw <| IO.userError output
  unless names == #["plain.usual"] && output.startsWith (paired ++ invocation) && !replay.hasErrors &&
      !later.hasSorry && later.getUsedConstants.contains `earlier && !plain.hasSorry &&
      plain.getUsedConstants.contains `plain.usual &&
      messages.warnings.any (·.endsWith "lifting introduced Lean errors") do
    throw <| IO.userError s!"a copied macro proof lost its dependency: {output}"

  let unrelated := "#check unknownName\n"
  let complete := paired ++ invocation.replace ":= earlier" ":= True.intro"
  let (names, output, messages) ← run have2lemma (complete ++ unrelated) []
  let replay ← process base {} output
  let errors := (← replay.leanMessages).errors
  unless names == #["later.linked"] && output.endsWith unrelated && errors.size == 1 &&
      errors.any (fun error => (error.splitOn "unknownName").length == 2) &&
      messages.warnings.isEmpty do
    throw <| IO.userError s!"an existing diagnostic blocked an independent macro proof lift: {output}"

def liftedImplicitArguments (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  for (binders, proof, arguments) in [
      ("{n : Nat}", "    let keep := n\n", "9"),
      ("⦃n : Nat⦄", "    let keep := n\n", "9"),
      ("{α : Type} [inh : Inhabited α]", "    let keep := @Inhabited.default α inh\n", "Nat inferInstance")] do
    let source := s!"import Init\ntheorem answer {binders} : ∀ k : Nat, k = k := by\n" ++
      "  have h : ∀ k : Nat, k = k := by\n" ++ proof ++ "    intro k\n    rfl\n  exact h\n"
    let args := Json.mkObj [("content", toJson source), ("include_have_body", toJson true),
      ("include_whole_context", toJson false), ("reconstruct_callsite", toJson true)]
    let .ok row ← (have2lemma base args none).run | throw <| IO.userError "could not lift the implicit proof"
    let output ← IO.ofExcept (row.getObjValAs? String "content")
    let p ← process base {} (output ++ s!"\nexample : 7 = 7 := @answer.h {arguments} 7\n")
    let some parent := (p.state.env.find? `answer).bind constValue? | throw <| IO.userError output
    unless !p.hasErrors && !parent.hasSorry && parent.getUsedConstants.contains `answer.h do
      throw <| IO.userError s!"the reconstructed call lost an implicit argument: {output}\n{(← p.leanMessages).errors}"

  let source := "import Init\ntheorem answer ⦃n : Nat⦄ : True := by sorry\n"
  let args := Json.mkObj [("content", toJson source), ("include_whole_context", toJson true),
    ("reconstruct_callsite", toJson true)]
  let .ok row ← (sorry2lemma base args none).run | throw <| IO.userError "could not lift the implicit hole"
  let output ← IO.ofExcept (row.getObjValAs? String "content")
  let p ← process base {} (output.replace ":= sorry" ":= True.intro")
  let some parent := (p.state.env.find? `answer).bind constValue? | throw <| IO.userError output
  unless !p.hasErrors && !parent.hasSorry && parent.getUsedConstants.contains `answer.sorried do
    throw <| IO.userError s!"the reconstructed hole lost its strict implicit argument: {output}\n{(← p.leanMessages).errors}"

def liftedSectionVariables (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let simple := "section\nvariable (n : Nat)\ninclude n\n"
  let localInclude := "section\nvariable («match» : Nat)\ninclude «match» in\n"
  let dependent := "section\nvariable (α : Type) (x : α)\ninclude x\n"
  let counter := "class Counter where\n  count : Nat\nsection\n"
  let redefined := counter ++ "local notation \"counter\" => Counter\nvariable [counter]\n" ++
    "local notation \"counter\" => Unit\n"
  let cases := [
    (simple, "n = n", "rfl", "4 = 4", "4", "4"),
    (localInclude, "«match» = «match»", "rfl", "4 = 4", "4", "4"),
    (dependent, "True", "trivial", "True", "", "Nat 4"),
    (counter ++ "variable [i : Counter]\n", "Counter.count = Counter.count", "rfl",
      "@Counter.count ⟨4⟩ = @Counter.count ⟨4⟩", "⟨4⟩", "⟨4⟩"),
    (counter ++ "variable [Counter]\n", "Counter.count = Counter.count", "rfl",
      "@Counter.count ⟨4⟩ = @Counter.count ⟨4⟩", "⟨4⟩", "⟨4⟩"),
    (redefined, "Counter.count = Counter.count", "rfl",
      "@Counter.count ⟨4⟩ = @Counter.count ⟨4⟩", "⟨4⟩", "⟨4⟩"),
    (redefined.replace "local notation \"counter\" => Unit" "local notation (priority := high) \"counter\" => Unit",
      "Counter.count = Counter.count", "rfl", "@Counter.count ⟨4⟩ = @Counter.count ⟨4⟩", "⟨4⟩", "⟨4⟩"),
    (counter ++ "variable [i : Counter] in\n", "Counter.count = Counter.count", "rfl",
      "@Counter.count ⟨4⟩ = @Counter.count ⟨4⟩", "⟨4⟩", "⟨4⟩")]
  for (scope, type, proof, consumerType, minimalArgs, wholeArgs) in cases do
    for (tool, suffix, body) in [(have2lemma, "h", proof), (sorry2lemma, "sorried", "sorry")] do
      for whole in [false, true] do
        let source := s!"import Init\n{scope}theorem answer : {type} := by\n  have h : {type} := {body}\n  exact h\nend\n"
        let args := Json.mkObj [("content", toJson source), ("include_have_body", toJson true),
          ("include_whole_context", toJson whole), ("reconstruct_callsite", toJson true),
          ("extract_errors", toJson false)]
        let .ok result ← (tool base args none).run | throw <| IO.userError "could not lift the section proof"
        let output ← IO.ofExcept (result.getObjValAs? String "content")
        let names ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
        let name := s!"answer.{suffix}"
        let fields := if whole then wholeArgs else minimalArgs
        let complete := output.replace ":= sorry" (":= " ++ proof)
        let p ← process base {} (complete ++ s!"\nexample : {consumerType} := @{name} {fields}\n")
        let some parent := (p.state.env.find? `answer).bind constValue? | throw <| IO.userError output
        unless !p.hasErrors && names == #[name] && !parent.hasSorry &&
            parent.getUsedConstants.contains name.toName do
          throw <| IO.userError s!"a section binder changed the lifted signature: {output}\n{(← p.leanMessages).errors}"

def quotedLiftedNames (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let keyword := "theorem «by» («match» : Nat) : «match» = «match» := by\n" ++
    "  have «let» : «match» = «match» := rfl\n  exact «let»\n"
  let hole := "namespace «where»\n" ++
    "theorem «by» («match» : Nat) : «match» = «match» ∧ True := ⟨sorry, trivial⟩\n" ++
    "end «where»\n"
  let notationDecl := "local notation \"widget\" => true\n" ++
    "local notation \"proof.h\" => false\n" ++
    "theorem proof («widget» : Nat) : «widget» = «widget» := by\n" ++
    "  have h : «widget» = «widget» := rfl\n  exact h\n"
  let universeDecl := "theorem proof.{«match»} : True := by\n  have h : True := by\n" ++
    "    let T := Type «match»\n    exact True.intro\n  exact h\n"
  let shadow := "theorem proof («match» : Nat) («match» : Bool) : «match» = «match» := by\n" ++
    "  have h : «match» = «match» := by\n" ++
    "    rename_i n\n    let keep := Nat.succ n\n    rfl\n  exact h\n"
  let fixtures : List (Tool × String × Name × Name × Bool) :=
    [(have2lemma, keyword, `«by», `«by».«let», true),
     (sorry2lemma, hole, `«where».«by», `«where».«by».sorried, false),
     (have2lemma, notationDecl, `proof, `proof.h, true),
     (have2lemma, universeDecl, `proof, `proof.h, true),
     (have2lemma, shadow, `proof, `proof.h, true)]
  for (tool, source, parentName, liftedName, includeBody) in fixtures do
    let args := Json.mkObj [("content", toJson ("import Init\n" ++ source)),
      ("reconstruct_callsite", toJson true), ("include_have_body", toJson includeBody),
      ("extract_errors", toJson false)]
    let .ok result ← (tool base args none).run | throw <| IO.userError "could not lift a quoted name"
    let output ← IO.ofExcept (result.getObjValAs? String "content")
    let names ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
    let checkSource := if includeBody then output else output.replace ":= sorry" ":= rfl"
    let p ← process base {} checkSource
    let some parent := (p.state.env.find? parentName).bind constValue?
      | throw <| IO.userError checkSource
    unless names == #[liftedName.toString] && !p.hasErrors && !parent.hasSorry &&
        parent.getUsedConstants.contains liftedName do
      throw <| IO.userError s!"invalid reconstructed name: {output}\n{(← p.leanMessages).errors}"

def liftedNamespaceReferences (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let copied := "theorem witness : True := trivial\nnamespace answer\ndef witness : Nat := 7\n" ++
    "end answer\ntheorem answer : True := by\n  have h : True := by exact witness\n  exact h\n"
  let hole := "def selected : Prop := True\nnamespace answer\ndef selected : Prop := False\n" ++
    "end answer\ntheorem answer : selected := by\n  exact (sorry : selected)\n"
  for (tool, source, suffix, type, includeBody) in [
      (have2lemma, copied, "h", "True", true), (sorry2lemma, hole, "sorried", "selected", false)] do
    for outer in ["", "Outer"] do
      let qualifier := if outer.isEmpty then "" else outer ++ "."
      let content := "import Init\n" ++
        (if outer.isEmpty then source else s!"namespace {outer}\n{source}end {outer}\n")
      let args := Json.mkObj [("content", toJson content), ("include_have_body", toJson includeBody),
        ("reconstruct_callsite", toJson true)]
      let .ok result ← (tool base args none).run | throw <| IO.userError "could not lift the proof"
      let output ← IO.ofExcept (result.getObjValAs? String "content")
      let names ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
      let lifted := s!"{qualifier}answer.{suffix}"
      let expectedType := if type == "selected" then qualifier ++ type else type
      let consumer := s!"\nexample : {expectedType} := {lifted}\n"
      let replay ← process base {} (output ++ consumer)
      let some parent := (replay.state.env.find? (qualifier ++ "answer").toName).bind constValue?
        | throw <| IO.userError output
      unless names == #[lifted] && !replay.hasErrors && !parent.hasSorry &&
          parent.getUsedConstants.contains lifted.toName do
        throw <| IO.userError s!"lifted code changed resolution: {output}\n{(← replay.leanMessages).errors}"
  let setup := "import Init\nclass Flavor where\n  score : Nat\n" ++
    "instance (priority := low) ambient : Flavor := ⟨0⟩\nnamespace answer\n" ++
    "scoped instance (priority := high) boosted : Flavor := ⟨1⟩\nend answer\n"
  for (tool, body, name) in [
      (have2lemma, "by rfl", "answer.h"), (sorry2lemma, "sorry", "answer.sorried")] do
    let content := setup ++ s!"theorem answer : Flavor.score = 0 := by\n" ++
      s!"  have h : Flavor.score = 0 := {body}\n  exact h\n"
    let args := Json.mkObj [("content", toJson content), ("include_have_body", toJson true),
      ("reconstruct_callsite", toJson true)]
    let .ok result ← (tool base args none).run | throw <| IO.userError "could not lift the instance goal"
    let output ← IO.ofExcept (result.getObjValAs? String "content")
    let names ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
    let replay ← process base {} (output ++ s!"\nexample : Flavor.score = 0 := {name}\n")
    unless names == #[name] && !replay.hasErrors do
      throw <| IO.userError s!"lifted signature changed its instance: {output}\n{(← replay.leanMessages).errors}"

def reconstructedLemmaCalls (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let hole := "sorry/- keep α -/"
  for (name, binders, goal, proof, solved, consumer) in [
      ("answer", "(n : Nat)", "n = n", s!"And.intro {hole} (Eq.refl n)", "rfl", "answer 7"),
      ("answer", "⦃n : Nat⦄", "True", s!"by\n  exact And.intro {hole} True.intro", "True.intro", "@answer 7"),
      ("sorryAnswer", "(n : Nat)", "n = n", s!"by {hole}", "And.intro rfl rfl", "sorryAnswer 7")] do
    let parentName := Name.mkSimple name
    let liftedName := parentName ++ `sorried
    let source := s!"import Init\ntheorem {name} {binders} : ({goal}) ∧ ({goal}) := {proof}\n"
    let args := Json.mkObj [("content", toJson source), ("reconstruct_callsite", toJson true),
      ("include_whole_context", toJson true), ("extract_errors", toJson false)]
    let .ok result ← (sorry2lemma base args none).run | throw <| IO.userError "could not lift a term argument"
    let output ← IO.ofExcept (result.getObjValAs? String "content")
    let names ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
    let messages ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    unless names == #[liftedName.toString] && messages.errors.isEmpty &&
        (output.splitOn "/- keep α -/").length == 2 do
      throw <| IO.userError s!"the lifted call changed the enclosing proof: {output}\n{messages.errors}"
    let complete := output.replace ":= sorry" s!":= {solved}"
    let p ← process base {} (complete ++ s!"\nexample := {consumer}\n")
    let some parent := (p.state.env.find? parentName).bind constValue? | throw <| IO.userError complete
    unless !p.hasErrors && !parent.hasSorry && parent.getUsedConstants.contains liftedName do
      throw <| IO.userError s!"the enclosing proof did not use the solved obligation: {complete}\n{(← p.leanMessages).errors}"

def mergedLemmaBinderStyles (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let header := "import Init\ntheorem answer : (∀ {a : Nat}, a = a) ∧ (∀ a : Nat, a = a) := by\n  constructor\n"
  let consumer := "\nexample : (7 : Nat) = 7 := @answer.sorried 7\nexample : (7 : Nat) = 7 := answer.2 7\n"
  for firstHole in ["  · intro x\n    sorry\n", "  · sorry\n"] do
    let source := header ++ firstHole ++ "  · intro x\n    sorry\n"
    let args := Json.mkObj [("content", toJson source), ("reconstruct_callsite", toJson true),
      ("merge_duplicates", toJson true), ("include_whole_context", toJson false), ("extract_errors", toJson false)]
    let .ok result ← (sorry2lemma base args none).run | throw <| IO.userError "could not merge the lifted goals"
    let output ← IO.ofExcept (result.getObjValAs? String "content")
    let names ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
    let complete := output.replace ":= sorry" ":= by\n  try intro\n  rfl"
    let p ← process base {} (complete ++ consumer)
    let some proof := (p.state.env.find? `answer).bind constValue? | throw <| IO.userError complete
    unless names == #["answer.sorried"] && !p.hasErrors && !proof.hasSorry &&
        proof.getUsedConstants.contains `answer.sorried do
      throw <| IO.userError s!"merging changed a lifted argument's binder style: {complete}\n{(← p.leanMessages).errors}"

def liftedNumeralTypes (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let definitions := "import Init\nstructure Decimal where\n  value : Nat\n" ++
    "instance : OfScientific Decimal where\n  ofScientific mantissa _ _ := ⟨mantissa⟩\n"
  let cases : List (Tool × String × Name × String × String) := [
    (have2lemma, "theorem answer : (-3 : Int) + 4 = 1 := by\n  have h : (-3 : Int) + 4 = 1 := by decide\n  exact h\n",
      `answer.h, "(-3 : Int) + 4 = 1", "by decide"),
    (sorry2lemma, "theorem answer : (1.5 : Decimal) = 1.5 := sorry\n",
      `answer.sorried, "(1.5 : Decimal) = 1.5", "rfl")]
  for (lift, source, name, statement, body) in cases do
    let args := Json.mkObj [("content", toJson (definitions ++ source)),
      ("include_have_body", toJson true), ("reconstruct_callsite", toJson true),
      ("include_whole_context", toJson false), ("extract_errors", toJson false),
      ("delab_options", Json.mkObj [("pp.numericTypes", toJson false)])]
    let .ok row ← (lift base args none).run | throw <| IO.userError "could not lift the numeral proof"
    let names ← IO.ofExcept (row.getObjValAs? (Array String) "lemma_names")
    let content ← IO.ofExcept (row.getObjValAs? String "content")
    let complete := content.replace ":= sorry" s!":= {body}"
    let p ← process base {} (complete ++ s!"\nexample : {statement} := {name}\n")
    let some proof := (p.state.env.find? `answer).bind constValue? | throw <| IO.userError complete
    unless names == #[name.toString] && !p.hasErrors && !proof.hasSorry && proof.getUsedConstants.contains name do
      throw <| IO.userError s!"the lifted statement lost a numeral type: {complete}\n{(← p.leanMessages).errors}"

def typedLocalDefinitions (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let sourceStart := "import Init\ntheorem answer (n : Nat) : (0 : Nat) = 0 := by\n" ++
    "  let e : Fin (n + 1) := ⟨0, Nat.zero_lt_succ _⟩\n  have h : e.val = 0 := "
  for (tool, body, name, hasHole) in
      [(have2lemma, "rfl", `answer.h, false), (sorry2lemma, "sorry", `answer.sorried, true)] do
    for whole in [false, true] do
      let source := sourceStart ++ body ++ "\n  exact h\n"
      let args := Json.mkObj [("content", toJson source), ("include_have_body", toJson true),
        ("include_whole_context", toJson whole), ("reconstruct_callsite", toJson true)]
      let result ← (tool base args none).run
      let .ok row := result | throw <| IO.userError "could not lift a goal using a typed local definition"
      let output ← IO.ofExcept (row.getObjValAs? String "content")
      let names ← IO.ofExcept (row.getObjValAs? (Array String) "lemma_names")
      let p ← process base {} (output ++ s!"\nexample (n : Nat) : (0 : Nat) = 0 := {name} n")
      unless !p.hasErrors && names == #[name.toString] do
        throw <| IO.userError s!"a typed local definition changed during lifting: {output}\n{(← p.leanMessages).errors}"
      let some parent := (p.state.env.find? `answer).bind constValue? | throw <| IO.userError output
      let some lifted := (p.state.env.find? name).bind constValue? | throw <| IO.userError output
      unless parent.getUsedConstants.contains name && !parent.hasSorry && lifted.hasSorry == hasHole do
        throw <| IO.userError s!"the original proof did not use the lifted lemma: {output}"

def copiedTacticLocals (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  for tactic in ["clear n", "guard_hyp n : Nat"] do
    let source := "import Init\ntheorem answer (n : Nat) (unused : Bool) : True := by\n" ++
      s!"  have h : True := by\n    {tactic}\n    exact True.intro\n  exact h\n"
    let args := Json.mkObj [("content", toJson source), ("include_have_body", toJson true),
      ("include_whole_context", toJson false), ("reconstruct_callsite", toJson true)]
    let .ok result ← (have2lemma base args none).run | throw <| IO.userError "could not lift the copied tactic"
    let output ← IO.ofExcept (result.getObjValAs? String "content")
    let names ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
    let p ← process base {} (output ++ "\nexample : Nat → True := @answer.h\n")
    let some proof := (p.state.env.find? `answer).bind constValue? | throw <| IO.userError output
    unless !p.hasErrors && names == #["answer.h"] && !proof.hasSorry &&
        proof.getUsedConstants.contains `answer.h do
      throw <| IO.userError s!"the copied tactic lost a local: {output}\n{(← p.leanMessages).errors}"

def inferredTacticLocals (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let definitions := "import Init\nstructure Flavor where score : Nat\n"
  let proof := "  have h : True := by\n    guard_expr (default : Flavor) = (default : Flavor)\n" ++
    "    exact True.intro\n  exact h\n"
  for (binders, setup, type) in [
      ("[Inhabited Flavor]", "", "Inhabited Flavor → True"),
      ("(n : Nat)", "  letI : Inhabited Flavor := ⟨⟨n⟩⟩\n", "Nat → True")] do
    let source := definitions ++ s!"theorem answer {binders} (unused : Bool) : True := by\n" ++ setup ++ proof
    let args := Json.mkObj [("content", toJson source), ("include_have_body", toJson true),
      ("include_whole_context", toJson false), ("reconstruct_callsite", toJson true)]
    let .ok lifted ← (have2lemma base args none).run | throw <| IO.userError "could not lift the copied tactic"
    let names ← IO.ofExcept (lifted.getObjValAs? (Array String) "lemma_names")
    let content ← IO.ofExcept (lifted.getObjValAs? String "content")
    let replay ← process base {} (content ++ s!"\nexample : {type} := @answer.h\n")
    let some parent := (replay.state.env.find? `answer).bind constValue? | throw <| IO.userError content
    let some moved := (replay.state.env.find? `answer.h).bind constValue? | throw <| IO.userError content
    unless names == #["answer.h"] && !replay.hasErrors && !parent.hasSorry && !moved.hasSorry &&
        parent.getUsedConstants.contains `answer.h do
      throw <| IO.userError s!"the copied tactic lost an inferred local: {content}\n{(← replay.leanMessages).errors}"

def proofOnlyUniverses (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let body := "  have h : True := by\n    let T := Type u\n    exact True.intro\n  exact h\n"
  let mixed := "universe u\ntheorem answer.{v} (α : Type u) (x : α) : x = x := by\n" ++
    "  have h : x = x := by\n    let T := Type v\n    rfl\n  exact h\n"
  let nested := "theorem answer.{u} : True := by\n  have h : True := by\n    let T := Type u\n" ++
    "    have inner : T = T := rfl\n    trivial\n  exact h\n"
  for (source, levels, names, consumer) in [
      ("theorem answer.{u} : True := by\n" ++ body, [`u], #["answer.h"], "example : True := answer.h.{1}"),
      ("universe u\ntheorem answer : True := by\n" ++ body, [`u], #["answer.h"], "example : True := answer.h.{1}"),
      (mixed, [`u, `v], #["answer.h"], "example : true = true := @answer.h.{0, 1} Bool true"),
      (nested, [`u], #["answer.h", "answer.inner"], "example : True := answer.h.{1}")] do
    for reconstruct in [false, true] do
      let args := Json.mkObj [("content", toJson ("import Init\n" ++ source)),
        ("include_have_body", toJson true), ("include_whole_context", toJson reconstruct),
        ("reconstruct_callsite", toJson reconstruct)]
      let .ok result ← (have2lemma base args none).run | throw <| IO.userError "universe lifting failed"
      let output ← IO.ofExcept (result.getObjValAs? String "content")
      let p ← process base {} (output ++ "\n" ++ consumer)
      let some ci := p.state.env.find? `answer | throw <| IO.userError output
      let some lifted := (p.state.env.find? `answer.h).bind constValue? | throw <| IO.userError output
      let extracted ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
      unless extracted == names && !p.hasErrors && ci.levelParams == levels && !lifted.hasSorry &&
          ((constValue? ci).any (·.getUsedConstants.contains `answer.h)) == reconstruct do
        throw <| IO.userError s!"universe context changed in a lifted proof: {output}\n{(← p.leanMessages).errors}"

def tacticOnlyUniverses (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let setup := "import Init\ntheorem answer.{u} : Nonempty (Type u) := by\n  let T := Type u\n"
  for (tactic, whole, keepsLet) in [
      ("guard_expr Type u = Type u", false, false), ("guard_expr Type u = Type u", true, true),
      ("clear T", false, true)] do
    let source := setup ++ s!"  have h : True := by\n    {tactic}\n    exact True.intro\n" ++
      "  cases h\n  exact ⟨PUnit.{u+1}⟩\n"
    let args := Json.mkObj [("content", toJson source), ("include_have_body", toJson true),
      ("include_whole_context", toJson whole), ("reconstruct_callsite", toJson true)]
    let .ok result ← (have2lemma base args none).run | throw <| IO.userError "tactic universe lifting failed"
    let content ← IO.ofExcept (result.getObjValAs? String "content")
    let names ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
    let call := if keepsLet then "answer.h.{1}" else "answer.h"
    let replay ← process base {} (content ++ s!"\nexample : True := {call}\n")
    let some parent := (replay.state.env.find? `answer).bind constValue? | throw <| IO.userError content
    let some lifted := replay.state.env.find? `answer.h | throw <| IO.userError content
    let expected := if keepsLet then [`u] else []
    unless names == #["answer.h"] && !replay.hasErrors && !parent.hasSorry &&
        parent.getUsedConstants.contains `answer.h && lifted.levelParams == expected do
      throw <| IO.userError s!"the copied tactic lost its universe: {content}\n{(← replay.leanMessages).errors}"

def liftedHoleUniverses (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let polymorphic := "    · let T := Type u\n      exact sorry\n"
  let monomorphic := "    · exact sorry\n"
  for declaration in ["theorem answer.{u}", "universe u\ntheorem answer"] do
    for firstPolymorphic in [true, false] do
      let holes := if firstPolymorphic then polymorphic ++ monomorphic else monomorphic ++ polymorphic
      let source := s!"import Init\n{declaration} : (True ∧ True) ∧ Nonempty (Type u) := by\n" ++
        "  constructor\n  · constructor\n" ++ holes ++ "  · exact ⟨PUnit.{u+1}⟩\n"
      for merge in [false, true] do
        let args := Json.mkObj [("content", toJson source), ("include_whole_context", toJson true),
          ("reconstruct_callsite", toJson true), ("merge_duplicates", toJson merge),
          ("extract_errors", toJson false)]
        let .ok result ← (sorry2lemma base args none).run | throw <| IO.userError "universe lifting failed"
        let names ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
        let content ← IO.ofExcept (result.getObjValAs? String "content")
        let complete := content.replace ":= sorry" ":= by exact True.intro"
        let first := if firstPolymorphic then "answer.sorried.{1}" else "answer.sorried"
        let reader := s!"\nexample : True := {first}\n" ++ "example : (True ∧ True) ∧ Nonempty Type := answer.{0}\n"
        let replay ← process base {} (complete ++ reader)
        let some parent := (replay.state.env.find? `answer).bind constValue? | throw <| IO.userError content
        let expected := if merge then #["answer.sorried"] else #["answer.sorried", "answer.sorried_1"]
        unless names == expected && !replay.hasErrors && !parent.hasSorry &&
            names.all (fun name => parent.getUsedConstants.contains name.toName) do
          throw <| IO.userError s!"rewriting a hole lost its universe: {content}\n{(← replay.leanMessages).errors}"

def repeatedTermHoles (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let options := [("reconstruct_callsite", toJson true), ("include_whole_context", toJson false),
    ("extract_errors", toJson false)]
  let source := "import Init\ntheorem answer : (∀ x : Nat, x = x) ∧ (∀ x : Bool, x = x) := by\n" ++
    "  constructor <;> intro x <;> exact (sorry)\n"
  let args := Json.mkObj (("content", toJson source) :: options)
  let .ok row ← (sorry2lemma base args none).run | throw <| IO.userError "could not lift the repeated term hole"
  let names ← IO.ofExcept (row.getObjValAs? (Array String) "lemma_names")
  let content ← IO.ofExcept (row.getObjValAs? String "content")
  let p ← process base {} (content.replace ":= sorry" ":= rfl")
  let some proof := (p.state.env.find? `answer).bind constValue? | throw <| IO.userError content
  unless names == #["answer.sorried", "answer.sorried_1"] && !p.hasErrors && !proof.hasSorry &&
      proof.getUsedConstants.contains `answer.sorried && proof.getUsedConstants.contains `answer.sorried_1 do
    throw <| IO.userError s!"the shared hole lost a goal or its context: {content}\n{(← p.leanMessages).errors}"

  let mixed := "import Init\nstructure Mixed where\n  proof : True\n  count : Nat\n" ++
    "def answer : Mixed := by\n  constructor <;> exact (sorry)\n"
  let args := Json.mkObj ([("content", toJson mixed), ("theorems_only", toJson false)] ++ options)
  let .ok row ← (sorry2lemma base args none).run | throw <| IO.userError "could not lift a mixed shared hole"
  let names ← IO.ofExcept (row.getObjValAs? (Array String) "lemma_names")
  let content ← IO.ofExcept (row.getObjValAs? String "content")
  let messages ← IO.ofExcept (row.getObjValAs? Msgs "tool_messages")
  unless names == #["answer.sorried"] && (trim content).endsWith "  constructor <;> exact (sorry)" &&
      messages.warnings.any (·.startsWith "kept a data-valued goal in place") do
    throw <| IO.userError s!"a partial lift replaced a shared term: {row}"

def recursiveLemmaBodies (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let body := "    have dependent : True := by\n      exact match n with\n" ++
    "        | 0 => trivial\n        | n + 1 => second n\n"
  let source := "import Init\nmutual\n  theorem first (n : Nat) : True ∧ True := by\n" ++
    "    have independent : True := trivial\n" ++ body ++ "    exact ⟨independent, dependent⟩\n" ++
    "  theorem second (n : Nat) : True := by\n    cases n with\n" ++
    "    | zero => trivial\n    | succ n => exact (first n).2\nend\n"
  for whole in [false, true] do
    let args := Json.mkObj [("content", toJson source), ("include_have_body", toJson true),
      ("include_whole_context", toJson whole), ("reconstruct_callsite", toJson true)]
    let .ok row ← (have2lemma base args none).run | throw <| IO.userError "could not lift the independent proof"
    let output ← IO.ofExcept (row.getObjValAs? String "content")
    let names ← IO.ofExcept (row.getObjValAs? (Array String) "lemma_names")
    let messages ← IO.ofExcept (row.getObjValAs? Msgs "tool_messages")
    let call := if whole then "first.independent 0" else "first.independent"
    let p ← process base {} (output ++ s!"\nexample : True := {call}")
    unless !p.hasErrors && names == #["first.independent"] && messages.errors.isEmpty &&
        messages.warnings == #["kept the proof for 'first.dependent' in place: it uses the recursive declaration 'second'"] &&
        (output.splitOn body).length == 2 do
      throw <| IO.userError s!"the recursive proof did not stay in scope: {output}\n{messages.warnings}\n{(← p.leanMessages).errors}"

def lemmaLifting (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let prelude := "import Init\nmacro \"lemma\" n:ident bs:bracketedBinder* \":\" t:term \":=\" v:term : command =>\n" ++
    "  `(theorem $n $bs* : $t := $v)\n"
  let run (tool : Tool) (src : String) (opts : List (String × Json) := []) := do
    let args := Json.mkObj (("content", toJson (prelude ++ src)) :: opts)
    let .ok r ← (tool base args none).run | throw <| IO.userError "lemma lifting failed"
    let names ← IO.ofExcept (r.getObjValAs? (Array String) "lemma_names")
    let content ← IO.ofExcept (r.getObjValAs? String "content")
    return (names, content)
  let hasDep (p : Processed) (parent required : Name) : Bool := Id.run do
    let some ci := p.state.env.find? parent | return false
    let some v := constValue? ci | return false
    return v.getUsedConstants.contains required
  let source := "namespace N\ntheorem task.h : ¬False := id\n" ++
    "theorem task (p : Prop) (hp : p) : p := by\n  have h : p := by exact hp\n  exact h\nend N"
  let (names, content) ← run have2lemma source [("include_have_body", toJson true), ("reconstruct_callsite", toJson true),
    ("include_whole_context", toJson false), ("names", toJson #["N.task"])]
  let compiled ← process base {} content
  unless names == #["N.task.h_1"] && hasDep compiled `N.task `N.task.h_1 && compiled.state.env.contains `N.task.h &&
      !(compiled.cmds.any fun c => c.messages.any (·.severity == .error)) do
    throw <| IO.userError s!"failed to reconstruct the selected proof: {content}"
  let localData := "theorem answer (n : Nat) : True := by\n  have k := n + 1\n" ++
    "  have h : (have P := True; P) := trivial\n  exact h"
  let (names, src) ← run have2lemma localData [("include_have_body", toJson true),
    ("include_whole_context", toJson false), ("reconstruct_callsite", toJson true)]
  let compiled ← process base {} (src ++ "\nexample : True := answer.h")
  unless names == #["answer.h"] && !compiled.hasErrors && hasDep compiled `answer `answer.h &&
      (src.splitOn "have k := n + 1").length == 2 && (src.splitOn "(have P := True; P)").length == 2 do
    throw <| IO.userError s!"data-valued bindings should remain local: {src}"
  let mixed := "theorem answer : ∃ _ : Nat, True := by\n  refine ⟨?_, ?_⟩ <;> sorry"
  let (names, src) ← run sorry2lemma mixed [("reconstruct_callsite", toJson true), ("include_whole_context", toJson false)]
  let compiled ← process base {} (src ++ "\nexample : True := answer.sorried")
  unless names == #["answer.sorried"] && !compiled.hasErrors && (src.splitOn mixed).length == 2 do
    throw <| IO.userError s!"a partially reconstructed tactic lost one of its goals: {src}"
  let nested := "theorem both : True := by\n  have outer : True := by\n    have inner : True := trivial\n" ++
    "    exact inner\n  exact outer"
  let (ns, nestedSource) ← run have2lemma nested [("include_have_body", toJson true), ("reconstruct_callsite", toJson true)]
  let p ← process base {} nestedSource
  unless ns == #["both.outer", "both.inner"] && hasDep p `both `both.outer && hasDep p `both.outer `both.inner do
    throw <| IO.userError s!"nested calls do not use the lifted proofs: {nestedSource}"
  -- All four arguments have the same type, so a successful compilation alone
  -- would also accept a call that silently used the newest x three times.
  let instances := "class Pick where\n  value : Nat\n" ++
    "theorem answer [Pick] [Pick] : Pick.value = Pick.value := by\n  have h : Pick.value = Pick.value := rfl\n  exact h"
  let (names, src) ← run have2lemma instances [("include_have_body", toJson true), ("reconstruct_callsite", toJson true)]
  let p ← process base {} (src ++ "\nexample (a b : Pick) : @Pick.value b = @Pick.value b := @answer.h a b")
  let some body := (p.state.env.find? `answer).bind constValue? | throw <| IO.userError src
  let call := body.find? fun e => e.isAppOfArity `answer.h 2
  unless names == #["answer.h"] && !p.hasErrors && !body.hasSorry &&
      (call.map Expr.getAppArgs) == some #[mkBVar 1, mkBVar 0] do
    throw <| IO.userError s!"the lifted proof changed the order of its anonymous instances: {src}"
  let repeated := "theorem repeated (x x_1 : Nat) : Nat → Nat → True := by\n  intro x x\n" ++
    "  have h : True := trivial\n  exact h"
  let (_, src) ← run have2lemma repeated [("include_have_body", toJson true), ("reconstruct_callsite", toJson true)]
  let p ← process base {} src
  let some value := (p.state.env.find? `repeated).bind constValue? | throw <| IO.userError src
  let call := value.find? fun e => e.isAppOfArity `repeated.h 4
  unless (call.map Expr.getAppArgs) == some #[mkBVar 3, mkBVar 2, mkBVar 1, mkBVar 0] &&
      !(p.cmds.any fun c => c.messages.any (·.severity == .error)) do
    throw <| IO.userError s!"reconstructed call changed the identity or order of an argument: {repr (call.map Expr.getAppArgs)}\n{src}"
  let withOpen := "namespace Values\ndef successor (n : Nat) := n + 1\nend Values\n" ++
    "set_option autoImplicit false in\nopen Values in\ntheorem task (n : Nat) : n + 2 = n + 2 := by\n" ++
    "  let k := successor n\n  let l := successor k\n  have h : l = successor k := Eq.refl l\n  exact h"
  for copy in [true, false] do
    let (names, src) ← run have2lemma withOpen [("include_have_body", toJson copy), ("reconstruct_callsite", toJson true)]
    let p ← process base {} (src ++ "\nexample (n : Nat) : n + 2 = n + 2 := @task.h n")
    let some proof := (p.state.env.find? `task.h).bind constValue? | throw <| IO.userError src
    unless names == #["task.h"] && hasDep p `task `task.h && proof.hasSorry == !copy &&
        !(p.cmds.any fun c => c.messages.any (·.severity == .error)) do
      throw <| IO.userError s!"the lifted lemma lost its local definitions or command scope: {src}"
  let two := "theorem pair (n : Nat) : n = n ∧ n = n := by\n  constructor\n  · sorry\n  · sorry"
  for (dedup, expected) in [(false, #["pair.sorried", "pair.sorried_1"]), (true, #["pair.sorried"])] do
    let (ns, src) ← run sorry2lemma two [("merge_duplicates", toJson dedup), ("reconstruct_callsite", toJson true)]
    let p ← process base {} src
    unless ns == expected && hasDep p `pair `pair.sorried && !(p.cmds.any fun c => c.messages.any (·.severity == .error)) do
      throw <| IO.userError s!"incorrect deduplication of the two holes: {src}"
  let term := "theorem unfinished (a : Nat) : ∀ b : Nat, a + b = a + b := sorry"
  let (ns, src) ← run sorry2lemma term [("reconstruct_callsite", toJson true)]
  let p ← process base {} src
  unless ns == #["unfinished.sorried"] && hasDep p `unfinished `unfinished.sorried &&
      !(p.cmds.any fun c => c.messages.any (·.severity == .error)) do
    throw <| IO.userError s!"a binder belonging to the goal leaked into the call: {src}"
  for opts in [[("merge_duplicates", toJson true)], [("extract_sorries", toJson false), ("extract_errors", toJson false)]] do
    let (ns, _) ← run sorry2lemma term opts
    unless ns.isEmpty do throw <| IO.userError s!"unexpected obligation {ns}"
  let branches := "theorem task : (True → True) ∧ (False → False) := by\n  constructor <;> (intro h; sorry)"
  let (ns, src) ← run sorry2lemma branches [("reconstruct_callsite", toJson true)]
  let p ← process base {} src
  unless ns == #["task.sorried", "task.sorried_1"] && hasDep p `task `task.sorried && hasDep p `task `task.sorried_1 do
    throw <| IO.userError s!"missing one branch's lifted proof: {src}"
  let unnamedProof := "theorem identityClaim (P : Prop) : P → P := by\n" ++
    "  intro\n  have h : P := by assumption\n  exact h"
  for whole in [false, true] do
    let (names, src) ← run have2lemma unnamedProof [("include_have_body", toJson true),
      ("include_whole_context", toJson whole), ("reconstruct_callsite", toJson true)]
    let p ← process base {} src
    unless names == #["identityClaim.h"] && !p.hasErrors && hasDep p `identityClaim `identityClaim.h do
      throw <| IO.userError s!"could not pass the unnamed hypothesis to the lifted proof: {src}"
    let renamedProof := "theorem firstHypothesis (P Q : Prop) : P → Q → P := by\n" ++
      "  intro\n  intro\n  have h : P := by\n    rename_i hp _\n    exact hp\n  exact h"
    let (names, src) ← run have2lemma renamedProof [("include_have_body", toJson true),
      ("include_whole_context", toJson whole), ("reconstruct_callsite", toJson true)]
    let p ← process base {} src
    unless names == #["firstHypothesis.h"] && !p.hasErrors && hasDep p `firstHypothesis `firstHypothesis.h do
      throw <| IO.userError s!"copied rename_i did not see both unnamed hypotheses: {src}"
  for reconstruct in [false, true] do
    let unnamed := prelude ++ "theorem p (a : Prop) : a → a := by\n  intro\n  sorry"
    let args := Json.mkObj [("content", toJson unnamed), ("reconstruct_callsite", toJson reconstruct)]
    let .ok r ← (sorry2lemma base args none).run | throw <| IO.userError "could not lift an unnamed hypothesis"
    let tool ← IO.ofExcept (r.getObjVal? "tool_messages")
    let errors ← IO.ofExcept (tool.getObjValAs? (Array String) "errors")
    let src ← IO.ofExcept (r.getObjValAs? String "content")
    let p ← process base {} (src.replace " := sorry" " := by assumption")
    unless errors.isEmpty && !p.hasErrors && hasDep p `p `p.sorried == reconstruct do
      throw <| IO.userError s!"wrong reconstruction for the unnamed binder: {src}\n{errors}"
  let bad := "theorem broken : True := doesNotExist"
  let (holes, _) ← run sorry2lemma bad [("extract_sorries", toJson false)]
  unless holes == #["broken.unsolved"] do throw <| IO.userError s!"missing synthetic error site: {holes}"

def liftingSiteCancellation (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let p ← process base {} "import Init\ntheorem answer : True ∧ True := by\n  constructor\n  · sorry\n  · skip\n"
  let some decl := (← collectElaboratedDecls p)[0]?
    | throw <| IO.userError "missing declaration for the lifting fixture"
  let some body := decl.syn.body?
    | throw <| IO.userError "missing proof for the lifting fixture"
  let token ← IO.CancelToken.new
  let sites ← collectSites decl.cmd body true true (some token)
  unless sites.map (·.kind) == #["sorried", "unsolved"] do
    throw <| IO.userError "site collection missed the written hole or the open goal"
  token.set
  let .error (.runtime "lean worker timeout after 0.125s" (some "LeanTimeout")) ←
    (tryLeanIO 0.125 (collectSites decl.cmd body true true (some token))).run
    | throw <| IO.userError "cancelled lifting sites did not report a timeout"
  let retry ← collectSites decl.cmd body true true
  unless retry.map (·.pos) == sites.map (·.pos) do
    throw <| IO.userError "cancellation changed the saved proof sites"

def mutualLemmaSnapshots (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let names := (List.range 96).toArray.map fun i => s!"claim{i}"
  for (tool, suffix, copied) in [(have2lemma, "lifted", true), (sorry2lemma, "sorried", false)] do
    let commands := names.zipIdx.toList.map fun (name, i) =>
      let type := if i % 2 == 0 then "Nat" else "Bool"
      let proof := if copied then "rfl" else if i % 2 == 0 then "by sorry" else "(sorry : x = x)"
      s!"  theorem {name} (x : {type}) : x = x := by\n" ++
        s!"    have lifted : x = x := {proof}\n    exact lifted\n"
    let source := "import Init\n-- πrefix\nmutual\n" ++ String.join commands ++ "end\n"
    let args := Json.mkObj [("content", toJson source), ("include_have_body", toJson copied),
      ("include_whole_context", toJson false), ("reconstruct_callsite", toJson true)]
    let .ok result ← (tool base args none).run | throw <| IO.userError "mutual lemma lifting failed"
    let emitted ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
    let output ← IO.ofExcept (result.getObjValAs? String "content")
    unless emitted == names.map (· ++ "." ++ suffix) do
      throw <| IO.userError s!"mutual lemma order or ownership changed: {emitted}"
    let replay ← process base {} (if copied then output else output.replace ":= sorry" ":= rfl")
    if replay.hasErrors then throw <| IO.userError s!"{(← replay.leanMessages).errors}"
    for (name, lemma) in names.zip emitted do
      let some proof := (replay.state.env.find? name.toName).bind constValue?
        | throw <| IO.userError s!"missing replayed theorem {name}"
      let axioms ← runMetaIn replay.state.env replay.opts (Lean.collectAxioms name.toName)
      unless proof.getUsedConstants.contains lemma.toName && !axioms.contains ``sorryAx do
        throw <| IO.userError s!"{name} did not use its complete lifted proof {lemma}"

def liftingCancellationDuringPrinting (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let base ← loadStrictHeaders base {} #["import Lean\n"]
  for (tool, body, options) in [
      (have2lemma, "True.intro", [("include_have_body", toJson true)]),
      (sorry2lemma, "sorry", [("extract_errors", toJson false)])] do
    IO.FS.withTempDir fun dir => do
      let source := "import Lean\nopen Lean PrettyPrinter.Delaborator\n" ++
        "def LiftTarget (_ : Nat) : Prop := True\n" ++
        "@[delab app.LiftTarget] def traceLift : Delab := do\n" ++
        "  let some n := ← Meta.getNatValue? (← SubExpr.getExpr).appArg! | failure\n" ++
        s!"  let dir : System.FilePath := {reprStr dir.toString}\n" ++
        "  IO.FS.writeFile (dir / toString n) \"started\"\n" ++
        "  for _ in [0:5000] do\n" ++
        "    if ← (dir / \"resume\").pathExists then break\n" ++
        "    IO.sleep 2\n" ++
        "  let name := mkIdent `LiftTarget\n" ++
        "  let literal := Syntax.mkNumLit (toString n)\n" ++
        "  `($name:ident $literal:num)\n" ++
        s!"theorem answer : True := by\n  have h : LiftTarget 0 := {body}\n  clear h\n" ++
        s!"  have h : LiftTarget 1 := {body}\n  exact h\n"
      let args := Json.mkObj (options ++ [
        ("content", toJson source), ("ignore_imports", toJson false), ("reparse", toJson false),
        ("timeout_seconds", toJson (0.125 : Float))])
      let token ← IO.CancelToken.new
      let watcher ← IO.asTask (prio := .dedicated) do
        for _ in [0:5000] do
          if ← (dir / "0").pathExists then
            token.set
            IO.FS.writeFile (dir / "resume") ""
            return true
          IO.sleep 2
        IO.FS.writeFile (dir / "resume") ""
        return false
      let result ← (tool base args (some token)).run.toBaseIO
      unless ← IO.ofExcept (← IO.wait watcher) do
        throw <| IO.userError "the lifting fixture never started printing a signature"
      let .error (.runtime "lean worker timeout after 0.125s" (some "LeanTimeout")) ← IO.ofExcept result
        | throw <| IO.userError "lifting did not return the deadline error once signature printing resumed"
      if ← (dir / "1").pathExists then
        throw <| IO.userError "lifting printed another signature after cancellation"

def focusedUnsolvedGoals (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let source := "import Init\ntheorem answer : True ∧ (0 : Nat) = 0 := by\n" ++
    "  constructor\n  · exact (sorry : True)\n  · skip\n"
  let cases := [
    (false, false, #[]), (true, false, #["answer.sorried"]),
    (false, true, #["answer.unsolved"]), (true, true, #["answer.sorried", "answer.unsolved"])]
  for (sorries, errors, expected) in cases do
    let args := Json.mkObj [("content", toJson source), ("extract_sorries", toJson sorries),
      ("extract_errors", toJson errors), ("reconstruct_callsite", toJson true)]
    let .ok result ← (sorry2lemma base args none).run | throw <| IO.userError "could not lift focused goals"
    let content ← IO.ofExcept (result.getObjValAs? String "content")
    let names ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
    unless names == expected do throw <| IO.userError s!"unexpected lifted goals: {content}"
    if errors then
      let filled := content.replace "  · skip" "  · exact answer.unsolved"
      let p ← process base {} (filled ++ "\nexample : (0 : Nat) = 0 := answer.unsolved\n")
      unless !p.hasErrors do throw <| IO.userError s!"lifted the wrong focused goal: {filled}"

  let source := "import Init\ntheorem branches : (∀ n : Nat, n = 0 → n = 0) ∧ " ++
    "(∀ b : Bool, b = true → b = true) := by\n" ++
    "  constructor\n  · intro n h\n    skip\n  · intro b h\n    skip\n"
  let args := Json.mkObj [("content", toJson source), ("include_whole_context", toJson true)]
  let .ok result ← (sorry2lemma base args none).run | throw <| IO.userError "could not lift both focused goals"
  let names ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
  let output ← IO.ofExcept (result.getObjValAs? String "content")
  unless names == #["branches.unsolved", "branches.unsolved_1"] do
    throw <| IO.userError s!"unexpected focused goals: {output}"
  let witnesses := "\nexample (n : Nat) (h : n = 0) : n = 0 := branches.unsolved n h\n" ++
    "example (b : Bool) (h : b = true) : b = true := branches.unsolved_1 b h\n"
  let liftedDeclarations := (output.splitOn "theorem branches :").head!
  let p ← process base {} (liftedDeclarations ++ witnesses)
  unless !p.hasErrors do
    throw <| IO.userError s!"a lifted goal lost its focused context: {(← p.leanMessages).errors}"

  let source := "import Init\ntheorem pair : True ∧ True := by\n  constructor\n"
  let .ok result ← (sorry2lemma base (Json.mkObj [("content", toJson source)]) none).run
    | throw <| IO.userError "could not lift unfinished goals"
  let names ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
  unless names == #["pair.unsolved", "pair.unsolved_1"] do
    throw <| IO.userError s!"expected one lemma per unfinished goal: {names}"

def repeatedHaveBodies (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let options := [("reconstruct_callsite", toJson true), ("include_whole_context", toJson false)]
  let run (source : String) (includeBody : Bool) := do
    let args := Json.mkObj ([("content", toJson source), ("include_have_body", toJson includeBody)] ++ options)
    let .ok row ← (have2lemma base args none).run | throw <| IO.userError "could not lift the repeated have"
    return row
  for body in ["rfl", "by rfl"] do
    let source := "import Init\ntheorem answer : (∀ x : Nat, x = x) ∧ (∀ x : Bool, x = x) := by\n" ++
      s!"  constructor <;> intro x\n  all_goals\n    have h : x = x := {body}\n    exact h\n"
    for includeBody in [false, true] do
      let row ← run source includeBody
      let names ← IO.ofExcept (row.getObjValAs? (Array String) "lemma_names")
      let content ← IO.ofExcept (row.getObjValAs? String "content")
      let complete := if includeBody then content else content.replace ":= sorry" ":= rfl"
      let readers := "\nexample (n : Nat) : n = n := answer.h n\n" ++
        "example (b : Bool) : b = b := answer.h_1 b\n"
      let p ← process base {} (complete ++ readers)
      let some proof := (p.state.env.find? `answer).bind constValue? | throw <| IO.userError complete
      unless names == #["answer.h", "answer.h_1"] && !p.hasErrors && !proof.hasSorry &&
          proof.getUsedConstants.contains `answer.h && proof.getUsedConstants.contains `answer.h_1 do
        throw <| IO.userError s!"the shared have lost a proof context: {complete}\n{(← p.leanMessages).errors}"

  let common := "import Init\ntheorem answer : True ∧ True := by\n" ++
    "  constructor <;> (have h : True := True.intro; exact h)\n"
  let row ← run common true
  let names ← IO.ofExcept (row.getObjValAs? (Array String) "lemma_names")
  let content ← IO.ofExcept (row.getObjValAs? String "content")
  unless names == #["answer.h"] && !(← process base {} content).hasErrors do
    throw <| IO.userError s!"equivalent executions duplicated the shared lemma: {row}"

  let mixed := "import Init\ntheorem answer : (True → True) ∧ (Nat → True) := by\n" ++
    "  constructor <;> intro x <;> (have h := x; trivial)\n"
  let row ← run mixed true
  let names ← IO.ofExcept (row.getObjValAs? (Array String) "lemma_names")
  let content ← IO.ofExcept (row.getObjValAs? String "content")
  let messages ← IO.ofExcept (row.getObjValAs? Msgs "tool_messages")
  unless names == #["answer.h"] && (trim content).endsWith "constructor <;> intro x <;> (have h := x; trivial)" &&
      messages.warnings.any (·.startsWith "kept a data-valued goal in place") do
    throw <| IO.userError s!"a partial lift replaced a shared have: {row}"

def closedLemmaStatements (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let withWhere := "set_option autoImplicit false\ndef answer : Nat := by\n" ++
    "  have safe : True := trivial\n  have linked : val = val := rfl\n  exact val\n" ++
    "where\n  val : Nat := 7\n"
  let throughLet := withWhere.replace "safe : True := trivial" "safe : True := sorry"
    |>.replace "  have linked : val = val := rfl"
      "  let localVal := val\n  have linked : localVal = localVal := sorry"
  let mutualDefs := "set_option autoImplicit false\nmutual\n  def answer : Nat := by\n" ++
    "    have linked : partner = partner := sorry\n    exact 7\n" ++
    "  def partner : Nat := 7\nend\n"
  for (tool, source, names, localName, kept) in [
      (have2lemma, withWhere, #["answer.safe"], "answer.val", "have linked : val = val := rfl"),
      (sorry2lemma, throughLet, #["answer.sorried"], "answer.val", "have linked : localVal = localVal := sorry"),
      (sorry2lemma, mutualDefs, #[], "partner", "have linked : partner = partner := sorry")] do
    let args := Json.mkObj [("content", toJson source), ("theorems_only", toJson false),
      ("reconstruct_callsite", toJson true), ("include_whole_context", toJson false)]
    let .ok result ← (tool base args none).run | throw <| IO.userError "lemma lifting failed"
    let actual ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
    let msgs ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
    let content ← IO.ofExcept (result.getObjValAs? String "content")
    let replay ← process base {} (content ++ "\nexample : answer = 7 := rfl\n")
    unless actual == names && msgs.errors.isEmpty && msgs.warnings.size == 1 &&
        (msgs.warnings[0]!.splitOn s!"local declaration '{localName}'").length == 2 &&
        (content.splitOn kept).length == 2 && !replay.hasErrors do
      throw <| IO.userError s!"a lifted statement escaped its scope: {result}"

def proofLocalScopes (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let termOpen := "import Init\nnamespace Source\nopaque quantity : Nat := 7\n" ++
    "theorem reflexive : quantity = quantity := rfl\nend Source\n" ++
    "namespace Other\ntheorem ready : True := trivial\nend Other\n" ++
    "theorem answer : True := open Source in\n  open Other in by\n" ++
    "    have linked : quantity = quantity := reflexive\n    have other : True := ready\n    exact other\n" ++
    "theorem outside : True := by\n  fail_if_success exact ready\n  trivial\n"
  let tacticOpen := "import Init\ninductive Light where\n  | on\n  | off\n" ++
    "namespace Settings\nscoped instance : Inhabited Light := ⟨.on⟩\nend Settings\n" ++
    "theorem answer : True := by\n  open scoped Settings in\n" ++
    "    have linked : (default : Light) = .on := sorry\n  trivial\n" ++
    "theorem outside : True := by\n" ++
    "  fail_if_success exact (by let _ := (default : Light); trivial)\n  trivial\n"
  let classicalProof := "import Init\ntheorem answer (p : Prop) : True := by\n  classical\n" ++
    "  have linked : decide p = decide p := rfl\n  trivial\n" ++
    "theorem outside (_p : Prop) : True := by\n" ++
    "  fail_if_success exact (by let _ := decide _p; trivial)\n  trivial\n"
  let termSorry := termOpen.replace ":= reflexive" ":= sorry" |>.replace ":= ready" ":= sorry"
  for (tool, source, names, consumer) in [
      (have2lemma, termOpen, #["answer.linked", "answer.other"],
        "example : Source.quantity = Source.quantity := answer.linked\nexample : True := answer.other\n"),
      (sorry2lemma, termSorry, #["answer.sorried", "answer.sorried_1"],
        "example : Source.quantity = Source.quantity := answer.sorried\nexample : True := answer.sorried_1\n"),
      (sorry2lemma, tacticOpen, #["answer.sorried"],
        "open scoped Settings in\nexample : (default : Light) = Light.on := answer.sorried\n"),
      (have2lemma, classicalProof, #["answer.linked"],
        "example (p : Prop) : @decide p (Classical.propDecidable p) =\n" ++
        "    @decide p (Classical.propDecidable p) := answer.linked p\n")] do
    let args := Json.mkObj [("content", toJson source), ("include_have_body", toJson true),
      ("include_whole_context", toJson false), ("extract_errors", toJson false),
      ("reconstruct_callsite", toJson true)]
    let .ok result ← (tool base args none).run | throw <| IO.userError "lemma lifting failed"
    let actual ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
    let content ← IO.ofExcept (result.getObjValAs? String "content")
    let replay ← process base {} (content ++ "\n" ++ consumer)
    unless actual == names && !replay.hasErrors do
      throw <| IO.userError s!"scoped lemmas did not replay: {result}\n{(← replay.leanMessages).errors}"

def proofLocalOptions : IO Unit := do
  let imports := #[{ module := `Lean }]
  unsafe Lean.enableInitializersExecution
  let env ← importModulesCompat imports {}
  let base : BaseEnv := { name := "core", headerText := "import Lean", imports, env }
  let source := "\n".intercalate [
    "import Lean",
    "open Lean Elab Tactic",
    "def requireUniverses (enabled : Bool) : TacticM Unit := do",
    "  unless (← getOptions).getBool `pp.universes false == enabled do",
    "    throwError \"incorrect proof-local option\"",
    "theorem answer : True := set_option pp.universes true in by",
    "  set_option pp.universes false in",
    "    have muted : True := by",
    "      run_tac requireUniverses false",
    "      trivial",
    "  have shown : True := by",
    "    run_tac requireUniverses true",
    "    trivial",
    "  exact shown",
    "theorem outside : True := by",
    "  run_tac requireUniverses false",
    "  trivial",
    ""]
  let original ← process base {} source
  if original.hasErrors then
    throw <| IO.userError s!"proof-local option fixture failed: {(← original.leanMessages).errors}"
  let args := Json.mkObj [("content", toJson source), ("include_have_body", toJson true),
    ("include_whole_context", toJson false), ("reconstruct_callsite", toJson true)]
  let .ok result ← (have2lemma base args none).run | throw <| IO.userError "lemma lifting failed"
  let names ← IO.ofExcept (result.getObjValAs? (Array String) "lemma_names")
  let output ← IO.ofExcept (result.getObjValAs? String "content")
  let replay ← process base {} (output ++ "\nexample : True ∧ True := ⟨answer.muted, answer.shown⟩\n")
  let some proof := (replay.state.env.find? `answer).bind constValue? | throw <| IO.userError output
  unless names == #["answer.muted", "answer.shown"] && !replay.hasErrors && !proof.hasSorry &&
      proof.getUsedConstants.contains `answer.shown do
    throw <| IO.userError s!"lifted proofs lost their local options: {output}\n{(← replay.leanMessages).errors}"

def liftTermSnapshots (env : Environment) : IO Unit :=
  runMetaIn env {} do
    let type ← mkFreshTypeMVar
    let value ← mkFreshExprMVar type
    withLocalDeclD `x type fun x =>
      withLetDecl `saved type value fun saved => do
        let goalType ← mkEq x saved
        let before ← getMCtx
        let noneResolved ← mkSiteGoal goalType [before]
        unless (← noneResolved.getType).hasMVar do
          throwError "a pending metavariable was replaced without an assignment"
        unless ← isDefEq type (mkConst ``Nat) do
          throwError "could not assign the type of the local declarations"
        value.mvarId!.assign (mkNatLit 7)
        let expected ← instantiateMVars goalType
        let after ← getMCtx
        setMCtx before
        let complete ← mkSiteGoal goalType [before, after]
        let declaration ← complete.getDecl
        let localX := declaration.lctx.get! x.fvarId!
        let localSaved := declaration.lctx.get! saved.fvarId!
        unless declaration.type == expected && localX.type == mkConst ``Nat &&
            localSaved.type == mkConst ``Nat && localSaved.value? == some (mkNatLit 7) do
          throwError "the tactic assignments did not resolve the goal and both local declarations"

end Tests
