import EurekaEngine.Repair

open Lean EurekaEngine

namespace Tests

private def repaired (label source expected : String) (edit? : Option Edit) : IO Unit := do
  let some edit := edit? | throw <| IO.userError s!"{label}: missing edit"
  let actual := applyEdits source #[edit]
  unless actual == expected do throw <| IO.userError s!"{label}: got {repr actual}, expected {repr expected}"

def repairEdits (env : Environment) : IO Unit := do
  for (label, source, appended, truncated, onlySkip) in [
      ("inline", "by trace_state; trivial", "by trace_state; trivial; done", "by trace_state", "by skip"),
      ("multiline", "by\n  trace_state\n  trivial", "by\n  trace_state\n  trivial\n  done", "by\n  trace_state", "by\n  skip"),
      ("braces", "by { trace_state; trivial }", "by { trace_state; trivial; done }", "by { trace_state }", "by { skip }")] do
    let proof ← IO.ofExcept (Parser.runParserCategory env `term source)
    let some seq := proof.getArgs.find? isTacticSeq | throw <| IO.userError "missing tactic sequence"
    let #[first, last] := seqTactics seq | throw <| IO.userError "expected two tactics"
    repaired label source appended (appendTacticEdit source proof "done")
    repaired label source truncated (truncateSeqEdit source seq last)
    repaired label source onlySkip (truncateSeqEdit source seq first)
  let source := "by\n  skip\n  trivial"
  let proof ← IO.ofExcept (Parser.runParserCategory env `term source)
  let some seq := proof.getArgs.find? isTacticSeq | throw <| IO.userError "missing multiline sequence"
  let #[first, _] := seqTactics seq | throw <| IO.userError "expected two lines"
  repaired "delete whole tactic line" source "by\n  trivial" (deleteTacticEdit source first)

def returnedLineEndings : IO Unit := do
  for (original, output, expected) in [
      ("a\nb", "a\nc\n", "a\nc\n"), ("a\rb", "a\rb\n", "a\rb\n"),
      ("α\r\nβ", "α\nβ", "α\r\nβ"), ("a\r\nb", "a\nb\n", "a\r\nb\r\n"),
      ("a\r\nb\r\n", "new header\nb\n", "new header\r\nb\r\n"),
      ("a\r\nb\nc", "a\nb\nc\n", "a\r\nb\nc\n"),
      ("a\nb\r\nc", "a\nb\nc\n", "a\nb\r\nc\r\n"),
      ("a\r\nb\nc", "a\nb\nc", "a\r\nb\nc"),
      ("a\r\nb\nc", "a\nx\nc\n", "a\r\nx\nc\n"),
      ("a\r\nb\nc\r\nd\n", "a\nx\nb\nd\n", "a\r\nx\r\nb\nd\n"),
      ("a\r\nb\nc", "a", "a")] do
    let actual := sourceLineEndings original output
    unless actual == expected do throw <| IO.userError s!"line endings: {repr actual} != {repr expected}"

private def repairBase (env : Environment) : BaseEnv :=
  { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }

private def runProofTool (tool : Tool) (base : BaseEnv) (source : String)
    (options : List (String × Json)) : IO Json := do
  match ← (tool base (Json.mkObj (("content", toJson source) :: options)) none).run with
  | .ok r => return r
  | .error e => throw <| IO.userError s!"proof tool failed: {e.toJson}"

private def passCount (result : Json) (stats pass : String) : IO Nat := do
  let counts ← IO.ofExcept (result.getObjVal? stats)
  IO.ofExcept (counts.getObjValAs? Nat pass)

private def hasText (source fragment : String) : Bool := (source.splitOn fragment).length > 1

def proofHoles (env : Environment) : IO Unit := do
  let src := "import Init\ntheorem firstHole : True := sorry\ntheorem secondHole : True := sorry\ndef functionHole : True → True := sorry"
  let p ← process (repairBase env) {} src
  let value (name : Name) : IO Expr := do
    let some e := (p.state.env.find? name).bind constValue? | throw <| IO.userError s!"missing hole fixture {name}"
    return e
  let a ← value `firstHole
  let b ← value `secondHole
  let f ← value `functionHole
  let (synthetic, plain) ← runMetaIn env {} do
    return (← Meta.mkSorry (mkConst ``True) true, ← Meta.mkSorry (mkConst ``True) false)
  let x := mkConst ``True.intro
  for (label, exprs, expected) in [
      ("complete", #[x], 0), ("compiler recovery", #[synthetic], 0),
      ("unlabeled", #[plain, plain], 1), ("two same-typed goals", #[a, b], 2),
      ("shared and applied holes", #[f, mkApp f x, a, a], 2),
      ("a hole applied to another hole", #[mkApp f a], 2)] do
    let actual := countProofHoles exprs
    unless actual == expected do throw <| IO.userError s!"{label}: expected {expected} holes, got {actual}"

def repairDecisions (env : Environment) : IO Unit := do
  let base := repairBase env
  let header := "import Init\nnamespace Ω\ntheorem pair : True ∧ True := "
  let tailText := "\nend Ω\n"
  let source := header ++ "⟨sorry, sorry⟩" ++ tailText
  let (p, decls, status) ← measure base {} source `Ω.pair
  let some health := status | throw <| IO.userError "pair missing"
  unless health.sorries == 2 && health.errors == 0 && !health.clean do
    throw <| IO.userError s!"two holes: {repr health}"
  let some d := findDecl decls `Ω.pair | throw <| IO.userError "pair disappeared"
  let state : RepairState := { content := p.content, p, decls }
  let start := (header ++ "⟨").utf8ByteSize
  let replaceFirst (text : String) : Edit := ⟨start, start + "sorry".utf8ByteSize, text⟩
  let better (a b : DeclHealth) := b.errors ≤ a.errors && b.sorries < a.sorries
  let some accepted ← tryEdit state base {} d (replaceFirst "True.intro") better
    | throw <| IO.userError "repair of the first independent hole was discarded"
  unless accepted.content == header ++ "⟨True.intro, sorry⟩" ++ tailText do throw <| IO.userError "wrong edited source"
  let some changed := findDecl accepted.decls `Ω.pair | throw <| IO.userError "edited declaration missing"
  unless (declHealth accepted.p changed).sorries == 1 do throw <| IO.userError "expected one remaining hole"
  for edit in [replaceFirst "sorry", replaceFirst "false", ⟨0, source.utf8ByteSize, "import Init\n"⟩] do
    if (← tryEdit state base {} d edit better).isSome then throw <| IO.userError s!"accepted edit: {repr edit}"

  let (pending, ds, _) ← measure base {} (header ++ "by constructor" ++ tailText) `Ω.pair
  let some openDecl := findDecl ds `Ω.pair | throw <| IO.userError "missing unfinished declaration"
  let blocks ← openGoalBlocks pending openDecl
  unless blocks.size == 1 && blocks[0]!.2 == 2 do throw <| IO.userError "expected a block with two open goals"
  unless (← openGoalBlocks p d).isEmpty do throw <| IO.userError "explicit holes were counted as open blocks"

def repairPasses (env : Environment) : IO Unit := do
  let base := repairBase env
  let src := "import Init\nset_option fakeDemo true\nset_option bogusDemo true in\n" ++
    "theorem extra : True := by\n  trivial\n  rfl\ntheorem openPair : True ∧ True := by constructor\n" ++
    "theorem untouched : True := sorry\n"
  let p ← process base {} src
  let original : RepairState := { content := p.content, p, decls := ← collectDecls p }
  let passes := #["apply_terminal_tactics", "remove_extraneous_tactics", "insert_sorries", "remove_unknown_options"]
  let result ← runRepairs base {} original #[`extra, `openPair] passes #["skip", "trivial"]
  let expected := "import Init\ntheorem extra : True := by\n  trivial\n" ++
    "theorem openPair : True ∧ True := by constructor; all_goals trivial\ntheorem untouched : True := sorry\n"
  unless result.content == expected && result.tool.errors.isEmpty && !result.p.hasErrors do
    throw <| IO.userError s!"repair passes returned {repr result.content}, {result.tool.errors}"
  for (k, n) in result.stats do
    let count := if k == "remove_unknown_options" then 2 else if passes.contains k then 1 else 0
    unless n == count do throw <| IO.userError s!"{k}: expected {count}, got {n}"
  let again ← runRepairs base {} {result with stats := repairs.map (·, 0)} #[`extra, `openPair] passes #["trivial"]
  unless again.content == expected && again.stats.all (·.2 == 0) do throw <| IO.userError "repeated repair changed a finished selection"

def simplifyBinders (env : Environment) : IO Unit := do
  let base := repairBase env
  let header := "import Init\nset_option linter.unusedVariables true\n"
  let decl := "theorem keep (left stable right : Nat) : True := trivial\n"
  let call := "theorem useIt : True := keep 1 (stable := 2) 3\n"
  for (tailText, expectedErrors) in [("", false), ("#check unknownExistingName\n", true)] do
    let source := header ++ decl ++ call ++ tailText
    let expected := header ++ decl.replace "left stable right" "_ stable _" ++ call ++ tailText
    let r ← runProofTool simplifyTheorems base source [("names", toJson #["keep"]),
      ("simplifications", toJson #["rename_unused_vars"])]
    let text ← IO.ofExcept (r.getObjValAs? String "content")
    let count ← passCount r "simplification_stats" "rename_unused_vars"
    let compiled ← process base {} text
    let some value := (compiled.state.env.find? `useIt).bind constValue? | throw <| IO.userError "caller missing"
    unless text == expected && count == 2 && !value.hasSorry && compiled.hasErrors == expectedErrors do
      throw <| IO.userError s!"unexpected simplification: {r}"

def suggestedProofEdits (env : Environment) : IO Unit := do
  let base := repairBase env
  let opening := "import Init\nnamespace Ω\ntheorem sum («🪶» : Nat) : «🪶» + 0 = «🪶» := by "
  let first := "simp? [Nat.add_zero]"
  let middle := " -- preserve this comment\ntheorem pair : True ∧ True := by\n  constructor\n  · "
  let finish := "\ntheorem untouched : True := by exact?\nend Ω\n"
  let src := opening ++ first ++ middle ++ "exact?\n  · exact?" ++ finish
  let run (source : String) : IO (String × Nat) := do
    let r ← runProofTool simplifyTheorems base source [("names", toJson #["Ω.sum", "Ω.pair"]),
      ("simplifications", toJson #["apply_try_this"])]
    let content ← IO.ofExcept (r.getObjValAs? String "content")
    return (content, ← passCount r "simplification_stats" "apply_try_this")
  let (edited, count) ← run src
  unless count == 3 && edited.startsWith opening && hasText edited middle && edited.endsWith finish &&
      !hasText edited first && (edited.splitOn "exact?").length == 2 do
    throw <| IO.userError s!"expected three selected suggestions, got {count}: {edited}"
  let checked ← process base {} (edited ++ "example : 4 + 0 = 4 := Ω.sum 4\nexample : True ∧ True := Ω.pair\n")
  unless !checked.hasErrors do throw <| IO.userError s!"suggested proof failed: {(← checked.leanMessages).errors}"
  for name in [`Ω.sum, `Ω.pair] do
    let some value := (checked.state.env.find? name).bind constValue? | throw <| IO.userError s!"missing {name}"
    if value.hasSorry then throw <| IO.userError s!"suggestion introduced a hole in {name}"
  let (again, repeated) ← run edited
  unless again == edited && repeated == 0 do throw <| IO.userError "simplification was not idempotent"

def simplifySelectedProofs (env : Environment) : IO Unit := do
  let base := repairBase env
  let declarations := (List.range 12).map fun i => s!"theorem goal{i} : True := by exact?\n"
  let many ← runProofTool simplifyTheorems base ("import Init\n" ++ String.join declarations)
    [("simplifications", toJson #["remove_unused_tactics", "apply_try_this"])]
  let contents ← IO.ofExcept (many.getObjValAs? String "content")
  unless (← passCount many "simplification_stats" "apply_try_this") == declarations.length &&
      !hasText contents "exact?" && !(← process base {} contents).hasErrors do
    throw <| IO.userError s!"an earlier proof consumed the later declarations' iterations: {many}"
  let proof := "theorem reduced (n : Nat) : n + 0 = n := by\n  have unused : True := trivial\n" ++
    "  have needed : n + 0 = n := by simp [Nat.mul_one, Nat.add_zero, Nat.one_mul]\n  exact needed\n"
  -- The pass applies diagnostics from the selected compiler. Lean 4.21 has no
  -- unused-simp-argument linter, and later compilers allow the user to disable it.
  let hasLinter := (← getOptionDecls).contains `linter.unusedSimpArgs
  let settings := if hasLinter then [("", true), ("set_option linter.unusedSimpArgs false\n", false)]
                 else [("", false)]
  for (options, emitsHints) in settings do
    let source := "import Init\n" ++ options ++ proof
    let result ← runProofTool simplifyTheorems base source
      [("simplifications", toJson #["remove_unused_haves", "apply_linter_hints"])]
    let text ← IO.ofExcept (result.getObjValAs? String "content")
    let expected := source.replace "  have unused : True := trivial\n" ""
    let expected := if emitsHints then expected.replace "Nat.mul_one, Nat.add_zero, Nat.one_mul" "Nat.add_zero" else expected
    unless text == expected && (← passCount result "simplification_stats" "remove_unused_haves") == 1 &&
        (← passCount result "simplification_stats" "apply_linter_hints") == (if emitsHints then 2 else 0) do
      throw <| IO.userError s!"unexpected simplification of the nested proof: {result}"

def scopedProofRepairs (env : Environment) : IO Unit := do
  let base := repairBase env
  let header := "import Init\nset_option autoImplicit false\n"
  let polymorphic := "theorem keeps (a : α) : a = a := rfl\n"
  let before := header ++ polymorphic ++ "theorem count : 18 + 24 = 42 := by native_decide\n" ++
    "theorem pair : True ∧ True := by constructor\n"
  let repair (source : String) (passes : Array String) := runProofTool repairProofs base source
    [("repairs", toJson passes), ("terminal_tactics", toJson #["trivial"])]
  let initial ← repair before #["enable_autoImplicit", "relax_defeq_transparency", "replace_unsafe_tactics", "insert_sorries"]
  let guarded ← IO.ofExcept (initial.getObjValAs? String "content")
  let expected := (before.replace polymorphic ("set_option autoImplicit true in\n" ++ polymorphic)).replace
    "native_decide" "decide +kernel"
  unless guarded == expected.replace "by constructor" "by constructor; all_goals sorry" &&
      (← IO.ofExcept (initial.getObjValAs? Bool "okay")) do throw <| IO.userError s!"unexpected first stage: {initial}"
  for (pass, n) in [("enable_autoImplicit", 1), ("replace_unsafe_tactics", 1),
      ("insert_sorries", 1), ("relax_defeq_transparency", 0)] do
    unless (← passCount initial "repair_stats" pass) == n do throw <| IO.userError s!"{pass}: {initial}"
  let finalProof ← repair guarded #["apply_terminal_tactics"]
  let finalText ← IO.ofExcept (finalProof.getObjValAs? String "content")
  let compiled ← process base {} (finalText ++ "example : 42 = 42 := keeps 42\nexample : True := pair.1\n")
  unless !compiled.hasErrors && !hasText finalText "sorry" && (← passCount finalProof "repair_stats" "apply_terminal_tactics") == 1 do
    throw <| IO.userError s!"consumer of the repaired declarations: {finalProof}"
  let broken := header ++ "theorem bad : True := by exact unknownProof\n"
  let failed ← repair broken #["enable_autoImplicit", "relax_defeq_transparency"]
  unless (← IO.ofExcept (failed.getObjValAs? String "content")) == broken &&
      !(← IO.ofExcept (failed.getObjValAs? Bool "okay")) do throw <| IO.userError s!"ineffective repair: {failed}"
  let mixed := "import Init\nnamespace Ω\ntheorem mixed : (True ∧ False) ∧ True := ⟨⟨sorry, sorry⟩, by skip⟩\nend Ω\n"
  let partialProof ← repair mixed #["apply_terminal_tactics"]
  let remaining ← IO.ofExcept (partialProof.getObjValAs? String "content")
  let messages ← IO.ofExcept (partialProof.getObjValAs? Msgs "tool_messages")
  unless remaining == mixed.replace "⟨⟨sorry, sorry⟩, by skip⟩" "⟨⟨by trivial, sorry⟩, by skip; trivial⟩" &&
      !(← IO.ofExcept (partialProof.getObjValAs? Bool "okay")) &&
      (← passCount partialProof "repair_stats" "apply_terminal_tactics") == 2 &&
      messages.errors.size == 1 && hasText messages.errors[0]! "line 3 in 'Ω.mixed'" do
    throw <| IO.userError s!"wrong remaining obligation: {partialProof}"

end Tests
