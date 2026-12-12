import EurekaEngine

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
  for (source, appended, truncated, onlySkip) in [
      ("by\n  trace_state -- goal α stays visible\n  trivial -- close β",
        "by\n  trace_state -- goal α stays visible\n  trivial -- close β\n  done",
        "by\n  trace_state -- goal α stays visible", "by\n  skip"),
      ("by\n  trace_state /- first /- nested -/ note -/ -- keep both\n  trivial /- final\n  note -/",
        "by\n  trace_state /- first /- nested -/ note -/ -- keep both\n  trivial /- final\n  note -/\n  done",
        "by\n  trace_state /- first /- nested -/ note -/ -- keep both", "by\n  skip"),
      ("by { trace_state /- before -/; trivial /- after -/ }",
        "by { trace_state /- before -/; trivial /- after -/\n     done }",
        "by { trace_state /- before -/ }", "by { skip }"),
      ("by trace_state; trivial -- keep this on trivial",
        "by trace_state; trivial -- keep this on trivial\n   done",
        "by trace_state", "by skip")] do
    let proof ← IO.ofExcept (Parser.runParserCategory env `term source)
    let some seq := proof.getArgs.find? isTacticSeq | throw <| IO.userError "missing comment fixture sequence"
    let #[first, last] := seqTactics seq | throw <| IO.userError "expected two tactics around comments"
    repaired "append near a comment" source appended (appendTacticEdit source proof "done")
    repaired "keep the retained tactic's comment" source truncated (truncateSeqEdit source seq last)
    repaired "drop comments on removed tactics" source onlySkip (truncateSeqEdit source seq first)
  for (source, expected) in [
      ("by\n  skip\n  trivial", "by\n  trivial"),
      ("by\n  skip   \n  trivial", "by\n  trivial"),
      ("by\n  skip -- keep α\n  trivial", "by\n  -- keep α\n  trivial"),
      ("by\n  skip /- keep β -/\n  trivial", "by\n  /- keep β -/\n  trivial"),
      ("by\n  skip   ", "by\n")] do
    let proof ← IO.ofExcept (Parser.runParserCategory env `term source)
    let some seq := proof.getArgs.find? isTacticSeq
      | throw <| IO.userError "missing multiline sequence"
    let some first := (seqTactics seq)[0]? | throw <| IO.userError "missing tactic to delete"
    repaired "delete standalone tactic" source expected (deleteTacticEdit source first)
  for (source, expected) in [
      ("by skip; trivial", "by trivial"),
      ("by skip;trivial", "by trivial"),
      ("by { skip /- α /- ; -/ note -/; trivial }", "by { /- α /- ; -/ note -/ trivial }"),
      ("by skip; /- keep β -/ trivial", "by /- keep β -/ trivial")] do
    let proof ← IO.ofExcept (Parser.runParserCategory env `term source)
    let some seq := proof.getArgs.find? isTacticSeq | throw <| IO.userError "missing inline sequence"
    let #[first, _] := seqTactics seq | throw <| IO.userError "expected two inline tactics"
    repaired "delete the first inline tactic" source expected (deleteTacticEdit source first)

def simpArgumentEdits (env : Environment) : IO Unit := do
  for (source, target, expected) in [
      ("simp only [Nat.mul_one, Nat.add_zero]", "Nat.mul_one", "simp only [Nat.add_zero]"),
      ("simp only [Nat.add_zero, Nat.mul_one]", "Nat.mul_one", "simp only [Nat.add_zero]"),
      ("simp [usingLemma (1, 2) /- keep , -/, Nat.add_zero]", "usingLemma (1, 2)",
        "simp [ /- keep , -/ Nat.add_zero]"),
      ("simp [Nat.mul_one]", "Nat.mul_one", "simp []")] do
    let tactic ← IO.ofExcept (Parser.runParserCategory env `tactic source)
    let some arg := (findNodes tactic (·.isOfKind ``Parser.Tactic.simpLemma)).find?
        (fun arg => stxText source arg == target)
      | throw <| IO.userError s!"missing simp argument in {source}"
    let some pos := arg.getPos? | throw <| IO.userError "missing argument location"
    repaired "delete a parsed simp argument" source expected (deleteSimpArgEdit source tactic pos)
    discard <| IO.ofExcept (Parser.runParserCategory env `tactic expected)
    unless (deleteSimpArgEdit source tactic 0).isNone do
      throw <| IO.userError "a position outside the argument list changed the tactic"

def simplifyTacticCandidates (env : Environment) : IO Unit := do
  for (source, expected) in [
      ("by focus focus (skip; exact True.intro)", #["skip", "exact True.intro"]),
      ("by skip; constructor <;> (skip; exact True.intro)",
        #["skip", "constructor", "skip", "exact True.intro", "constructor <;> (skip; exact True.intro)"])] do
    let proof ← IO.ofExcept (Parser.runParserCategory env `term source)
    let candidates := leafTactics env proof #[Syntax.missing]
    unless candidates[0]? == some Syntax.missing &&
        (candidates.extract 1 candidates.size).map (stxText source) == expected do
      throw <| IO.userError s!"wrong simplification candidates in {source}: {candidates.map (stxText source)}"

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

def simplifyTacticLayout (env : Environment) : IO Unit := do
  let base := repairBase env
  let some simplify := Tools.find? "simplify_theorems"
    | throw <| IO.userError "simplify_theorems is not registered"
  let comment := "-- keep α with its proof"
  let header := "import Init\ntheorem pair : True ∧ True := by\n  constructor\n"
  let input := header ++ s!"  · skip   \n    skip   \n    skip {comment}\n    exact True.intro\n" ++
    "  · have spare : Nat := 7  \n    exact True.intro\n"
  let output := header ++ s!"  ·\n    {comment}\n    exact True.intro\n  ·\n    exact True.intro\n"
  let pass := "remove_unused_tactics"
  let args := [("simplifications", toJson #[pass])]
  for ending in ["\n", "\r\n"] do
    let result ← runProofTool simplify base (input.replace "\n" ending) args
    let content ← IO.ofExcept (result.getObjValAs? String "content")
    let messages ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    unless content == output.replace "\n" ending && messages.errors.isEmpty &&
        (← passCount result "simplification_stats" pass) == 4 do
      throw <| IO.userError s!"unexpected layout after deleting tactics: {repr content}"
    let again ← runProofTool simplify base content args
    unless (← IO.ofExcept (again.getObjValAs? String "content")) == content &&
        (← passCount again "simplification_stats" pass) == 0 do
      throw <| IO.userError s!"repeated simplification changed a finished proof: {again}"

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
  let p ← process base {} source
  let decls ← collectDecls p
  let some d := decls.find? (·.userName == `Ω.pair) | throw <| IO.userError "pair missing"
  let health := declHealth p d
  unless health.sorries == 2 && health.errors == 0 && !health.clean do
    throw <| IO.userError s!"two holes: {repr health}"
  let state : RepairState := { content := p.content, p, decls }
  let start := (header ++ "⟨").utf8ByteSize
  let replaceFirst (text : String) : Edit := ⟨start, start + "sorry".utf8ByteSize, text⟩
  let better (a b : DeclHealth) := b.errors ≤ a.errors && b.sorries < a.sorries
  let some accepted ← tryEdit state base {} d (replaceFirst "True.intro") better
    | throw <| IO.userError "repair of the first independent hole was discarded"
  unless accepted.content == header ++ "⟨True.intro, sorry⟩" ++ tailText do throw <| IO.userError "wrong edited source"
  let some changed := accepted.decls.find? (·.userName == `Ω.pair) | throw <| IO.userError "edited declaration missing"
  unless (declHealth accepted.p changed).sorries == 1 do throw <| IO.userError "expected one remaining hole"
  for edit in [replaceFirst "sorry", replaceFirst "false", ⟨0, source.utf8ByteSize, "import Init\n"⟩] do
    if (← tryEdit state base {} d edit better).isSome then throw <| IO.userError s!"accepted edit: {repr edit}"

  let pending ← process base {} (header ++ "by constructor" ++ tailText)
  let some openDecl := (← collectDecls pending).find? (·.userName == `Ω.pair)
    | throw <| IO.userError "missing unfinished declaration"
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
  let selected := original.select (original.decls.filter (·.userName != `untouched))
  let passes := #["apply_terminal_tactics", "remove_extraneous_tactics", "insert_sorries", "remove_unknown_options"]
  let result ← runRepairs base {} selected passes #["skip", "trivial"]
  let expected := "import Init\ntheorem extra : True := by\n  trivial\n" ++
    "theorem openPair : True ∧ True := by constructor; all_goals trivial\ntheorem untouched : True := sorry\n"
  unless result.content == expected && result.tool.errors.isEmpty && !result.p.hasErrors do
    throw <| IO.userError s!"repair passes returned {repr result.content}, {result.tool.errors}"
  for (k, n) in result.stats do
    let count := if k == "remove_unknown_options" then 2 else if passes.contains k then 1 else 0
    unless n == count do throw <| IO.userError s!"{k}: expected {count}, got {n}"
  let again ← runRepairs base {} {result with stats := repairs.map (·, 0)} passes #["trivial"]
  unless again.content == expected && again.stats.all (·.2 == 0) do throw <| IO.userError "repeated repair changed a finished selection"

def repairSelection (env : Environment) : IO Unit := do
  let base := repairBase env
  let header := "import Init\n"
  let indices := ("indices", toJson #[1])
  for (tool, body, options) in [
      (repairProofs, "sorry", [("repairs", toJson #["apply_terminal_tactics"]), ("terminal_tactics", toJson #["trivial"])]),
      (simplifyTheorems, "by\n  skip\n  trivial", [("simplifications", toJson #["remove_unused_tactics"])])] do
    let decl := s!"theorem duplicate : True := {body}\n"
    let result ← runProofTool tool base (header ++ decl ++ decl) (indices :: options)
    let content ← IO.ofExcept (result.getObjValAs? String "content")
    unless content.startsWith (header ++ decl) do
      throw <| IO.userError s!"the first declaration changed when index 1 was selected: {content}"

  let exampleSource := "example : True := sorry\n"
  let source := header ++ "set_option eurekaUnknownExampleOption true\n" ++ exampleSource ++ exampleSource
  let result ← runProofTool repairProofs base source [indices, ("theorems_only", toJson false),
    ("repairs", toJson #["remove_unknown_options", "apply_terminal_tactics"]), ("terminal_tactics", toJson #["trivial"])]
  let content ← IO.ofExcept (result.getObjValAs? String "content")
  unless content == header ++ exampleSource ++ "example : True := by trivial\n" &&
      (← passCount result "repair_stats" "remove_unknown_options") == 1 &&
      (← passCount result "repair_stats" "apply_terminal_tactics") == 1 do
    throw <| IO.userError s!"the selected example did not survive an earlier edit: {result}"

def terminalRepairBoundaries (env : Environment) : IO Unit := do
  let base := repairBase env
  let run (source tactic expected reader : String) (count := 1) := do
    let result ← runProofTool repairProofs base ("import Init\n" ++ source)
      [("repairs", toJson #["apply_terminal_tactics"]), ("terminal_tactics", toJson #[tactic]),
       ("theorems_only", toJson false)]
    let repaired ← IO.ofExcept (result.getObjValAs? String "content")
    unless (← IO.ofExcept (result.getObjValAs? Bool "okay")) && hasText repaired expected &&
        (← passCount result "repair_stats" "apply_terminal_tactics") == count do
      throw <| IO.userError s!"terminal repair lost a boundary: {result}"
    let checked ← runProofTool check base (repaired ++ reader) [("theorems_only", toJson false)]
    unless (← IO.ofExcept (checked.getObjValAs? Bool "okay")) &&
        (← IO.ofExcept (checked.getObjValAs? (Array String) "failed_declarations")).isEmpty do
      throw <| IO.userError s!"terminal repair changed the continuation: {checked}"

  let tactic := "first\n| exact True.intro\n| trivial"
  run ("theorem answer : True ∧ True := by\n  constructor\n  · sorry\n    done\n  · trivial\n")
    tactic (s!"· (\n{tactic}\n)\n    done\n  · trivial") "example : True := answer.2\n"
  run ("theorem answer : True := by\n  have h : True := by\n    skip -- keep this\n  exact h\n")
    tactic (s!"skip -- keep this\n    (\n{tactic}\n)\n  exact h") "example : True := answer\n"
  for body in ["constructor", "constructor\n  all_goals sorry"] do
    run (s!"theorem answer : (True ∧ True) ∧ (True ∧ True) := by\n  {body}\n")
      "constructor\nall_goals trivial" "all_goals (\nconstructor\nall_goals trivial\n)"
      "example : True := answer.2.2\n"
  run "def argument : Nat := Nat.add sorry 2\ndef preceding : Nat := sorry + 1\n"
    "first | exact 7 | exact 8" "(by first | exact 7 | exact 8) + 1"
    "example : argument = 9 ∧ preceding = 8 := ⟨rfl, rfl⟩\n" 2
  run "def argument : Nat := Nat.add sorry 2\n" "exact 7 -- supply the first summand"
    "exact 7 -- supply the first summand\n)) 2" "example : argument = 9 := rfl\n"
  let literal := "\"first\nsecond\""
  let statement := s!"{literal} = {literal}"
  let tactic := s!"first\n| exact (rfl : {statement})\n| done"
  run (s!"theorem answer : {statement} := by\n  have h : {statement} := by\n    sorry\n  exact h\n")
    tactic tactic s!"example : {statement} := answer\n"

def terminalRepairLineEndings (env : Environment) : IO Unit := do
  let base := repairBase env
  let source := "import Init\ntheorem first : True ∧ True := ⟨sorry, sorry⟩\n" ++
    "theorem second : True := sorry\n"
  let expected := source.replace "sorry" "by (\nskip\ntrivial\n)"
  let p ← process base {} source
  let original : RepairState := { content := p.content, p, decls := ← collectDecls p }
  for tactic in #["skip\ntrivial", "skip\r\ntrivial"] do
    let result ← runRepairs base {} (original.select original.decls) #["apply_terminal_tactics"] #[tactic]
    unless result.content == expected && result.p.content == expected && result.tool.errors.isEmpty &&
        (result.stats.find? (·.1 == "apply_terminal_tactics")).any (·.2 == 3) &&
        result.decls.all (fun decl => (declHealth result.p decl).clean) do
      throw <| IO.userError s!"multiline terminal tactic lost a repair: {repr result.content}"

def terminalRepairMacroProofs (env : Environment) : IO Unit := do
  let base := repairBase env
  let pass := "apply_terminal_tactics"
  let repair (source : String) (fields : List (String × Json) := []) :=
    runProofTool repairProofs base source
      ([("repairs", toJson #[pass]), ("terminal_tactics", toJson #["rfl", "trivial"])] ++ fields)
  let content (result : Json) := IO.ofExcept (result.getObjValAs? String "content")
  let check (src : String) (failed : Array String) : IO Unit := do
    let result ← runProofTool EurekaEngine.check base src []
    unless (← IO.ofExcept (result.getObjValAs? Bool "okay")) &&
        (← IO.ofExcept (result.getObjValAs? (Array String) "failed_declarations")) == failed do
      throw <| IO.userError s!"macro proof repair changed the wrong declaration: {result}"

  let proof := "import Init\nmacro \"prove \" n:ident \" from \" p:term : command =>\n" ++
    "  `(theorem $n : True := $p)\n"
  for (source, expected) in #[("prove claim from (by sorry)\n", "(by trivial)"),
      ("prove claim from (by skip)\n", "(by skip; trivial)")] do
    let result ← repair (proof ++ source) [("names", toJson #["claim"])]
    let out ← content result
    unless hasText out expected && (← passCount result "repair_stats" pass) == 1 do
      throw <| IO.userError s!"terminal repair missed a written macro proof: {result}"
    check (out ++ "example : True := claim\n") #[]

  let pair := "import Init\nmacro \"pair \" a:ident b:ident \" from \" p:term \" and \" q:term : command =>\n" ++
    "  `(section\n    theorem $a : True := $p\n    theorem $b : True := $q\n  end)\n"
  let source := pair ++ "pair first second from sorry and sorry\n"
  let second ← repair source [("indices", toJson #[(-1 : Int)])]
  let out ← content second
  unless hasText out "first second from sorry and by trivial" && (← passCount second "repair_stats" pass) == 1 do
    throw <| IO.userError s!"declarations sharing a command position could not be distinguished: {second}"
  check out #["first"]

  let shared := "import Init\nmacro \"pair \" a:ident b:ident \" from \" p:term : command =>\n" ++
    "  `(section\n    theorem $a : True := $p\n    theorem $b : True := by exact $p\n  end)\n" ++
    "pair first second from sorry\n"
  let kept ← repair shared [("names", toJson #["second"])]
  let warnings ← IO.ofExcept (kept.getObjValAs? Msgs "tool_messages")
  unless (← content kept) == shared && (← passCount kept "repair_stats" pass) == 0 &&
      warnings.warnings.any (fun w => hasText w "cannot be edited for this selection") do
    throw <| IO.userError s!"a shared argument was edited for an unselected proof: {kept}"
  let both ← repair shared [("names", toJson #["first", "second"])]
  unless (← passCount both "repair_stats" pass) == 1 do
    throw <| IO.userError s!"a shared proof should be repaired once: {both}"
  check (← content both) #[]

  let changing := "import Init\nmacro \"signature \" name:ident \" from \" proof:term : command => do\n" ++
    "  if proof.raw.getKind == `Lean.Parser.Term.sorry then\n" ++
    "    `(theorem $name : True := $proof)\n" ++
    "  else\n    `(theorem $name : True ∧ True := ⟨trivial, trivial⟩)\n" ++
    "signature claim from sorry\n"
  let unchanged ← repair changing [("names", toJson #["claim"])]
  unless (← content unchanged) == changing && (← passCount unchanged "repair_stats" pass) == 0 do
    throw <| IO.userError s!"terminal repair changed the generated statement: {unchanged}"

def terminalRepairMixedGoals (env : Environment) : IO Unit := do
  let base := repairBase env
  let header := "import Init\ntheorem pairing (n : Nat) : True ∧ n = n := by\n  constructor\n"
  let run (body : String) (tactics : Array String) :=
    runProofTool repairProofs base (header ++ "  " ++ body ++ "\n")
      [("repairs", toJson #["apply_terminal_tactics"]), ("terminal_tactics", toJson tactics)]
  let tactics := #["first | skip | fail \"still open\"", "exact True.intro -- keep α", "rfl"]
  for (body, scripts) in [("skip -- keep β", tactics), ("all_goals sorry", tactics),
      ("all_goals exact sorry", #["unavailableTerminalTactic"] ++ tactics)] do
    let result ← run body scripts
    let output ← IO.ofExcept (result.getObjValAs? String "content")
    let checked ← runProofTool check base (output ++ "example : (7 : Nat) = 7 := (pairing 7).2\n") []
    unless (← IO.ofExcept (result.getObjValAs? Bool "okay")) &&
        (← passCount result "repair_stats" "apply_terminal_tactics") == 1 &&
        hasText output "exact True.intro -- keep α" &&
        (!hasText body "keep β" || hasText output "skip -- keep β") &&
        (← IO.ofExcept (checked.getObjValAs? Bool "okay")) do
      throw <| IO.userError s!"could not combine terminal tactics at {body}: {result}"

  let rejected ← run "skip" #["skip", "exact True.intro"]
  unless !(← IO.ofExcept (rejected.getObjValAs? Bool "okay")) &&
      (← passCount rejected "repair_stats" "apply_terminal_tactics") == 0 &&
      (← IO.ofExcept (rejected.getObjValAs? String "content")) == header ++ "  skip\n" do
    throw <| IO.userError s!"an incomplete combination changed the proof: {rejected}"

def batchedOpenGoalLookups (env : Environment) : IO Unit := do
  let node (kind : Name) (start stop : Nat) (children : Array Syntax := #[]) :=
    Syntax.node (.synthetic (RawPos.ofIdx start) (RawPos.ofIdx stop)) kind children
  let tree := node `outer 2 20 #[
    node `wide 4 14 #[node `first 8 12, node `ignored 9 10],
    node `second 8 12, node `right 15 16, Syntax.node .none `unlocated #[]]
  let positions := ((Array.range 24).map RawPos.ofIdx).reverse.push (RawPos.ofIdx 9)
  let keep (n : Syntax) := n.getKind != `ignored
  let indexed ← innermostAtPositions tree positions keep
  for pos in positions do
    unless indexed[pos.idx]? == innermostAt tree pos keep do
      throw <| IO.userError s!"the range lookup changed the selected syntax at {pos.idx}"
  unless (indexed[9]?.map Syntax.getKind) == some `first && indexed[21]?.isNone do
    throw <| IO.userError "the range lookup lost the first overlapping node or widened a range"
  for missing in [#[], #[RawPos.ofIdx 1], #[RawPos.ofIdx 22]] do
    let empty ← innermostAtPositions tree missing keep
    unless empty.isEmpty do throw <| IO.userError "a lookup outside the syntax selected a node"

  let base := repairBase env
  let measureLookup (pairs : Nat) : IO (Nat × Processed × Decl) := do
    let source := "import Init\ntheorem pending : True := by\n" ++
      String.join (List.replicate pairs ("  have h : True := by skip\n  clear h\n" ++
        "  have h : True ∧ True := by constructor\n  clear h\n")) ++ "  trivial\n"
    let processed ← process base {} source
    let some pending := (← collectDecls processed).find? (·.userName == `pending)
      | throw <| IO.userError "missing unfinished proof"
    let start ← IO.getNumHeartbeats
    let blocks ← openGoalBlocks processed pending
    let cost := (← IO.getNumHeartbeats) - start
    let counts := (blocks.qsort (fun a b => a.1.getPos?.getD 0 < b.1.getPos?.getD 0)).map (·.2)
    unless counts == (Array.range (2 * pairs)).map (fun i => i % 2 + 1) do
      throw <| IO.userError s!"the batched lookup returned the wrong goal counts: {counts}"
    return (cost, processed, pending)
  let (smallCost, processed, pending) ← measureLookup 24
  let (largeCost, _, _) ← measureLookup 96
  -- Count allocations inside the lookup. Quadrupling the inputs should stay well
  -- below the sixteenfold growth of one full traversal per diagnostic.
  unless largeCost < 8 * smallCost do
    throw <| IO.userError s!"open goal lookup allocations grew from {smallCost} to {largeCost}"
  let token ← IO.CancelToken.new
  token.set
  let .error (.runtime "lean worker timeout after 0.25s" (some "LeanTimeout")) ←
    (tryLeanIO 0.25 (innermostAtPositions tree positions keep (some token))).run
    | throw <| IO.userError "syntax lookup continued after cancellation"
  let .error (.runtime "lean worker timeout after 0.25s" (some "LeanTimeout")) ←
    (tryLeanIO 0.25 (openGoalBlocks processed pending (some token))).run
    | throw <| IO.userError "open goal lookup continued after cancellation"

def nestedOpenGoalRepairs (env : Environment) : IO Unit := do
  let base := repairBase env
  let run (source : String) (pass : String) (tactics := #["trivial"]) :=
    runProofTool repairProofs base source
      [("repairs", toJson #[pass]), ("terminal_tactics", toJson tactics)]
  for (body, statement, sites) in [
      ("by { constructor; }\n", "True ∧ True", 1),
      ("by constructor; · skip -- retain α\n", "True ∧ True", 2),
      ("by { constructor; · skip }\n", "True ∧ True", 2),
      ("by constructor; · constructor\n", "(True ∧ True) ∧ True", 2),
      ("by constructor; · constructor; · skip -- retain α\n", "(True ∧ True) ∧ True", 3),
      ("by\n  constructor\n  · constructor\n    · skip -- retain α\n", "(True ∧ True) ∧ True", 3),
      ("by\n  constructor\n  case left =>\n    skip -- retain α\n  case right => trivial\n",
        "True ∧ True", 1),
      ("by\n  constructor\n  next => skip\n  next => trivial\n", "True ∧ True", 1),
      ("by\n  constructor\n  case left =>\n    constructor\n    case left => skip\n" ++
        "    case right => skip -- retain α\n  case right => trivial\n", "(True ∧ True) ∧ True", 2),
      ("by\n  cases true with\n  | false => skip\n  | true => trivial\n", "True", 1),
      ("by\n  induction 0 with\n  | zero =>\n    skip -- retain α\n  | succ n ih => exact ih\n", "True", 1),
      ("by\n  match true with\n  | false => skip -- retain α\n  | true => trivial\n", "True", 1),
      ("by\n  constructor\n  all_goals exact (by { constructor; })\n",
        "(True ∧ True) ∧ (True ∧ True)", 1)] do
    let source := s!"import Init\ntheorem nested (α : Type) : {statement} := {body}"
    let staged ← run source "insert_sorries"
    let stagedSource ← IO.ofExcept (staged.getObjValAs? String "content")
    unless (← IO.ofExcept (staged.getObjValAs? Bool "okay")) &&
        (← passCount staged "repair_stats" "insert_sorries") == sites do
      throw <| IO.userError s!"a placeholder escaped its tactic block: {staged}"
    for input in [source, stagedSource] do
      let closed ← run input "apply_terminal_tactics"
      let output ← IO.ofExcept (closed.getObjValAs? String "content")
      let checked ← process base {} output
      let some proof := (checked.state.env.find? `nested).bind constValue?
        | throw <| IO.userError output
      unless (← IO.ofExcept (closed.getObjValAs? Bool "okay")) &&
          (← passCount closed "repair_stats" "apply_terminal_tactics") == sites &&
          !checked.hasErrors && !proof.hasSorry &&
          (!hasText body "retain α" || hasText output "retain α") do
        throw <| IO.userError s!"a terminal tactic escaped its block: {closed}"

  let partialSource := "import Init\ntheorem partialProof (p : Prop) (hp : p) : False ∧ p := " ++
    "by constructor; · skip\n"
  let partialResult ← run partialSource "apply_terminal_tactics" #["exact hp"]
  let partialOutput ← IO.ofExcept (partialResult.getObjValAs? String "content")
  let diagnostics ← IO.ofExcept (partialResult.getObjValAs? Msgs "lean_messages")
  unless !(← IO.ofExcept (partialResult.getObjValAs? Bool "okay")) &&
      (← passCount partialResult "repair_stats" "apply_terminal_tactics") == 1 &&
      diagnostics.errors.size == 1 && hasText diagnostics.errors[0]! "⊢ False" &&
      hasText partialOutput "exact hp" do
    throw <| IO.userError s!"the remaining inner goal blocked an independent repair: {partialResult}"

def terminalRepairElaboratedHoles (env : Environment) : IO Unit := do
  let base := repairBase env
  let header := "import Init\ndef answer : Nat := "
  let run (source : String) (tactics : Array String) :=
    runProofTool repairProofs base source [("repairs", toJson #["apply_terminal_tactics"]),
      ("terminal_tactics", toJson tactics), ("theorems_only", toJson false)]
  for (condition, otherwise, count) in [
      ("sorry", "3", 1), ("(by sorry)", "3", 1), ("sorry", "sorry", 2)] do
    let source := s!"{header}if {condition} then 2 else {otherwise}\n"
    let p ← process base {} source
    let #[d] ← collectDecls p | throw <| IO.userError "expected the unfinished definition"
    let health := declHealth p d
    unless health.errors > 0 && health.sorries == count do
      throw <| IO.userError s!"wrong hole count in {source}: {repr health}"
    let repaired ← run source #["skip", "exact True", "exact 3"]
    let output ← IO.ofExcept (repaired.getObjValAs? String "content")
    let finalBranch := if otherwise == "sorry" then "(by exact 3)" else otherwise
    unless (← IO.ofExcept (repaired.getObjValAs? Bool "okay")) &&
        (← passCount repaired "repair_stats" "apply_terminal_tactics") == count &&
        output == s!"{header}if (by exact True) then 2 else {finalBranch}\n" do
      throw <| IO.userError s!"terminal repair could not finish the definition: {repaired}"
    unless !(← process base {} (output ++ "example : answer = 2 := rfl\n")).hasErrors do
      throw <| IO.userError "the repaired definition computes the wrong value"

  let unreachable := header ++ "by\n  fail \"earlier diagnostic\"\n  sorry\n"
  let p ← process base {} unreachable
  let #[d] ← collectDecls p | throw <| IO.userError "expected the failing definition"
  unless (declHealth p d).sorries == 0 do
    throw <| IO.userError "counted a hole in a tactic that did not run"
  let result ← run unreachable #["exact 3"]
  unless (← IO.ofExcept (result.getObjValAs? String "content")) == unreachable &&
      (← passCount result "repair_stats" "apply_terminal_tactics") == 0 do
    throw <| IO.userError s!"edited an unreached hole: {result}"

def nestedOptionRepairs (env : Environment) : IO Unit := do
  let base := repairBase env
  let broken := "set_option eurekaUnknownOuter true in"
  let inner := "set_option eurekaUnknownInner true in"
  let valid := "set_option maxRecDepth 256 in"
  let repair (source : String) := runProofTool repairProofs base ("import Init\n" ++ source)
    [("repairs", toJson #["remove_unknown_options"])]
  for (source, expected) in [
      (s!"{valid}\n{broken}\n{inner}\ntheorem result : True := trivial\n",
        s!"{valid}\ntheorem result : True := trivial\n"),
      (s!"theorem result : True := {broken} {valid} {inner} trivial\n",
        s!"theorem result : True := {valid} trivial\n"),
      (s!"theorem result : True := by\n  {broken}\n    {inner}\n      {valid}\n        trivial\n",
        s!"theorem result : True := by\n  {valid}\n        trivial\n")] do
    let repaired ← repair source
    let content ← IO.ofExcept (repaired.getObjValAs? String "content")
    unless content == "import Init\n" ++ expected && (← IO.ofExcept (repaired.getObjValAs? Bool "okay")) &&
        (← passCount repaired "repair_stats" "remove_unknown_options") == 2 do
      throw <| IO.userError s!"nested options were not removed in one pass: {repaired}"
    let repeated ← repair expected
    unless (← IO.ofExcept (repeated.getObjValAs? String "content")) == content &&
        (← passCount repeated "repair_stats" "remove_unknown_options") == 0 do
      throw <| IO.userError s!"repeating the repair changed the valid option: {repeated}"
  let invalid ← repair s!"theorem result : False := {broken} {inner} exactNotHere\n"
  let lean ← IO.ofExcept (invalid.getObjValAs? Msgs "lean_messages")
  unless !(← IO.ofExcept (invalid.getObjValAs? Bool "okay")) && (← passCount invalid "repair_stats" "remove_unknown_options") == 2 &&
      lean.errors.size == 1 && hasText lean.errors[0]! "exactNotHere" do
    throw <| IO.userError s!"last repair lost a separate elaboration error: {invalid}"
  let custom := s!"theorem untouched : True := by\n  {valid}\n    fail \"Unknown option `pretend`\"\n"
  let untouched ← repair custom
  unless !(← IO.ofExcept (untouched.getObjValAs? Bool "okay")) &&
      (← IO.ofExcept (untouched.getObjValAs? String "content")) == "import Init\n" ++ custom &&
      (← passCount untouched "repair_stats" "remove_unknown_options") == 0 do
    throw <| IO.userError s!"a diagnostic inside the proof removed its valid option: {untouched}"

private def commandLocalOptionRepairs (base : BaseEnv) : IO Unit := do
  let header := "import Init\nset_option autoImplicit false\n"
  let scope := "set_option autoImplicit /- keep α -/ "
  let proofText := "theorem chosen (a : α) : a = a := rfl\n"
  let neighbor := "set_option autoImplicit false in\ntheorem neighbor : True := trivial\n"
  let repair (source : String) := runProofTool repairProofs base source
    [("names", toJson #["chosen"]), ("repairs", toJson #["enable_autoImplicit"])]
  for (outer, gap) in [
      ("", "\n"), ("", " "), ("set_option autoImplicit false in\nopen Nat in\n", "\n")] do
    let source := header ++ outer ++ scope ++ "false in" ++ gap ++ proofText ++ neighbor
    let expected := header ++ outer ++ scope ++ "true in" ++ gap ++ proofText ++ neighbor
    let row ← repair source
    let content ← IO.ofExcept (row.getObjValAs? String "content")
    unless content == expected && (← IO.ofExcept (row.getObjValAs? Bool "okay")) &&
        (← passCount row "repair_stats" "enable_autoImplicit") == 1 do
      throw <| IO.userError s!"did not repair the active option wrapper: {row}"
    let repeated ← repair content
    unless (← IO.ofExcept (repeated.getObjValAs? String "content")) == expected &&
        (← passCount repeated "repair_stats" "enable_autoImplicit") == 0 do
      throw <| IO.userError s!"reapplying the option repair changed the source: {repeated}"
  let broken := header ++ scope ++ "false in\ntheorem chosen : True := by exact missingProof\n"
  let row ← repair broken
  unless (← IO.ofExcept (row.getObjValAs? String "content")) == broken &&
      !(← IO.ofExcept (row.getObjValAs? Bool "okay")) &&
      (← passCount row "repair_stats" "enable_autoImplicit") == 0 do
    throw <| IO.userError s!"changed the option for an unrelated proof error: {row}"
  let available ← (do
    try
      let _ ← getOptionDecl `backward.isDefEq.respectTransparency
      pure true
    catch _ => pure false : IO Bool)
  let preamble := "import Init\ndef hidden : Nat := 7\n" ++
    "opaque marked {n : Nat} (k : Nat) : Nat := n + k\n" ++
    "theorem strip (n : Nat) : @marked 7 n + 0 = @marked 7 n := Nat.add_zero _\n" ++
    "set_option backward.isDefEq.respectTransparency "
  let lemmaText := " in\ntheorem chosen : @marked hidden 1 + 0 = @marked hidden 1 := by\n  rw [strip]\n"
  let source := preamble ++ "true" ++ lemmaText
  let expected := if available then preamble ++ "false" ++ lemmaText else source
  let row ← runProofTool repairProofs base source
    [("names", toJson #["chosen"]), ("repairs", toJson #["relax_defeq_transparency"])]
  unless (← IO.ofExcept (row.getObjValAs? String "content")) == expected &&
      (← IO.ofExcept (row.getObjValAs? Bool "okay")) == available &&
      (← passCount row "repair_stats" "relax_defeq_transparency") == (if available then 1 else 0) do
    throw <| IO.userError s!"incorrect result for the command-local transparency option: {row}"

def selectedOptionRepairs (env : Environment) : IO Unit := do
  let base := repairBase env
  commandLocalOptionRepairs base
  let repair (source : String) (selector : String × Json) := runProofTool repairProofs base source
    [selector, ("theorems_only", toJson false), ("repairs", toJson #["remove_unknown_options"])]
  let header := "import Init\n"
  let fileOption := "set_option eurekaUnknownFile true\n"
  let shared := "set_option eurekaUnknownCommand true in\n"
  let unknown := "set_option eurekaUnknownLocal true in"
  let other := "set_option eurekaUnknownNeighbor true in"
  let otherCommand := "set_option eurekaUnknownNeighborWrapper true in\n"
  for (source, first, finished, count, remaining, reader) in [
      (header ++ fileOption ++ shared ++
        s!"theorem chosen : True := by\n  {unknown}\n    trivial\n" ++
        otherCommand ++ s!"theorem neighbor : True := {other} trivial\n",
        header ++ "theorem chosen : True := by\n  trivial\n" ++ otherCommand ++
        s!"theorem neighbor : True := {other} trivial\n",
        header ++ "theorem chosen : True := by\n  trivial\ntheorem neighbor : True := trivial\n",
        3, 2, "example : True ∧ True := ⟨chosen, neighbor⟩\n"),
      (header ++ shared ++
        s!"mutual\n  def chosen : Nat := {unknown} 7\n  def neighbor : Nat := {other} 9\nend\n",
        header ++ s!"mutual\n  def chosen : Nat := 7\n  def neighbor : Nat := {other} 9\nend\n",
        header ++ "mutual\n  def chosen : Nat := 7\n  def neighbor : Nat := 9\nend\n",
        2, 1, "example : chosen + neighbor = 16 := rfl\n")] do
    let staged ← repair source ("names", toJson #["chosen"])
    let output ← IO.ofExcept (staged.getObjValAs? String "content")
    let diagnostics ← IO.ofExcept (staged.getObjValAs? Msgs "lean_messages")
    unless output == first && (← passCount staged "repair_stats" "remove_unknown_options") == count &&
        !diagnostics.errors.isEmpty && diagnostics.errors.all (hasText · "eurekaUnknownNeighbor") do
      throw <| IO.userError s!"an option repair changed an unselected declaration: {staged}"
    let complete ← repair output ("indices", toJson #[1])
    let result ← IO.ofExcept (complete.getObjValAs? String "content")
    unless result == finished && (← IO.ofExcept (complete.getObjValAs? Bool "okay")) &&
        (← passCount complete "repair_stats" "remove_unknown_options") == remaining &&
        !(← process base {} (result ++ reader)).hasErrors do
      throw <| IO.userError s!"the remaining option could not be repaired independently: {complete}"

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

def simplifyAlternatives (env : Environment) : IO Unit := do
  let base := repairBase env
  let simplify (src pass : String) (opts : List (String × Json) := []) := runProofTool simplifyTheorems base src
    (("simplifications", toJson #[pass]) :: opts)
  let proof := "import Init\ntheorem t : True := by\n  first | trivial | exact True.intro\n"
  let result ← simplify proof "remove_unused_tactics"
  let text ← IO.ofExcept (result.getObjValAs? String "content")
  unless text == proof && (← passCount result "simplification_stats" "remove_unused_tactics") == 0 &&
      !(← process base {} (text ++ "example : True := t\n")).hasErrors do
    throw <| IO.userError s!"simplification left an incomplete alternative: {result}"

  let defs := [("theorems_only", toJson false)]
  let needed := "def answer : Nat := by\n  have h : Nat := 7\n  first | exact h | exact 2\n"
  let spare := "def spare : Nat := by\n  have unused : Nat := 99\n  exact 5\n"
  let original := "import Init\n" ++ needed ++ spare
  let expected := "import Init\n" ++ needed ++ "def spare : Nat := by\n  exact 5\n"
  let witness := "example : answer = 7 ∧ spare = 5 := ⟨rfl, rfl⟩\n"
  for tailText in ["", "#check missingBeforeSimplification\n"] do
    let simplified ← simplify (original ++ tailText) "remove_unused_haves" defs
    unless (← IO.ofExcept (simplified.getObjValAs? String "content")) == expected ++ tailText &&
        (← passCount simplified "simplification_stats" "remove_unused_haves") == 1 &&
        !(← process base {} (expected ++ witness)).hasErrors do
      throw <| IO.userError s!"simplification changed a definition or skipped a safe deletion: {simplified}"

  let named := "import Init\nset_option linter.unusedVariables true\ndef keep (left stable : Nat) := 7\n"
  let caller := "def useIt : Nat := by first | exact keep 0 (stable := 2) | exact 3\n"
  let renamed ← simplify (named ++ caller) "rename_unused_vars" (("names", toJson #["keep"]) :: defs)
  let text ← IO.ofExcept (renamed.getObjValAs? String "content")
  unless text == named.replace "left stable" "_ stable" ++ caller &&
      (← passCount renamed "simplification_stats" "rename_unused_vars") == 1 &&
      !(← process base {} (text ++ "example : useIt = 7 := rfl\n")).hasErrors do
    throw <| IO.userError s!"renaming a binder changed a caller's value: {renamed}"

def simplifyProofDependencies (env : Environment) : IO Unit := do
  let base := repairBase env
  let preamble := "import Init\naxiom existing : True\naxiom extra : True\n" ++
    "theorem indirect : True := extra\ntheorem unfinished : True := by sorry\n"
  let cases : List (String × String × Nat × Array Name × Bool) := [
    ("True.intro", "extra", 0, #[], false),
    ("True.intro", "indirect", 0, #[], false),
    ("True.intro", "unfinished", 0, #[], false),
    ("existing", "extra", 0, #[`existing], false),
    ("existing", "existing", 1, #[`existing], false),
    ("existing", "True.intro", 1, #[], false),
    ("unfinished", "unfinished", 1, #[], true),
    ("unfinished", "True.intro", 1, #[], false)]
  for (first, fallback, count, expectedAxioms, usesSorry) in cases do
    let haveLine := s!"  | have h : True := {first}\n    exact h\n"
    let source := preamble ++ "theorem target : True := by\n  first\n" ++ haveLine ++
      s!"  | exact {fallback}\ntheorem dependent : True := target\n"
    for simplification in ["remove_unused_haves", "remove_unused_tactics"] do
      let result ← runProofTool simplifyTheorems base source [
        ("names", toJson #["target"]), ("simplifications", toJson #[simplification])]
      let edited ← IO.ofExcept (result.getObjValAs? String "content")
      let keptExpected := if count == 0 then edited == source else !hasText edited "have h"
      unless keptExpected &&
          (← passCount result "simplification_stats" simplification) == count do
        throw <| IO.userError s!"unexpected proof edit for {first}, {fallback}: {result}"
      let p ← process base {} edited
      let declarations ← collectElaboratedDecls p
      let reports ← reportDecls p (declarations.filter fun d => #[`target, `dependent].contains d.userName)
      unless !p.hasErrors && reports.size == 2 &&
          reports.all (fun r => r.usesSorry == usesSorry && r.badAxioms == expectedAxioms) do
        throw <| IO.userError s!"the edit changed the audited proof dependencies: {edited}"

  let callers := "import Init\nset_option linter.unusedVariables true\naxiom extra : True\n" ++
    "theorem saved (arg unused : Nat) : True := True.intro\n" ++
    "theorem caller : True := by first | exact saved (arg := 1) 2 | exact extra\n"
  let renamed ← runProofTool simplifyTheorems base callers [
    ("names", toJson #["saved"]), ("simplifications", toJson #["rename_unused_vars"])]
  unless (← IO.ofExcept (renamed.getObjValAs? String "content")) ==
      callers.replace "arg unused" "arg _" &&
      (← passCount renamed "simplification_stats" "rename_unused_vars") == 1 do
    throw <| IO.userError s!"a binder edit introduced an axiom in its caller: {renamed}"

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

def insertWrittenMacroPlaceholders (env : Environment) : IO Unit := do
  let base := repairBase env
  let pass := "insert_sorries"
  let run (source : String) (selection : List (String × Json)) :=
    runProofTool repairProofs base source (("repairs", toJson #[pass]) :: selection)
  let content (row : Json) := IO.ofExcept (row.getObjValAs? String "content")
  let macroHeader := "import Init\nmacro \"prove \" n:ident \" from \" p:term : command =>\n" ++
    "  `(theorem $n : True := $p)\n"
  let sibling := "prove spare from (by trivial)\n"
  let source := macroHeader ++ "prove chosen from (by skip)\n" ++ sibling
  let expected := macroHeader ++ "prove chosen from (by skip; sorry)\n" ++ sibling
  for selection in [[], [("names", toJson #["chosen"])], [("indices", toJson #[(-2 : Int)])]] do
    let row ← run source selection
    let output ← content row
    let checked ← runProofTool check base output []
    unless output == expected && (← passCount row "repair_stats" pass) == 1 &&
        (← IO.ofExcept (checked.getObjValAs? Bool "okay")) &&
        (← IO.ofExcept (checked.getObjValAs? (Array String) "failed_declarations")) == #["chosen"] do
      throw <| IO.userError s!"no placeholder was inserted in the chosen macro proof: {row}"
    let again ← run output selection
    unless (← content again) == output && (← passCount again "repair_stats" pass) == 0 do
      throw <| IO.userError s!"a second insertion changed the macro proof: {again}"
    let finished ← runProofTool repairProofs base output [("repairs", toJson #["apply_terminal_tactics"]),
      ("terminal_tactics", toJson #["trivial"])]
    let verified ← runProofTool verifyProof base ((← content finished) ++ "example : True ∧ True := ⟨chosen, spare⟩\n")
      [("formal_statement", toJson expected)]
    unless (← IO.ofExcept (verified.getObjValAs? Bool "okay")) do
      throw <| IO.userError s!"the generated placeholder could not be completed: {verified}"

  let pair := "import Init\nmacro \"pair \" n:ident m:ident \" from \" p:term : command =>\n" ++
    "  `(section\n    theorem $n : True := $p\n    theorem $m : True := $p\n  end)\n"
  let shared := pair ++ "pair chosen spare from (by skip)\n"
  let kept ← run shared [("names", toJson #["chosen"])]
  unless (← content kept) == shared && (← passCount kept "repair_stats" pass) == 0 do
    throw <| IO.userError s!"the repair added a placeholder to a shared macro argument: {kept}"

  let multiple := macroHeader.replace "$n : True" "$n : True ∧ True" ++ "prove chosen from (by constructor)\n"
  let staged ← run multiple []
  let output ← content staged
  unless hasText output "(by constructor; all_goals sorry)" &&
      (← IO.ofExcept (staged.getObjValAs? Bool "okay")) && (← passCount staged "repair_stats" pass) == 1 do
    throw <| IO.userError s!"the repair lost one of the open goals in the macro proof: {staged}"

  let changing := "import Init\npartial def containsSorry : Lean.Syntax → Bool\n" ++
    "  | .atom _ \"sorry\" => true\n  | .node _ _ children => children.any containsSorry\n  | _ => false\n" ++
    "macro \"changes \" n:ident \" from \" p:term : command => do\n" ++
    "  if containsSorry p.raw then\n    `(theorem $n : True ∧ True := ⟨trivial, trivial⟩)\n" ++
    "  else\n    `(theorem $n : True := $p)\nchanges chosen from (by skip)\n"
  let rejected ← run changing []
  unless (← content rejected) == changing && (← passCount rejected "repair_stats" pass) == 0 do
    throw <| IO.userError s!"the repair changed the theorem's signature: {rejected}"

def repairPrefixedGeneratedProof (env : Environment) : IO Unit := do
  let base := repairBase env
  let header := r#"import Init
macro "paired " a:ident b:ident " from " p:term " and " q:term : command =>
  `(section
    theorem $a : True := $p
    theorem $b : True := $q
  end)
"#
  for (proof, holes) in [("True.intro", 0), ("sorry", 1)] do
    let source := header ++ s!"paired finished finished.pending from {proof} and (by skip)\n"
    let expected := source.replace "(by skip)" "(by skip; sorry)"
    for selection in [("names", toJson #["finished.pending"]), ("indices", toJson #[(-1 : Int)])] do
      let result ← runProofTool repairProofs base source
        [("repairs", toJson #["insert_sorries"]), selection]
      let output ← IO.ofExcept (result.getObjValAs? String "content")
      let okay ← IO.ofExcept (result.getObjValAs? Bool "okay")
      unless output == expected && okay && (← passCount result "repair_stats" "insert_sorries") == 1 do
        throw <| IO.userError s!"could not repair the selected sibling: {result}"
      let repaired ← process base {} output
      let #[finished, pending] ← collectElaboratedDecls repaired
        | throw <| IO.userError "the command did not emit both siblings"
      unless (declHealth repaired finished).sorries == holes && (declHealth repaired pending).sorries == 1 do
        throw <| IO.userError "a sibling's proof hole was attributed to the wrong declaration"
      let unindexed := { finished with commandAuxiliaries? := none }
      unless (declHealth repaired unindexed).sorries == holes do
        throw <| IO.userError "the fallback counted holes from a named sibling"

def sharedExtraneousTactics (env : Environment) : IO Unit := do
  let base := repairBase env
  let pass := "remove_extraneous_tactics"
  let run (source : String) := runProofTool repairProofs base source [("repairs", toJson #[pass])]
  let mixed := "import Init\ntheorem mixed : True ∧ 1 = 1 := by\n" ++
    "  constructor\n  all_goals\n    try exact True.intro\n    rfl\n"
  let retained ← run mixed
  let errors ← IO.ofExcept (retained.getObjValAs? Msgs "lean_messages")
  unless (← IO.ofExcept (retained.getObjValAs? String "content")) == mixed &&
      !(← IO.ofExcept (retained.getObjValAs? Bool "okay")) &&
      (← passCount retained "repair_stats" pass) == 0 &&
      errors.errors.size == 1 && errors.errors.all (fun e => hasText e.toLower "no goals") do
    throw <| IO.userError s!"trimming a shared block took away a live tactic: {retained}"

  let repeated := "import Init\ntheorem finished : True ∧ True := by\n" ++
    "  constructor\n  all_goals\n    trivial -- keep α\n    exact True.intro\n"
  let corrected := repeated.replace "    exact True.intro\n" ""
  let trimmed ← run repeated
  unless (← IO.ofExcept (trimmed.getObjValAs? String "content")) == corrected &&
      (← IO.ofExcept (trimmed.getObjValAs? Bool "okay")) &&
      (← passCount trimmed "repair_stats" pass) == 1 do
    throw <| IO.userError s!"one edit was expected for the repeated diagnostic: {trimmed}"
  let rerun ← run corrected
  unless (← IO.ofExcept (rerun.getObjValAs? String "content")) == corrected &&
      (← passCount rerun "repair_stats" pass) == 0 do
    throw <| IO.userError s!"a completed shared proof changed on the second repair: {rerun}"

def removeExtraneousMacroTactics (env : Environment) : IO Unit := do
  let base := repairBase env
  let pass := "remove_extraneous_tactics"
  let run (source : String) (selection : List (String × Json)) := do
    let row ← runProofTool repairProofs base source (("repairs", toJson #[pass]) :: selection)
    let output ← IO.ofExcept (row.getObjValAs? String "content")
    let okay ← IO.ofExcept (row.getObjValAs? Bool "okay")
    return (output, okay, ← passCount row "repair_stats" pass)
  let macroHeader := "import Init\nmacro \"prove \" n:ident \" from \" p:term : command =>\n" ++
    "  `(theorem $n : True := $p)\n"
  let selected := "prove chosen from (by trivial; exact True.intro)\n"
  let sibling := "prove spare from (by trivial)\n"
  let source := macroHeader ++ selected ++ sibling
  let corrected := macroHeader ++ "prove chosen from (by trivial)\n" ++ sibling
  for selection in [[], [("names", toJson #["chosen"])], [("indices", toJson #[(-2 : Int)])]] do
    let (output, okay, count) ← run source selection
    let checked ← process base {} (output ++ "example : True ∧ True := ⟨chosen, spare⟩\n")
    unless output == corrected && okay && count == 1 && !checked.hasErrors do
      throw <| IO.userError s!"the generated tactic repair missed its target: {output}"
    let (again, okay, count) ← run output selection
    unless again == output && okay && count == 0 do
      throw <| IO.userError s!"the generated tactic repair was not idempotent: {again}"

  let pair := "import Init\nmacro \"pair \" n:ident m:ident \" from \" p:term \" and \" q:term : command =>\n" ++
    "  `(section\n    theorem $n : True := $p\n    theorem $m : True := $q\n  end)\n"
  let bad := "(by trivial; exact True.intro)"
  let both := pair ++ s!"pair first second from {bad} and {bad}\n"
  let (output, okay, count) ← run both [("indices", toJson #[(-1 : Int)])]
  unless output == pair ++ s!"pair first second from {bad} and (by trivial)\n" && !okay && count == 1 do
    throw <| IO.userError s!"the repair touched another proof in the same invocation: {output}"
  let (output, okay, count) ← run output [("names", toJson #["first"])]
  unless output == pair ++ "pair first second from (by trivial) and (by trivial)\n" && okay && count == 1 do
    throw <| IO.userError s!"the remaining macro proof could not be repaired: {output}"

  let shared := "import Init\nmacro \"pair \" n:ident m:ident \" from \" p:term : command =>\n" ++
    "  `(section\n    theorem $n : True := $p\n    theorem $m : True := $p\n  end)\n" ++
    s!"pair first second from {bad}\n"
  let (output, okay, count) ← run shared [("names", toJson #["first"])]
  unless output == shared && !okay && count == 0 do
    throw <| IO.userError s!"the repair changed a shared macro argument: {output}"

  let changing := "import Init\npartial def containsExact : Lean.Syntax → Bool\n" ++
    "  | .atom _ \"exact\" => true\n  | .node _ _ children => children.any containsExact\n  | _ => false\n" ++
    "macro \"changes \" n:ident \" from \" p:term : command => do\n" ++
    "  if containsExact p.raw then\n    `(theorem $n : True := $p)\n" ++
    "  else\n    `(theorem $n : True ∧ True := ⟨trivial, trivial⟩)\n" ++
    s!"changes chosen from {bad}\n"
  let (output, okay, count) ← run changing []
  unless output == changing && !okay && count == 0 do
    throw <| IO.userError s!"the repair changed a generated theorem's statement: {output}"

def simplifyGeneratedProofs (env : Environment) : IO Unit := do
  let base := repairBase env
  let run (content : String) (pass : String) (selection : List (String × Json)) := do
    let r ← runProofTool simplifyTheorems base content (("simplifications", toJson #[pass]) :: selection)
    let output ← IO.ofExcept (r.getObjValAs? String "content")
    return (output, ← passCount r "simplification_stats" pass)
  let header := "import Init\nnamespace MacroSimplify\n" ++
    "macro \"proof_for \" n:ident \" from \" p:term : command =>\n" ++
    "  `(theorem $n : True := $p)\n"
  let first := "proof_for first from by\n  have spare : True := True.intro\n  exact True.intro\n"
  let second := "proof_for second from by\n  have unused : True := trivial\n  exact True.intro\n"
  let source := header ++ first ++ second ++ "end MacroSimplify\n"
  let simplifyFirst := first.replace "  have spare : True := True.intro\n" ""
  let simplifySecond := second.replace "  have unused : True := trivial\n" ""
  let consumer := "example : True ∧ True := ⟨MacroSimplify.first, MacroSimplify.second⟩\n"
  for (selection, expected, count) in [
      ([], header ++ simplifyFirst ++ simplifySecond, 2),
      ([("names", toJson #["MacroSimplify.second"])], header ++ first ++ simplifySecond, 1),
      ([("indices", toJson #[(-1 : Int)])], header ++ first ++ simplifySecond, 1)] do
    let (output, actual) ← run source "remove_unused_haves" selection
    let (again, repeated) ← run output "remove_unused_haves" selection
    unless output == expected ++ "end MacroSimplify\n" && actual == count && output == again && repeated == 0 &&
        !(← process base {} (output ++ consumer)).hasErrors do
      throw <| IO.userError s!"generated simplification missed its selection or changed a sibling: {output}"

  let pair := "import Init\nmacro \"pair \" n:ident m:ident \" from \" p:term \" and \" q:term : command =>\n" ++
    "  `(section\n    theorem $n : True := $p\n    theorem $m : True := $q\n  end)\n"
  let left := "(by skip; exact True.intro)"
  let right := "(by skip; trivial)"
  let source := pair ++ s!"pair first second from {left} and {right}\n"
  let (output, count) ← run source "remove_unused_tactics" [("indices", toJson #[(-1 : Int)])]
  unless output == pair ++ s!"pair first second from {left} and (by trivial)\n" && count == 1 &&
      !(← process base {} (output ++ "example : True ∧ True := ⟨first, second⟩\n")).hasErrors do
    throw <| IO.userError s!"generated simplification did not distinguish two arguments: {output}"

  let shared := "import Init\nmacro \"pair \" n:ident m:ident \" from \" p:term : command =>\n" ++
    "  `(section\n    theorem $n : True := $p\n    theorem $m : True := $p\n  end)\n"
  let source := shared ++ s!"pair first second from {left}\n"
  let (output, count) ← run source "remove_unused_tactics" [("names", toJson #["first"])]
  unless output == source && count == 0 && !(← process base {} output).hasErrors do
    throw <| IO.userError s!"generated simplification changed a shared argument: {output}"

  let sensitive := "import Init\npartial def containsHave : Lean.Syntax → Bool\n" ++
    "  | .atom _ \"have\" => true\n  | .node _ _ children => children.any containsHave\n  | _ => false\n" ++
    "macro \"context_proof \" n:ident m:ident \" from \" p:term : command => do\n" ++
    "  if containsHave p.raw then\n" ++
    "    `(theorem $n : True := $p)\n  else\n" ++
    "    `(section\n      theorem $n : True := $p\n      theorem $m : True := trivial\n    end)\n" ++
    "context_proof answer extra from (by have spare : True := trivial; exact True.intro)\n"
  let (output, count) ← run sensitive "remove_unused_haves" []
  let checked ← process base {} output
  unless output == sensitive && count == 0 && !checked.hasErrors && !checked.state.env.contains `extra do
    throw <| IO.userError s!"a simplification changed the declarations emitted by a macro: {output}\n{(← checked.leanMessages).errors}"

def simplifyLinterHintTrivia (env : Environment) : IO Unit := do
  unless (← getOptionDecls).contains `linter.unusedSimpArgs do return
  let base := repairBase env
  let header := "import Init\nset_option linter.unusedSimpArgs true\nnamespace Ω\n" ++
    "theorem arithmetic (n m : Nat) : (n + 0, 0 + m) = (n, m) := by\n  "
  let footer := "\nend Ω\n"
  let reader := "example : (2 + 0, 0 + 3) = (2, 3) := Ω.arithmetic 2 3\n"
  let simplify (src : String) := runProofTool simplifyTheorems base src
    [("simplifications", toJson #["apply_linter_hints"])]
  for (tactic, expected) in [
      ("simp only [Nat.mul_one /- α, /- nested -/ -/, Nat.add_zero, Nat.zero_add]",
        "simp only [ /- α, /- nested -/ -/ Nat.add_zero, Nat.zero_add]"),
      ("simp only [Nat.add_zero, Nat.mul_one -- β, stays\n    , Nat.zero_add]",
        "simp only [Nat.add_zero,  -- β, stays\n     Nat.zero_add]"),
      ("simp only [Nat.add_zero, Nat.zero_add, /- γ -/ Nat.mul_one]",
        "simp only [Nat.add_zero, Nat.zero_add /- γ -/ ]"),
      ("simp [Nat.mul_one /- δ -/]", "simp [ /- δ -/]")] do
    let result ← simplify (header ++ tactic ++ footer)
    let text ← IO.ofExcept (result.getObjValAs? String "content")
    let count ← passCount result "simplification_stats" "apply_linter_hints"
    unless text == header ++ expected ++ footer && count == 1 do
      throw <| IO.userError s!"the simp hint lost trivia or missed its target: {result}"
    let compiled ← process base {} (text ++ reader)
    unless !compiled.hasErrors do
      throw <| IO.userError s!"the simplified proof did not compile: {(← compiled.leanMessages).errors}"
    let repeated ← simplify text
    unless (← IO.ofExcept (repeated.getObjValAs? String "content")) == text &&
        (← passCount repeated "simplification_stats" "apply_linter_hints") == 0 do
      throw <| IO.userError "simp argument simplification was not idempotent"

def kernelTacticRepairs (env : Environment) : IO Unit := do
  let base := repairBase env
  let pass := "replace_unsafe_tactics"
  let repair (source : String) (names : Array String) :=
    runProofTool repairProofs base source [("repairs", toJson #[pass]), ("names", toJson names)]
  let unavailable := "opaque locked : Nat := 4\n" ++
    "theorem requiresEvaluation : locked = 4 := by native_decide\n"
  let source := "import Init\nnamespace Ω\n" ++ unavailable ++
    "macro \"claim \" name:ident \" from \" proof:term : command =>\n" ++
    "  `(theorem $name : 2 + 2 = 4 := $proof)\n" ++
    "claim reducible from (by native_decide)\nend Ω\n"
  let expected := source.replace "claim reducible from (by native_decide)" "claim reducible from (by decide +kernel)"
  let result ← repair source #["Ω.requiresEvaluation", "Ω.reducible"]
  let diagnostic := "replace_unsafe_tactics: native_decide at line 4 in 'Ω.requiresEvaluation' could not be replaced by decide +kernel"
  let messages ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
  let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
  unless (← IO.ofExcept (result.getObjValAs? String "content")) == expected &&
      !(← IO.ofExcept (result.getObjValAs? Bool "okay")) &&
      (← passCount result "repair_stats" pass) == 1 && messages.errors == #[diagnostic] && lean.errors.isEmpty do
    throw <| IO.userError s!"a refused kernel replacement changed the proof or prevented a later repair: {result}"
  let repairedProof := expected.replace unavailable ""
  let verified ← runProofTool verifyProof base (repairedProof ++ "example : 2 + 2 = 4 := Ω.reducible\n")
    [("formal_statement", toJson "import Init\nnamespace Ω\ntheorem reducible : 2 + 2 = 4 := sorry\nend Ω\n")]
  unless (← IO.ofExcept (verified.getObjValAs? Bool "okay")) do
    throw <| IO.userError s!"the rewritten theorem failed kernel verification: {verified}"

  let shared := "import Init\nmacro \"pair \" left:ident right:ident \" from \" proof:term : command =>\n" ++
    "  `(section\n    theorem $left : 2 + 2 = 4 := $proof\n    theorem $right : 2 + 2 = 4 := $proof\n  end)\n" ++
    "pair chosen neighbor from (by native_decide)\n"
  let result ← repair shared #["chosen"]
  let messages ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
  unless (← IO.ofExcept (result.getObjValAs? String "content")) == shared &&
      !(← IO.ofExcept (result.getObjValAs? Bool "okay")) && (← passCount result "repair_stats" pass) == 0 &&
      messages.errors.size == 1 && hasText messages.errors[0]! "'chosen' could not be replaced" do
    throw <| IO.userError s!"changed a proof shared with an unselected declaration: {result}"
  let repaired ← repair shared #["chosen", "neighbor"]
  unless (← IO.ofExcept (repaired.getObjValAs? String "content")) == shared.replace "native_decide" "decide +kernel" &&
      (← IO.ofExcept (repaired.getObjValAs? Bool "okay")) && (← passCount repaired "repair_stats" pass) == 1 do
    throw <| IO.userError s!"the jointly selected proof should be repaired exactly once: {repaired}"

  let sensitive := "import Init\npartial def usesNative : Lean.Syntax → Bool\n" ++
    "  | .node _ kind children => kind.toString.endsWith \"nativeDecide\" || children.any usesNative\n" ++
    "  | _ => false\nmacro \"vary \" name:ident \" from \" proof:term : command => do\n" ++
    "  if usesNative proof.raw then\n    `(theorem $name : 2 + 2 = 4 := $proof)\n" ++
    "  else\n    `(theorem $name : 1 + 1 = 2 := $proof)\nvary claim from (by native_decide)\n"
  let alternative := sensitive.replace "(by native_decide)" "(by decide +kernel)"
  unless !(← process base {} alternative).hasErrors do
    throw <| IO.userError "the changed statement must still compile"
  let guarded ← repair sensitive #["claim"]
  unless (← IO.ofExcept (guarded.getObjValAs? String "content")) == sensitive &&
      !(← IO.ofExcept (guarded.getObjValAs? Bool "okay")) && (← passCount guarded "repair_stats" pass) == 0 do
    throw <| IO.userError s!"a kernel tactic repair changed the emitted statement: {guarded}"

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
