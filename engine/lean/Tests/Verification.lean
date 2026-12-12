import EurekaEngine.Verify

open Lean EurekaEngine

namespace Tests

def verification (env : Environment) : IO Unit := do
  let t := mkConst ``True
  let f := mkConst ``False
  let notTrue := mkNot t
  let implication := Expr.forallE .anonymous t f .default
  for (label, lhs, rhs, defEq, expected) in [
      ("identical statements", t, t, false, true),
      ("different statements", t, f, true, false),
      ("strict comparison", notTrue, implication, false, false),
      ("unfold Not", notTrue, implication, true, true),
      ("unbound variable", .bvar 0, f, true, false)] do
    let actual ← typesMatch env {} defEq #[] lhs rhs
    unless actual == expected do throw <| IO.userError s!"{label}: got {actual}"

  let answer := mkApp (mkConst ``Nat.pred) (mkNatLit 1)
  let zero := mkNatLit 0
  unless ← typesMatch env {} true #[] answer zero do
    throw <| IO.userError "the concrete predecessor should reduce"
  if ← typesMatch env {} true #[``Nat.pred] answer zero then
    throw <| IO.userError "an answer left open in the statement must stay opaque"

  let statement := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) answer zero
  let neg ← negatedType env {} #[`nonexistentAnswer, ``Nat.succ, ``Nat.pred] statement
  let .forallE name binder body _ := neg | throw <| IO.userError "expected a quantified answer"
  let abstractAnswer := mkApp (.bvar 0) (mkNatLit 1)
  let expected := mkNot (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) abstractAnswer zero)
  let some predInfo := env.find? ``Nat.pred | throw <| IO.userError "missing Nat.pred"
  unless name == ``Nat.pred && binder == predInfo.type &&
      body == expected && !neg.hasLooseBVars do
    throw <| IO.userError s!"unexpected quantified negation: {neg}"
  unless (← negatedType env {} #[``Nat.pred] t) == notTrue do
    throw <| IO.userError "unused answers introduced a quantifier"

/-- Compare real kernel declarations under the same public name, as in two source revisions.
The comparison reads the declaration metadata and its environment; it needs no source text. -/
private def required (env : Environment) (name : Name) (kind : String) : IO Required := do
  let some info := env.find? name | throw <| IO.userError s!"fixture declaration missing: {name}"
  let cmd : CmdInfo := {
    index := 0, stx := .missing, elabStx := .missing, startPos := 0, endPos := 0
    currNamespace := .anonymous, openDecls := [], messages := #[], trees := #[]
    wallMs := 0, heartbeats := 0, envBefore := env, envAfter := env, newConsts := #[name] }
  let syn := { (default : SynDecl) with kind, isTheorem := kind == "theorem" }
  let decl : Decl := { syn, cmd, name? := some name, userName := `Demo.item, env }
  return { decl, name, info, sorriedDef := false }

def compareDeclarations (env : Environment) : IO Unit := do
  let add ← required env ``Nat.add "def"
  let mul ← required env ``Nat.mul "def"
  let poly ← required env ``id "def"
  let bool ← required env ``Bool "inductive"
  let nat ← required env ``Nat "inductive"
  let placeholder := { add with sorriedDef := true }
  let check (label : String) (formal : Required) (candidate : Option Required)
      (error? : Option String) (negate := false) := do
    let actual ← compareDecl env {} true #[] formal candidate negate
    match error? with
    | none => unless actual.isEmpty do throw <| IO.userError s!"{label}: {actual}"
    | some expected =>
      unless actual.size == 1 && (actual[0]?.getD "").startsWith expected do
        throw <| IO.userError s!"{label}: expected {expected}, got {actual}"
  check "identical value" add (some add) none
  check "new implementation" add (some mul) (some "Definition 'Demo.item' does not match expected signature: expected value")
  check "open answer" placeholder (some mul) none
  check "negated open answer" placeholder (some mul) none true
  check "omitted open answer in a disproof" placeholder none none true
  check "omitted open answer in a proof" placeholder none (some "Missing required declaration 'Demo.item'")
  check "fixed definition in a disproof" add (some add) none true
  check "missing" add none (some "Missing required declaration 'Demo.item'")
  check "changed kind" add (some nat) (some "Kind mismatch for 'Demo.item': candidate has inductive but expected def")
  check "universe arity" add (some poly) (some "Definition 'Demo.item' does not match expected signature: universe parameters differ")
  check "unchanged constructors" bool (some bool) none
  check "different constructors" bool (some nat) (some "Definition 'Demo.item' does not match expected signature: constructors differ")

private def verifySources (env : Environment) (formal candidate : String)
    (options : List (String × Json) := []) : IO Json := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let args := Json.mkObj ([("formal_statement", toJson formal), ("content", toJson candidate)] ++ options)
  match ← (verifyProof base args none).run with
  | .ok result => return result
  | .error e => throw <| IO.userError s!"verify_proof failed: {e.toJson}"

private def expectVerdict (result : Json) (okay : Bool) (failed : Array String) : IO Unit := do
  unless (← IO.ofExcept (result.getObjValAs? Bool "okay")) == okay &&
      (← IO.ofExcept (result.getObjValAs? (Array String) "failed_declarations")) == failed do
    throw <| IO.userError s!"expected {okay}, {failed}; got {result}"

def verifyComparisonCancellation (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let p ← process base {} "import Init\ntheorem claim : True := trivial\n"
  let decls ← collectElaboratedDecls p
  let #[claim] ← requiredDecls p decls | throw <| IO.userError "missing verification fixture"
  let compare (pairs : Array (Required × Option Required)) (token : Option IO.CancelToken) :=
    tryLeanIO 0.125 <| verifyAgainst p pairs decls {} true #[] #[] (fun req _ => req.name) false
      (cancelTk? := token)
  let token ← IO.CancelToken.new
  token.set
  for pairs in [#[], #[(claim, some claim)]] do
    let .error (.runtime "lean worker timeout after 0.125s" (some "LeanTimeout")) ←
      (compare pairs (some token)).run
      | throw <| IO.userError "an expired comparison returned a proof verdict"
  let .ok result ← (compare #[(claim, some claim)] none).run
    | throw <| IO.userError "could not retry the cancelled comparison"
  unless result.okay && result.failed.isEmpty do
    throw <| IO.userError "cancellation affected the next comparison"

def declarationAuditCancellation (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let source := "axiom assumption : True\ntheorem first : True := assumption\ntheorem second : True := first\n"
  let p ← process base {} source
  let decls ← collectElaboratedDecls p
  let token ← IO.CancelToken.new
  token.set
  let expectTimeout (action : IO Unit) := do
    let .error (.runtime "lean worker timeout after 0.125s" (some "LeanTimeout")) ←
      (tryLeanIO 0.125 action).run
      | throw <| IO.userError "an expired axiom audit returned a result"
  expectTimeout (discard <| reportDecls p decls (cancelTk? := some token))
  expectTimeout (discard <| reportDecls p #[] (cancelTk? := some token))
  expectTimeout (discard <| auditAxioms p.state.env p.state.env `second #[] (some token))
  let active ← IO.CancelToken.new
  let expected := collectAxiomsExcept p.state.env `second #[]
  let axioms ← auditAxioms p.state.env p.state.env `second #[] (some active)
  let reports ← reportDecls p decls (cancelTk? := some active)
  let failed := reports.filter (·.failed) |>.map (·.decl.userName)
  unless axioms == expected && axioms == #[`assumption] && failed == #[`first, `second] do
    throw <| IO.userError s!"the retry changed the axiom audit: {axioms}, {failed}"

def declarationAuditOrder (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let source := "axiom number : Nat\naxiom typed : number = number\naxiom seed : True\n" ++
    "theorem first : True ∧ number = number := ⟨seed, typed⟩\n" ++
    "theorem both : (number = number) ∧ (True ∧ number = number) := ⟨typed, first⟩\n" ++
    "theorem pending : True := sorry\ntheorem dependent : True := pending\n" ++
    "inductive Recursive where\n  | wrap : Recursive → number = number → Recursive\n  | base : Recursive\n" ++
    "theorem recursive : Nonempty Recursive := ⟨Recursive.base⟩\n" ++
    "theorem afterRecursive : Nonempty Recursive := recursive\n"
  let p ← process base {} source
  let decls ← collectElaboratedDecls p
  unless !p.hasErrors && decls.size == 10 do
    throw <| IO.userError "invalid audit fixture"
  for permitted in [#[], #[`first, `pending]] do
    let reports ← reportDecls p decls #[] permitted
    for r in reports do
      let some n := r.decl.name? | throw <| IO.userError "missing declaration name"
      let axioms := if permitted.contains n then #[] else collectAxiomsExcept r.decl.env n permitted
      let badAxioms := (disallowedAxioms axioms #[] #[]).filter fun a => a != n && a != ``sorryAx
      unless !r.hasErrors && !r.isUnsafe && r.badAxioms == badAxioms &&
          r.usesSorry == axioms.contains ``sorryAx do
        throw <| IO.userError s!"{n}: expected {axioms}, got {r.badAxioms} and usesSorry={r.usesSorry}"
    let some both := reports.find? (·.decl.userName == `both)
      | throw <| IO.userError "missing diamond dependency"
    let some recursive := reports.find? (·.decl.userName == `afterRecursive)
      | throw <| IO.userError "missing recursive dependency"
    let some dependent := reports.find? (·.decl.userName == `dependent)
      | throw <| IO.userError "missing incomplete dependency"
    unless both.badAxioms.contains `typed && both.badAxioms.contains `number &&
        both.badAxioms.contains `seed == permitted.isEmpty &&
        recursive.badAxioms == #[`number] && dependent.usesSorry == permitted.isEmpty do
      throw <| IO.userError "audit lost a dependency or crossed a permitted proof"

def declarationAuditSnapshots (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let source := "axiom premise : True\ntheorem reused : True := "
  let clean ← process base {} (source ++ "trivial\n")
  let tainted ← process base {} (source ++ "premise\ntheorem after : True := reused\n")
  let cleanDecls ← collectElaboratedDecls clean
  let taintedDecls ← collectElaboratedDecls tainted
  let #[_, previous] := cleanDecls | throw <| IO.userError "missing clean revision"
  let #[_, changed, after] := taintedDecls | throw <| IO.userError "missing tainted revision"
  let #[one, two, three] ← reportDecls tainted #[previous, after, changed]
    | throw <| IO.userError "missing revision reports"
  unless !clean.hasErrors && !tainted.hasErrors && one.badAxioms.isEmpty &&
      two.badAxioms == #[`premise] && three.badAxioms == #[`premise] do
    throw <| IO.userError "the audit reused a summary from a different environment snapshot"

def verifyGeneratedDeclarations (env : Environment) : IO Unit := do
  let header := "macro (name := active_claim_macro) \"claim \" n:ident \" : \" t:term \" := \" p:term : command =>\n" ++
    "  `(command| theorem $n : $t := $p)\n"
  let formal := header ++ "namespace Tasks\nclaim Trial.result : True := sorry\nend Tasks\n"
  let complete := "theorem Tasks.Trial.result : True := trivial\n"
  for (candidate, accepted, errors) in [
      (complete, true, #[]),
      (formal.replace "sorry" "trivial", true, #[]),
      ("theorem unrelated : True := trivial\n", false, #["Missing required declaration 'Tasks.Trial.result'"]),
      (formal, false, #["Declaration 'Tasks.Trial.result' is incomplete (uses 'sorry' or has errors)"]),
      (complete.replace "theorem" "private theorem", false,
        #["Visibility mismatch for 'Tasks.Trial.result': candidate declaration is private but expected public"])] do
    let result ← verifySources env formal candidate
    expectVerdict result accepted (if accepted then #[] else #["Tasks.Trial.result"])
    let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    let tool ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
    unless lean.errors.isEmpty && tool.errors == errors do
      throw <| IO.userError s!"unexpected verification of a generated theorem: {result}"
  let pair := "open Lean\nmacro \"declare \" answer:ident claim:ident : command => do\n" ++
    "  let defn ← `(command| def $answer : Nat := sorry)\n" ++
    "  let thm ← `(command| theorem $claim : $answer = $answer := sorry)\n" ++
    "  return ⟨mkNullNode #[defn, thm]⟩\nnamespace Tasks\ndeclare value result\nend Tasks\n"
  let completed ← verifySources env pair
    "namespace Tasks\ndef value : Nat := 7\ntheorem result : value = value := rfl\nend Tasks\n"
  expectVerdict completed true #[]
  let manifest ← IO.ofExcept (completed.getObjVal? "_formal_declarations")
  unless manifest == Json.mkObj [("theorems", toJson #["Tasks.result"]), ("definitions", toJson #["Tasks.value"])] do
    throw <| IO.userError s!"missing generated obligations in the Comparator input: {manifest}"
  let mixed := "open Lean\nmacro \"setupProof \" n:ident : command => do\n" ++
    "  let token ← `(command| syntax \"demoProofWord\" : term)\n" ++
    "  let proof ← `(command| theorem $n : True := trivial)\n" ++
    "  return ⟨mkNullNode #[token, proof]⟩\nsetupProof present\n"
  expectVerdict (← verifySources env mixed "theorem present : True := trivial\n") true #[]
  expectVerdict (← verifySources env mixed "#check True\n") false #["present"]
  let refuted ← verifySources env (header ++ "claim refutable : False := sorry\n")
    "theorem refutable : ¬ False := id\n" [("verify_negation", toJson true)]
  expectVerdict refuted false #["refutable"]
  expectVerdict (← IO.ofExcept (refuted.getObjVal? "negation")) true #[]

def verifyStableGeneratedDiagnostics (env : Environment) : IO Unit := do
  let source := r#"namespace VerifyFixture
macro "emitHidden " proof:term : command =>
  `(theorem hidden : True := $proof)
theorem hidden : True := trivial
emitHidden (by sorry)
emitHidden (by sorry)
end VerifyFixture
"#
  let names := #["VerifyFixture.hidden._generated_1", "VerifyFixture.hidden._generated_2"]
  let incomplete ← verifySources env source source
  expectVerdict incomplete false names
  let incompleteMessages ← IO.ofExcept (incomplete.getObjValAs? Msgs "tool_messages")
  unless incompleteMessages.errors == names.map (fun name =>
      s!"Declaration '{name}' is incomplete (uses 'sorry' or has errors)") do
    throw <| IO.userError s!"incomplete proofs did not use their public names: {incomplete}"
  let manifest ← IO.ofExcept (incomplete.getObjVal? "_formal_declarations")
  let kernelNames ← IO.ofExcept (manifest.getObjValAs? (Array String) "theorems")
  let macroScoped ← IO.ofExcept (manifest.getObjValAs? Bool "macro_scoped")
  unless macroScoped && kernelNames.size == 3 && kernelNames[0]? == some "VerifyFixture.hidden" &&
      (kernelNames.extract 1 3).all (·.startsWith "VerifyFixture.hidden._@.") do
    throw <| IO.userError s!"verification lost the Comparator's kernel names: {manifest}"

  let written := "theorem VerifyFixture.hidden : True := trivial\n"
  let missing ← verifySources env source written [("verify_negation", toJson true)]
  expectVerdict missing false names
  let missingMessages ← IO.ofExcept (missing.getObjValAs? Msgs "tool_messages")
  unless missingMessages.errors == names.map (fun name => s!"Missing required declaration '{name}'") do
    throw <| IO.userError s!"missing proofs did not use their public names: {missing}"
  let negation ← IO.ofExcept (missing.getObjVal? "negation")
  expectVerdict negation false (#["VerifyFixture.hidden"] ++ names)

  let permitted ← verifySources env written source [("permitted_sorries", toJson #[names[0]!])]
  expectVerdict permitted false #["VerifyFixture.hidden._generated_2"]
  let complete := source.replace "(by sorry)" "trivial"
  expectVerdict (← verifySources env complete complete) true #[]

def verifyRepairedHygienicProofs (env : Environment) : IO Unit := do
  let header := r#"namespace GeneratedRepair
macro "emitHidden " proof:term : command =>
  `(theorem hidden : True := $proof)
"#
  let footer := "end GeneratedRepair\n"
  let formal := header ++ "emitHidden (by sorry)\nemitHidden (by sorry)\n" ++ footer
  let completed := header ++ "emitHidden True.intro\nemitHidden (by trivial)\n" ++ footer
  expectVerdict (← verifySources env formal completed) true #[]

  let previouslyCompleted := header ++ "emitHidden (by sorry)\nemitHidden True.intro\n" ++ footer
  let repeatedProof := header ++ "emitHidden True.intro\nemitHidden True.intro\n" ++ footer
  expectVerdict (← verifySources env previouslyCompleted repeatedProof) true #[]

  let partlyRepaired := header ++ "emitHidden True.intro\nemitHidden (by sorry)\n" ++ footer
  let pending ← verifySources env formal partlyRepaired
  expectVerdict pending false #["GeneratedRepair.hidden._generated_1"]
  let pendingMessages ← IO.ofExcept (pending.getObjValAs? Msgs "tool_messages")
  unless pendingMessages.errors ==
      #["Declaration 'GeneratedRepair.hidden._generated_1' is incomplete (uses 'sorry' or has errors)"] do
    throw <| IO.userError s!"the remaining proof was not matched to its original invocation: {pending}"

  let missing := header ++ "emitHidden True.intro\n" ++ footer
  let rejected ← verifySources env formal missing
  unless !(← IO.ofExcept (rejected.getObjValAs? Bool "okay")) &&
      (← IO.ofExcept (rejected.getObjValAs? Msgs "tool_messages")).errors.any
        (·.startsWith "Missing required declaration 'GeneratedRepair.hidden") do
    throw <| IO.userError s!"one invocation supplied two obligations: {rejected}"

  let changed := header.replace "theorem hidden : True" "theorem hidden : (0 : Nat) = 0" ++
    "emitHidden rfl\nemitHidden (by rfl)\n" ++ footer
  let rejected ← verifySources env formal changed
  let errors ← IO.ofExcept (rejected.getObjValAs? Msgs "tool_messages")
  expectVerdict rejected false #["GeneratedRepair.hidden", "GeneratedRepair.hidden._generated_1"]
  unless errors.errors.size == 2 && errors.errors.all (fun error =>
      (error.splitOn "does not match expected signature").length == 2) do
    throw <| IO.userError s!"the repaired invocations changed their theorem signatures: {rejected}"

def verifyRepairedHygienicValues (env : Environment) : IO Unit := do
  for kind in ["def", "opaque"] do
    let header := "namespace GeneratedAnswer\nmacro \"emitAnswer \" value:term : command =>\n" ++
      "  `(" ++ kind ++ " hidden : Nat := $value)\n"
    let source (first second : String) :=
      header ++ "emitAnswer " ++ first ++ "\nemitAnswer " ++ second ++ "\nend GeneratedAnswer\n"
    let formal := source "(by sorry)" "(by sorry)"
    let filled := source "0" "(by exact 1)"
    expectVerdict (← verifySources env formal filled) true #[]

    let pendingName := "GeneratedAnswer.hidden._generated_1"
    let pending ← verifySources env formal (source "0" "(by sorry)")
    expectVerdict pending false #[pendingName]
    let pendingMessages ← IO.ofExcept (pending.getObjValAs? Msgs "tool_messages")
    unless pendingMessages.errors ==
        #[s!"Declaration '{pendingName}' is incomplete (uses 'sorry' or has errors)"] do
      throw <| IO.userError s!"the remaining {kind} answer was not matched: {pending}"

    let omitted ← verifySources env formal (header ++ "emitAnswer 0\nend GeneratedAnswer\n")
    let omittedMessages ← IO.ofExcept (omitted.getObjValAs? Msgs "tool_messages")
    unless !(← IO.ofExcept (omitted.getObjValAs? Bool "okay")) &&
        omittedMessages.errors.any (·.startsWith "Missing required declaration 'GeneratedAnswer.hidden") do
      throw <| IO.userError s!"one {kind} invocation satisfied two obligations: {omitted}"

    let changed ← verifySources env (source "(by sorry)" "(by exact 1)") (source "0" "2")
    let changedMessages ← IO.ofExcept (changed.getObjValAs? Msgs "tool_messages")
    unless !(← IO.ofExcept (changed.getObjValAs? Bool "okay")) &&
        changedMessages.errors.size == 1 && (changedMessages.errors[0]!.splitOn "expected value").length == 2 do
      throw <| IO.userError s!"the fixed {kind} value was not compared: {changed}"

    let changedType ← verifySources env formal (filled.replace "hidden : Nat" "hidden : Int")
    let typeMessages ← IO.ofExcept (changedType.getObjValAs? Msgs "tool_messages")
    expectVerdict changedType false #["GeneratedAnswer.hidden", pendingName]
    unless typeMessages.errors.size == 2 && typeMessages.errors.all (fun error =>
        (error.splitOn "does not match expected signature").length == 2) do
      throw <| IO.userError s!"the generated {kind} changed its signature: {changedType}"

def verifyGeneratedInvocationGroups (env : Environment) : IO Unit := do
  let header := r#"namespace Groups
macro "answer " label:ident " withValue " value:term : command =>
  `(opaque hidden : Nat := $value)
"#
  let source (body : String) := header ++ body ++ "end Groups\n"
  -- Lean gives α and «α» the same identifier value. Their invocation syntax still differs.
  let formal := source ("answer α withValue (by sorry)\nanswer «α» withValue (by exact 4)\n" ++
    "answer α withValue (by exact 8)\n")
  let first := "answer «α» withValue 4\n"
  let good := first ++ "answer α    withValue 1\nanswer α withValue 8\n"
  let missing := #["Groups.hidden", "Groups.hidden._generated_2"]
  for (body, failed, expected) in [
      (good, #[], #[]),
      (first ++ "answer α withValue 8\nanswer α withValue 1\n",
        #["Groups.hidden._generated_2"],
        #["Definition 'Groups.hidden._generated_2' does not match expected signature: " ++
          "expected value 8, got 1"]),
      (first ++ "answer α withValue 1\n", missing,
        missing.map fun name => s!"Missing required declaration '{name}'"),
      (first ++ "answer α withValue 1\nanswer γ withValue 8\n", missing,
        missing.map fun name => s!"Missing required declaration '{name}'"),
      (first ++ "answer α withValue (by sorry)\nanswer α withValue 8\n",
        #["Groups.hidden._generated_1"],
        #["Declaration 'Groups.hidden._generated_1' is incomplete (uses 'sorry' or has errors)"]
      )] do
    let result ← verifySources env formal (source body)
    expectVerdict result failed.isEmpty failed
    let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    let tool ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
    unless lean.errors.isEmpty && tool.errors == expected do
      throw <| IO.userError s!"unexpected generated invocation matching: {result}"

  let keys := List.range 48
  let formal := source <| String.join (keys.map fun n =>
    s!"answer key{n} withValue (by exact {n})\n")
  let reordered := source <| String.join (keys.reverse.map fun n =>
    s!"answer key{n} withValue {n}\n")
  expectVerdict (← verifySources env formal reordered) true #[]

def verifyHygienicDeclarations (env : Environment) : IO Unit := do
  let statement := r#"open Lean
macro "emitClaim " claim:ident : command => do
  let value ← `(command| def witness : Nat := 2)
  let copied ← `(command| def copiedWitness : Nat := witness)
  let helper ← `(command| theorem helperProof : witness = 2 := by sorry)
  let result ← `(command| theorem $claim : copiedWitness = 2 := by sorry)
  return ⟨mkNullNode #[value, copied, helper, result]⟩
emitClaim answer
emitClaim separateAnswer
"#
  let candidate := (statement.replace "by sorry" "rfl")
    |>.replace "emitClaim answer" "emitClaim    answer"
    |>.replace "emitClaim separateAnswer" "emitClaim    separateAnswer"
  for useDefEq in [true, false] do
    let result ← verifySources env statement candidate [("use_def_eq", toJson useDefEq)]
    expectVerdict result true #[]
  let changed := candidate.replace "Nat := 2" "Nat := 3"
    |>.replace "witness = 2" "witness = 3"
    |>.replace "copiedWitness = 2" "copiedWitness = 3"
  let rejected ← verifySources env statement changed
  let lean ← IO.ofExcept (rejected.getObjValAs? Msgs "lean_messages")
  let tool ← IO.ofExcept (rejected.getObjValAs? Msgs "tool_messages")
  unless lean.errors.isEmpty && !(← IO.ofExcept (rejected.getObjValAs? Bool "okay")) &&
      tool.errors.any (fun error => (error.splitOn "expected value").length > 1) do
    throw <| IO.userError s!"expected comparison of the changed generated definition: {rejected}"
  let missing := candidate.replace "  let helper ← `(command| theorem helperProof : witness = 2 := rfl)\n" ""
    |>.replace "#[value, copied, helper, result]" "#[value, copied, result]"
  let rejected ← verifySources env statement missing
  let lean ← IO.ofExcept (rejected.getObjValAs? Msgs "lean_messages")
  let tool ← IO.ofExcept (rejected.getObjValAs? Msgs "tool_messages")
  unless lean.errors.isEmpty && !(← IO.ofExcept (rejected.getObjValAs? Bool "okay")) &&
      tool.errors.size == 2 && tool.errors.all (·.startsWith "Missing required declaration 'helperProof") do
    throw <| IO.userError s!"expected both removed generated proofs to be missing: {rejected}"
  let answerHoles := statement.replace "Nat := 2" "Nat := sorry"
  expectVerdict (← verifySources env answerHoles candidate) true #[]
  let specialized := candidate.replace "copiedWitness = 2" "(2 : Nat) = 2"
  let rejected ← verifySources env answerHoles specialized
  expectVerdict rejected false #["answer", "separateAnswer"]
  let lean ← IO.ofExcept (rejected.getObjValAs? Msgs "lean_messages")
  unless lean.errors.isEmpty do
    throw <| IO.userError s!"the specialized candidate did not compile: {rejected}"

def verifyHygienicTypes (env : Environment) : IO Unit := do
  let inductiveSource := r#"open Lean
macro "emitType " claim:ident : command => do
  let first := mkIdent `one
  let second := mkIdent `two
  let data ← `(command| inductive Witness where
    | $first:ident : Witness
    | $second:ident : Witness)
  let proof ← `(command| theorem $claim : (Witness.one : Witness) = Witness.one := by sorry)
  return ⟨mkNullNode #[data, proof]⟩
emitType answer
"#
  let structureSource := r#"open Lean
macro "emitType " claim:ident : command => do
  let field := mkIdent `number
  let data ← `(command| structure Witness where
    $field:ident : Nat)
  let proof ← `(command| theorem $claim (w : Witness) : Witness.number w = Witness.number w := by sorry)
  return ⟨mkNullNode #[data, proof]⟩
emitType answer
"#
  let comparison := [("use_def_eq", toJson false)]
  for (statement, original, revised, diagnostic) in [
      (inductiveSource, "mkIdent `two", "mkIdent `alternate", "constructors differ"),
      (structureSource, "$field:ident : Nat", "$field:ident : Int", "does not match expected signature")] do
    let candidate := (statement.replace "by sorry" "rfl").replace "emitType answer" "emitType    answer"
    expectVerdict (← verifySources env statement candidate comparison) true #[]
    let rejected ← verifySources env statement (candidate.replace original revised) comparison
    let lean ← IO.ofExcept (rejected.getObjValAs? Msgs "lean_messages")
    let tool ← IO.ofExcept (rejected.getObjValAs? Msgs "tool_messages")
    unless lean.errors.isEmpty && !(← IO.ofExcept (rejected.getObjValAs? Bool "okay")) &&
        tool.errors.any (fun error => (error.splitOn diagnostic).length > 1) do
      throw <| IO.userError s!"expected a mismatch in the changed generated type: {rejected}"

def verifyReorderedGeneratedTypes (env : Environment) : IO Unit := do
  let structureHeader := r#"open Lean
namespace Boxes
macro "emitBox " claim:ident " carrying " t:term " with " proof:term : command => do
  let t ← if claim.getId == `claim1 then `(term| Fin 2) else pure t
  let field := mkIdent `payload
  let data ← `(command| structure Box where
    $field:ident : $t)
  let claimDecl ← `(command| theorem $claim (x : Box) : Box.payload x = Box.payload x := $proof)
  return ⟨mkNullNode #[data, claimDecl]⟩
"#
  let inductiveHeader := structureHeader
    |>.replace "structure Box where\n    $field:ident : $t"
      "inductive Box where\n    | $field:ident : $t → Box"
    |>.replace "Box.payload x = Box.payload x" "x = x"
  let invocation (index : Nat) (proof : String) :=
    s!"emitBox claim{index} carrying (Fin {index + 1}) with {proof}\n"
  let keys := List.range 4
  let formal := String.join (keys.map (invocation · "(by sorry)")) ++ "end Boxes\n"
  let reordered := String.join (keys.reverse.map (invocation · "rfl")) ++ "end Boxes\n"
  let box := "Boxes.Box._generated_2"
  let comparison := [("use_def_eq", toJson false)]
  for (header, failed, constructor) in [
      (structureHeader, #[box, "Boxes.claim1"], box ++ ".mk"),
      (inductiveHeader, #[box], box ++ ".payload")] do
    expectVerdict (← verifySources env (header ++ formal) (header ++ reordered) comparison)
      true #[]
    let changed := header.replace "then `(term| Fin 2)" "then `(term| Fin 9)"
    let result ← verifySources env (header ++ formal) (changed ++ reordered) comparison
    expectVerdict result false failed
    let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    let tool ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
    let signatureStart := s!"Definition '{constructor}' does not match expected signature: " ++
      "expected type Fin 2 → "
    unless lean.errors.isEmpty && (tool.errors[0]?.any fun error =>
        error.startsWith signatureStart && (error.splitOn ", got Fin 9 → ").length == 2) do
      throw <| IO.userError s!"unexpected comparison of reordered generated types: {result}"

def verifyNumeralDiagnostics (env : Environment) : IO Unit := do
  let formal := "theorem answer : (1 : Int) - 2 = 0 := sorry"
  let candidate := "theorem answer : (1 : Nat) - 2 = 0 := rfl"
  let result ← verifySources env formal candidate
  expectVerdict result false #["answer"]
  let msgs ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
  let [message] := msgs.errors.toList | throw <| IO.userError s!"unexpected errors: {msgs.errors}"
  let [expected, actual] := message.splitOn ", got "
    | throw <| IO.userError s!"expected a type comparison: {message}"
  unless (expected.splitOn "Int").length > 1 && (actual.splitOn "Int").length == 1 do
    throw <| IO.userError s!"the signature diagnostic lost the integer type: {message}"

def verifyRepairedDefinition (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let broken := "def answer : Nat := if (by sorry) then 2 else sorry\n"
  let formal := "def answer : Nat := sorry\n"
  let consumer := "example : answer = 2 := rfl\n"
  let candidate := "def answer : Nat := 2\n" ++ consumer
  let args := Json.mkObj [("formal_statement", toJson broken), ("content", toJson candidate)]
  let .error (.user diagnostic) ← (verifyProof base args none).run
    | throw <| IO.userError "verification accepted an ill-typed formal statement"
  unless diagnostic.startsWith "formal_statement does not compile:" do
    throw <| IO.userError s!"unexpected statement diagnostic: {diagnostic}"
  expectVerdict (← verifySources env formal candidate) true #[]
  let rejected ← verifySources env formal ("def answer : Nat := 3\n" ++ consumer)
  let messages ← IO.ofExcept (rejected.getObjValAs? Msgs "lean_messages")
  if (← IO.ofExcept (rejected.getObjValAs? Bool "okay")) || messages.errors.isEmpty then
    throw <| IO.userError s!"verification missed the failing consumer: {rejected}"

def verifyOpaqueValues (env : Environment) : IO Unit := do
  let formal := "opaque amount : Nat := 2\nopaque first.{u} {α : Type u} (a b : α) : α := a"
  let unchanged := formal.replace ".{u}" ".{v}" |>.replace "Type u" "Type v"
  for (candidate, defEq, failed) in [
      (unchanged, false, #[]), (unchanged.replace ":= 2" ":= 1 + 1", true, #[]),
      (unchanged.replace ":= 2" ":= 1 + 1", false, #["amount"]),
      (unchanged.replace ":= a" ":= b", true, #["first"])] do
    expectVerdict (← verifySources env formal candidate [("use_def_eq", toJson defEq)]) failed.isEmpty failed
  let result ← verifySources env "opaque amount : Nat := 2" "opaque amount : Nat := 3"
  expectVerdict result false #["amount"]
  let msgs ← IO.ofExcept (result.getObjVal? "tool_messages")
  unless (← IO.ofExcept (msgs.getObjValAs? (Array String) "errors")) ==
      #["Definition 'amount' does not match expected signature: expected value 2, got 3"] do
    throw <| IO.userError s!"unexpected changed-value diagnostic: {msgs}"
  expectVerdict (← verifySources env "opaque amount : Nat := sorry" "opaque amount : Nat := 3") true #[]

def verifyAbstractAnswerDefinitions (env : Environment) : IO Unit := do
  let formal := "def answer : Nat := sorry\nabbrev via : Nat := answer\n" ++
    "def fixed : Nat := via\ntheorem claim : fixed = 0 := sorry\n"
  let candidate := formal.replace "Nat := sorry" "Nat := 0" |>.replace "0 := sorry" "0 := rfl"
  for (source, defEq, failed) in [
      (candidate, false, #[]),
      (candidate.replace "fixed : Nat := via" "fixed : Nat := answer", true, #[]),
      (candidate.replace "fixed : Nat := via" "fixed : Nat := answer", false, #["fixed"]),
      (candidate.replace "fixed : Nat := via" "fixed : Nat := 0", true, #["fixed"]),
      (candidate.replace "claim : fixed = 0" "claim : answer = 0", true, #[]),
      (candidate.replace "claim : fixed = 0" "claim : 0 = 0", true, #["claim"])] do
    let result ← verifySources env formal source [("use_def_eq", toJson defEq)]
    let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    unless lean.errors.isEmpty do throw <| IO.userError s!"the candidate did not elaborate: {lean.errors}"
    expectVerdict result failed.isEmpty failed

  let poly := "def answer.{u} (α : Type u) (a : α) : α := sorry\n" ++
    "theorem claim : answer Nat 0 = 0 ∧ answer Type Nat = Nat := sorry\n"
  let completed := poly.replace ".{u}" ".{v}" |>.replace "Type u" "Type v"
    |>.replace ": α := sorry" ": α := a" |>.replace "Nat := sorry" "Nat := ⟨rfl, rfl⟩"
  expectVerdict (← verifySources env poly completed) true #[]
  expectVerdict (← verifySources env poly (completed.replace "answer Nat 0" "0")) false #["claim"]
  expectVerdict (← verifySources env poly (completed.replace "answer Type Nat" "Nat")) false #["claim"]

def verifyAllowedProofs (env : Environment) : IO Unit := do
  let formal := "namespace Demo\naxiom assumption : False\ntheorem answer : False := sorry\nend Demo"
  let candidate := formal.replace ":= sorry" ":= assumption"
  expectVerdict (← verifySources env formal candidate) false #["Demo.answer"]
  expectVerdict (← verifySources env formal candidate [("allow_statement_axioms", toJson true)]) true #[]
  let pending := "namespace Demo\ntheorem pending : True := by sorry\ntheorem finished : True := pending\nend Demo"
  let permitted := pending.replace "by sorry" "by exact false"
  expectVerdict (← verifySources env pending permitted [("permitted_sorries", toJson #["Demo.pending"])]) true #[]
  let neg ← verifySources env "theorem claim : False := sorry" "theorem claim : ¬ False := id"
    [("verify_negation", toJson true)]
  expectVerdict neg false #["claim"]
  expectVerdict (← IO.ofExcept (neg.getObjVal? "negation")) true #[]

def verifyDeclarationVisibility (env : Environment) : IO Unit := do
  let statement := "namespace Proofs\ntheorem published : True := sorry\n" ++
    "def answer : Nat := sorry\nprivate theorem helper : True := sorry\nend Proofs\n"
  let solution := statement.replace "True := sorry" "True := True.intro"
    |>.replace "Nat := sorry" "Nat := 7"
  expectVerdict (← verifySources env statement solution) true #[]
  expectVerdict (← verifySources env statement (solution.replace "private theorem helper" "theorem helper"))
    true #[]
  let hidden := solution.replace "theorem published" "private theorem published"
    |>.replace "def answer" "private def answer"
  let result ← verifySources env statement hidden
  expectVerdict result false #["Proofs.published", "Proofs.answer"]
  let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
  let tool ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
  unless lean.errors.isEmpty && tool.errors == #[
      "Visibility mismatch for 'Proofs.published': candidate declaration is private but expected public",
      "Visibility mismatch for 'Proofs.answer': candidate declaration is private but expected public"] do
    throw <| IO.userError s!"unexpected visibility diagnostics: {result}"

def verifyModuleImports (env : Environment) : IO Unit := do
  let exported := if (Parser.runParserCategory env `command "public section").isOk then "public " else ""
  let header := s!"module\n{exported}import Init\n"
  let statement := header ++ s!"{exported}theorem swapped (x y : Nat) : x + y = y + x := "
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let base ← loadStrictHeaders base (({} : Options).setBool `experimental.module true) #[statement]
  let args := Json.mkObj [("formal_statement", toJson (statement ++ "sorry")),
    ("content", toJson (statement ++ "Nat.add_comm x y")), ("ignore_imports", toJson false)]
  let .ok result ← (verifyProof base args none).run
    | throw <| IO.userError "could not verify the proof with a public module import"
  expectVerdict result true #[]
  let classical := header ++ s!"{exported}theorem usesClassical (p : Prop) : True ∧ (p ∨ ¬ p) := " ++
    "⟨Classical.choice ⟨True.intro⟩, Classical.em p⟩\n"
  let p ← process base { ignoreImports := false } classical
  let decls ← collectDecls p
  let auditedImports? ← legacyAxiomImports? p
  let axioms := collectAxiomsExceptWithImports p.state.env (auditedImports?.getD p.state.env)
    `usesClassical #[]
  let reports ← reportDecls p decls
  unless !p.hasErrors && axioms.contains ``Classical.choice &&
      (axioms.filter (· == ``Classical.choice)).size == 1 &&
      (disallowedAxioms axioms #[] #[]).isEmpty && reports.size == 1 &&
      !reports.any DeclReport.failed do
    throw <| IO.userError s!"unexpected axioms for a classical module proof: {axioms}"
  unless (← reportDecls p #[]).isEmpty do
    throw <| IO.userError "empty selection returned declaration reports"
  let plain := classical.replace (header ++ exported) "import Init\n"
  let p ← process base {} plain
  let full := collectAxiomsExcept p.state.env `usesClassical #[]
  let stopped := collectAxiomsExcept p.state.env `usesClassical #[``Classical.choice, ``Classical.em]
  unless !p.hasErrors && full.contains ``Classical.choice && stopped.isEmpty do
    throw <| IO.userError s!"axiom traversal did not respect its stop set: {full}, {stopped}"

def verifyModuleAxiomPolicy (env : Environment) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let exported := if (Parser.runParserCategory env `command "public section").isOk then "public " else ""
    let dependency := s!"module\n{exported}import Init\nprivate axiom hiddenAssumption : False\n" ++
      s!"{exported}theorem first : False := hiddenAssumption\n" ++
      s!"{exported}theorem second : False := hiddenAssumption\n" ++
      s!"{exported}theorem unfinished : True := sorry\n"
    IO.FS.writeFile (dir / "AuditFixture.lean") dependency
    let compiler := (← Lean.findSysroot) / "bin" / "lean"
    let built ← IO.Process.output {
      cmd := compiler.toString, cwd := some dir
      args := #["-Dexperimental.module=true", "-o", "AuditFixture.olean", "AuditFixture.lean"] }
    unless built.exitCode == 0 do
      throw <| IO.userError s!"could not compile the axiom audit fixture: {built.stdout}{built.stderr}"
    let searchPath ← Lean.searchPathRef.get
    Lean.searchPathRef.set (dir :: searchPath)
    try
      let source := s!"module\n{exported}import AuditFixture\n" ++
        s!"{exported}theorem combined : False ∧ False := ⟨first, second⟩\n" ++
        s!"{exported}theorem pending : True := unfinished\n"
      let base : BaseEnv := {
        name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
      let base ← loadStrictHeaders base (({} : Options).setBool `experimental.module true) #[source]
      let p ← process base { ignoreImports := false } source
      let decls ← collectDecls p
      let #[combined, pending] ← reportDecls p decls
        | throw <| IO.userError "expected reports for both module theorems"
      let #[assumption] := combined.badAxioms
        | throw <| IO.userError s!"expected one shared imported axiom: {combined.badAxioms}"
      let allowed ← reportDecls p decls #[assumption.toString] #[`pending]
      unless !p.hasErrors && assumption.toString.endsWith ".hiddenAssumption" &&
          !combined.hasErrors && !combined.usesSorry && pending.usesSorry &&
          pending.badAxioms.isEmpty && allowed.size == 2 && !allowed.any DeclReport.failed do
        throw <| IO.userError "imported axioms, sorries or allowances were classified incorrectly"
    finally
      Lean.searchPathRef.set searchPath

def verifyQuantifiedNegations (env : Environment) : IO Unit := do
  let options := [("verify_negation", toJson true)]
  let formal := "def count : Nat := sorry\ndef unused : Unit := sorry\ndef flag : Bool := sorry\n" ++
    "theorem claim : (count, flag) ≠ (count, flag) := sorry"
  let candidates := [
    ("∀ (n : Nat) (b : Bool), ¬ ((n, b) ≠ (n, b))", "fun _ _ h => h rfl", true),
    ("∀ (b : Bool) (n : Nat), ¬ ((n, b) ≠ (n, b))", "fun _ _ h => h rfl", false),
    ("∀ (n : Nat), ¬ ((n, true) ≠ (n, true))", "fun _ h => h rfl", false)]
  for (statement, proof, valid) in candidates do
    let result ← verifySources env formal ("theorem claim : " ++ statement ++ " := " ++ proof) options
    let msgs ← IO.ofExcept (result.getObjVal? "lean_messages")
    unless (← IO.ofExcept (msgs.getObjValAs? (Array String) "errors")).isEmpty do
      throw <| IO.userError s!"candidate did not elaborate: {msgs}"
    expectVerdict result false #["count", "unused", "flag", "claim"]
    expectVerdict (← IO.ofExcept (result.getObjVal? "negation")) valid (if valid then #[] else #["claim"])
  for source in ["", "def witness : Nat := 0", "example : True := trivial"] do
    let result ← verifySources env source source options
    expectVerdict result true #[]
    let negation ← IO.ofExcept (result.getObjVal? "negation")
    expectVerdict negation false #[]
    let msgs ← IO.ofExcept (negation.getObjValAs? Msgs "tool_messages")
    unless msgs.errors == #["Cannot verify a negation without a named theorem in formal_statement"] do
      throw <| IO.userError s!"unexpected diagnostic for a statement without theorems: {msgs.errors}"

def verifyIndexedConstructors (env : Environment) : IO Unit := do
  let formal := "inductive Packet.{u} (α : Type u) : Nat → Type u where\n" ++
    "  | empty : Packet α 0\n  | wrap (value : α) : Packet α 1"
  for (candidate, useDefEq, okay) in [
      (formal.replace ".{u}" ".{v}" |>.replace "Type u" "Type v", false, true),
      (formal.replace "Packet α 1" "Packet α (Nat.succ 0)", true, true),
      (formal.replace "Packet α 1" "Packet α (Nat.succ 0)", false, false),
      (formal.replace "Packet α 1" "Packet α 2", true, false),
      (formal.replace "value : α" "value : Option α", true, false)] do
    let result ← verifySources env formal candidate [("use_def_eq", toJson useDefEq)]
    expectVerdict result okay (if okay then #[] else #["Packet"])
    let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    let tool ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
    unless lean.errors.isEmpty && (if okay then tool.errors.isEmpty else
        tool.errors.size == 1 && tool.errors[0]!.startsWith "Definition 'Packet.wrap' does not match expected signature: expected type") do
      throw <| IO.userError s!"missing constructor comparison for {candidate}: {result}"

def verifyStructureProjections (env : Environment) : IO Unit := do
  let point := "structure Point where\n  x : Nat\n  y : Nat"
  let hidden := point.replace "x : Nat" "private x : Nat"
  let counter := "class Counter where\n  count : Nat"
  let hierarchy := "structure Base where\n  width : Nat\n" ++
    "structure Owner (α : Type) where\n  width : Nat\n  color : Bool\n" ++
    "structure Panel extends toBase : Base, toOwner : Owner Nat where\n  height : Nat"
  for (formal, candidate, name, detail) in [
      (point, point, "Point", ""),
      (point, point.replace "x : Nat" "u : Nat", "Point", "expected fields [x, y], got [u, y]"),
      (point, "structure Point where\n  y : Nat\n  x : Nat", "Point", "expected fields [x, y], got [y, x]"),
      (point, hidden, "Point", "public projection 'Point.x' is private in the candidate"),
      (hidden, hidden, "Point", ""),
      (hidden, point, "Point", ""),
      (counter, counter.replace "count" "value", "Counter", "expected fields [count], got [value]"),
      (hierarchy, hierarchy, "Panel", ""),
      (hierarchy, hierarchy.replace "toOwner" "toParent", "Panel",
        "expected parent projections [Panel.toBase, Panel.toOwner], got [Panel.toBase, Panel.toParent]"),
      (hierarchy, hierarchy.replace "Owner Nat" "Owner Bool", "Panel",
        "parent projection 'Panel.toOwner' has a different type"),
      (hierarchy, hierarchy.replace "Owner Nat" "Owner (Id Nat)", "Panel", "")] do
    let result ← verifySources env formal candidate
    expectVerdict result detail.isEmpty (if detail.isEmpty then #[] else #[name])
    let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    let tool ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
    let expected := if detail.isEmpty then #[] else #[s!"Definition '{name}' does not match expected signature: {detail}"]
    unless lean.errors.isEmpty && tool.errors == expected do
      throw <| IO.userError s!"unexpected structure comparison result for {candidate}: {result}"
  let alias ← verifySources env point (point.replace "x : Nat" "x : Id Nat")
  expectVerdict alias true #[]

def verifyStructureDefaults (env : Environment) : IO Unit := do
  let settings := "structure Settings where\n  count : Nat := 1\n"
  let requiredCount := settings.replace " := 1" ""
  let equivalent := settings.replace " := 1" " := 0 + 1"
  let parent := "structure Base where\n  count : Nat := 1\n"
  let child := parent ++ "structure Child extends Base where\n  size : Nat\n"
  let overrideDefault := child ++ "  count := 1\n"
  let withTactic := "structure TacticField where\n  count : Nat := by exact 1\n"
  let requiredTacticField := withTactic.replace " := by exact 1" ""
  let dependent := "universe u\nstructure Sample (α : Type u) where\n  item : α\n  samples : List α := [item]\n"
  let fieldDefault := "structure Choice where\n  left : Nat\n  right : Nat\n  value : Nat := left\n"
  let independent := fieldDefault.replace ":= left" ":= 0"
  let fieldExpression := fieldDefault.replace ":= left" ":= left * 0"
  for (formal, candidate, name, detail, defEq) in [
      (settings, settings, "Settings", "", false),
      (settings, equivalent, "Settings", "", true),
      (settings, equivalent, "Settings", "default value for field 'count' has changed", false),
      (settings, settings.replace " := 1" " := 2", "Settings", "default value for field 'count' has changed", true),
      (settings, requiredCount, "Settings", "default value for field 'count' was removed", true),
      (requiredCount, settings, "Settings", "default value for field 'count' was added", true),
      (child, child, "Child", "", false),
      (overrideDefault, child, "Child", "default value for field 'count' changed between declared and inherited", true),
      (overrideDefault, overrideDefault.replace "count := 1" "count := 3", "Child",
        "default value for field 'count' has changed", true),
      (withTactic, withTactic.replace "by exact" "by\n    exact", "TacticField", "", true),
      (withTactic, withTactic.replace "exact 1" "exact 2", "TacticField",
        "default tactic for field 'count' has changed", true),
      (withTactic, requiredTacticField, "TacticField", "default tactic for field 'count' was removed", true),
      (requiredTacticField, withTactic, "TacticField", "default tactic for field 'count' was added", true),
      (dependent, dependent.replace "Type u" "Type v" |>.replace "universe u" "universe v", "Sample", "", true),
      (dependent, dependent.replace "[item]" "[item, item]", "Sample",
        "default value for field 'samples' has changed", true),
      (fieldDefault, fieldDefault.replace ":= left" ":= right", "Choice",
        "default value for field 'value' has changed", true),
      (fieldDefault, fieldDefault.replace ":= left" ":= right", "Choice",
        "default value for field 'value' has changed", false),
      (independent, fieldExpression, "Choice", "", true),
      (independent, fieldExpression, "Choice", "default value for field 'value' has changed", false),
      (fieldExpression, fieldExpression.replace "left * 0" "right * 0", "Choice", "", true)] do
    let result ← verifySources env formal candidate [("use_def_eq", toJson defEq)]
    expectVerdict result detail.isEmpty (if detail.isEmpty then #[] else #[name])
    let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    let tool ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
    let expected := if detail.isEmpty then #[] else #[s!"Definition '{name}' does not match expected signature: {detail}"]
    unless lean.errors.isEmpty && tool.errors == expected do
      throw <| IO.userError s!"unexpected field default comparison for {candidate}: {result}"
  let hole := "structure Settings where\n  count : Nat\n  next : Nat := (by sorry)\n"
  let filled := hole.replace "(by sorry)" "count + 1"
  expectVerdict (← verifySources env hole filled) true #[]
  let pending ← verifySources env hole hole
  expectVerdict pending false #["Settings"]
  let tool ← IO.ofExcept (pending.getObjValAs? Msgs "tool_messages")
  unless tool.errors == #["Declaration 'Settings' is incomplete (uses 'sorry' or has errors)"] do
    throw <| IO.userError s!"a candidate field default kept its placeholder: {pending}"
  let answer := "def answer : Nat := sorry\nstructure Settings where\n  count : Nat := answer\n"
  let answered := answer.replace ":= sorry" ":= 7"
  expectVerdict (← verifySources env answer answered) true #[]
  let specialized ← verifySources env answer (answered.replace "count : Nat := answer" "count : Nat := 7")
  expectVerdict specialized false #["Settings"]
  let tool ← IO.ofExcept (specialized.getObjValAs? Msgs "tool_messages")
  unless tool.errors == #["Definition 'Settings' does not match expected signature: default value for field 'count' has changed"] do
    throw <| IO.userError s!"verification unfolded the answer while comparing a field default: {specialized}"

def verifyGeneratedStructureDefaults (env : Environment) : IO Unit := do
  let header := r#"open Lean
macro "emitRecord " claim:ident " from " body:term : command => do
  let seed ← `(command| def seed : Nat := 7)
  let .ident info raw name _ := (mkIdent `Nat.succ).raw | Macro.throwError "expected an identifier"
  let step : Ident := ⟨Syntax.ident info raw name [.namespace `Nat, .decl `Nat.succ []]⟩
  let record ← `(command| structure Box where
    size : Nat := by
      have named : Nat := seed
      exact $step:ident named)
  let theoremCommand ← `(command| theorem $claim (box : Box) : box.size = box.size := $body)
  return ⟨mkNullNode #[seed, record, theoremCommand]⟩
"#
  let valueHeader := header.replace "by\n      have named : Nat := seed\n      exact $step:ident named" "seed"
  let formal := "emitRecord left from (by sorry)\nemitRecord right from (by sorry)\n"
  let reordered := "emitRecord right from rfl\nemitRecord left from rfl\n"
  let failures := #["Box._generated_1", "Box"]
  for (original, changed, detail) in [
      (header, header.replace ".decl `Nat.succ []" ".decl `Nat.pred []",
        "default tactic for field 'size' has changed"),
      (valueHeader, valueHeader.replace "size : Nat := seed" "size : Nat := seed + 1",
        "default value for field 'size' has changed")] do
    let unchanged ← verifySources env (original ++ formal) (original ++ reordered) [("use_def_eq", toJson false)]
    expectVerdict unchanged true #[]
    let result ← verifySources env (original ++ formal) (changed ++ reordered)
    expectVerdict result false failures
    let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    let tool ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
    unless lean.errors.isEmpty && tool.errors == failures.map (fun name =>
        s!"Definition '{name}' does not match expected signature: {detail}") do
      throw <| IO.userError s!"unexpected generated field default comparison: {result}"
  let indices := (List.range 48)
  let input := String.join (indices.map fun i => s!"emitRecord proof{i} from (by sorry)\n")
  let output := String.join (indices.reverse.map fun i => s!"emitRecord proof{i} from rfl\n")
  expectVerdict (← verifySources env (header ++ input) (header ++ output)) true #[]

def verifyDependentNegation (env : Environment) : IO Unit := do
  let formal := "def Answer : Type := sorry\ndef witness : Answer := sorry\n" ++
    "theorem claim : witness ≠ witness := sorry"
  for (type, okay) in [("α", true), ("Option α", false)] do
    let candidate := s!"theorem claim : ∀ (α : Type) (a : {type}), ¬ (a ≠ a) := fun _ _ h => h rfl"
    let result ← verifySources env formal candidate [("verify_negation", toJson true)]
    let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    unless lean.errors.isEmpty do throw <| IO.userError s!"dependent candidate did not elaborate: {lean.errors}"
    expectVerdict result false #["Answer", "witness", "claim"]
    expectVerdict (← IO.ofExcept (result.getObjVal? "negation")) okay (if okay then #[] else #["claim"])

def verifyNegationWithAnswerAliases (env : Environment) : IO Unit := do
  let formal := "def bound : Nat := sorry\nprivate def offset (m : Nat) : Nat := bound + m\n" ++
    "def index : Nat := offset 1\ndef item : Fin index := sorry\nabbrev element := item\n" ++
    "def unused : Bool := sorry\nabbrev unusedAlias := unused\n" ++
    "theorem claim : element.val ≠ element.val := sorry"
  let disproof := "theorem claim : ∀ (bound : Nat) (item : Fin (bound + 1)), ¬ (item.val ≠ item.val) := " ++
    "fun _ _ h => h rfl"
  let options := [("verify_negation", toJson true)]
  for (source, accepted) in [(disproof, true), (disproof.replace "+ 1" "+ 2", false)] do
    let result ← verifySources env formal source options
    let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    unless lean.errors.isEmpty do throw <| IO.userError s!"the disproof did not elaborate: {lean.errors}"
    expectVerdict (← IO.ofExcept (result.getObjVal? "negation")) accepted (if accepted then #[] else #["claim"])

def verifyNegationWithUnquantifiedAnswers (env : Environment) : IO Unit := do
  let options := [("verify_negation", toJson true)]
  let answer := "def answer.{u} : Type u := "
  let theoremHead := "theorem claim.{u} : "
  let expectUnsupported (formal candidate kind : String) : IO Unit := do
    let result ← verifySources env formal candidate options
    let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    unless lean.errors.isEmpty do throw <| IO.userError s!"the disproof did not elaborate: {lean.errors}"
    let negation ← IO.ofExcept (result.getObjVal? "negation")
    expectVerdict negation false #["claim"]
    let tool ← IO.ofExcept (negation.getObjValAs? Msgs "tool_messages")
    unless tool.errors == #[s!"Cannot verify the negation of 'claim': its type depends on {kind} answer 'answer'"] do
      throw <| IO.userError s!"unexpected answer diagnostic: {tool.errors}"
  let fixtures := [
    ("", "answer.{u}", "PUnit.unit", "fun ⟨x⟩ => PEmpty.elim x"),
    ("abbrev chosen.{u} := answer.{u}\n", "chosen.{u}", "PUnit.unit", "fun ⟨x⟩ => PEmpty.elim x"),
    ("inductive Box.{u} : Type u where | wrap : answer.{u} → Box\n",
      "Box.{u}", "Box.wrap PUnit.unit", "fun ⟨.wrap x⟩ => PEmpty.elim x")]
  for (support, type, witness, refute) in fixtures do
    let claim := theoremHead ++ s!"Nonempty {type} := "
    let formal := answer ++ "sorry\n" ++ support ++ claim ++ "sorry"
    let positive := answer ++ "PUnit.{u+1}\n" ++ support ++ claim ++ s!"⟨{witness}⟩"
    expectVerdict (← verifySources env formal positive options) true #[]
    let negative := answer ++ "PEmpty.{u+1}\n" ++ support ++ theoremHead ++
      s!"¬ Nonempty {type} := {refute}"
    expectUnsupported formal negative "universe-polymorphic"
  let dependent := answer ++ "sorry\nopaque witness : answer.{0} := sorry\n" ++
    "theorem claim : witness = witness := sorry"
  expectUnsupported dependent (answer ++ "PEmpty.{u+1}\n" ++
    "theorem claim : ∀ w : answer.{0}, ¬ (w = w) := fun x => PEmpty.elim x") "universe-polymorphic"
  let box := "\ninductive Box : Type where | wrap : answer → Box\n"
  let formal := "def answer : Type := sorry" ++ box ++ "theorem claim : Nonempty Box := sorry"
  let positive := "def answer : Type := Unit" ++ box ++ "theorem claim : Nonempty Box := ⟨Box.wrap Unit.unit⟩"
  expectVerdict (← verifySources env formal positive options) true #[]
  expectUnsupported formal ("def answer : Type := Empty" ++ box ++
    "theorem claim : ¬ Nonempty Box := fun ⟨.wrap x⟩ => Empty.elim x") "unquantified"
  let formal := answer ++ "sorry\ntheorem claim : False := sorry"
  let result ← verifySources env formal "theorem claim : ¬ False := id" options
  expectVerdict (← IO.ofExcept (result.getObjVal? "negation")) true #[]

def permittedMutualProofs (env : Environment) : IO Unit := do
  let formal := "namespace Tasks\nmutual\n  theorem pending : (1 : Nat) = 1 := sorry\n" ++
    "  theorem finished : True := sorry\nend\nend Tasks"
  let candidate := formal.replace "1 := sorry" "1 := by exact Nat.zero"
    |>.replace "True := sorry" "True := trivial"
    |>.replace "mutual" "set_option pp.universes true in\nmutual"
  let opts := [("permitted_sorries", toJson #["Tasks.pending"])]
  expectVerdict (← verifySources env formal candidate opts) true #[]
  let rejected ← verifySources env formal
    (candidate.replace "True := trivial" "True := by exact Nat.zero") opts
  let errors ← IO.ofExcept (rejected.getObjValAs? Msgs "lean_messages")
  unless (← IO.ofExcept (rejected.getObjValAs? Bool "okay")) == false &&
      errors.errors.any (fun s => (s.splitOn "Nat.zero").length > 1) do
    throw <| IO.userError s!"the other proof was skipped with its neighbor: {rejected}"
  expectVerdict (← verifySources env formal (candidate.replace "(1 : Nat) = 1" "(2 : Nat) = 2") opts)
    false #["Tasks.pending"]

def permittedHygienicProofs (env : Environment) : IO Unit := do
  let formal := "theorem required : True := by sorry\n"
  let candidate := r#"open Lean
macro "emitHelper " claim:ident " := " proof:term : command => do
  let helper ← `(command| theorem helperProof : True := $proof)
  let result ← `(command| theorem $claim : True := trivial)
  return ⟨mkNullNode #[helper, result]⟩
theorem helperProof : True := trivial
emitHelper first := sorry
emitHelper second := trivial
theorem required : True := trivial
"#
  let options := [("permitted_sorries", toJson #["helperProof._generated_1"])]
  expectVerdict (← verifySources env formal candidate options) true #[]
  let sibling := candidate.replace "second := trivial" "second := sorry"
  expectVerdict (← verifySources env formal sibling options) false #["helperProof._generated_2"]
  let written := candidate.replace "theorem helperProof : True := trivial"
    "theorem helperProof : True := sorry"
  expectVerdict (← verifySources env formal written options) false #["helperProof"]
  let samePosition := r#"open Lean
macro "emitPair" : command => do
  let a ← withFreshMacroScope `(command| theorem helperProof : True := sorry)
  let b ← withFreshMacroScope `(command| theorem helperProof : True := trivial)
  return ⟨mkNullNode #[a, b]⟩
theorem helperProof : True := trivial
emitPair
theorem required : True := trivial
"#
  expectVerdict (← verifySources env formal samePosition options) true #[]
  let incomplete := samePosition.replace "True := trivial)\n  return" "True := by sorry)\n  return"
  expectVerdict (← verifySources env formal incomplete options) false #["helperProof._generated_2"]
  let invalidSignature := candidate.replace "helperProof : True := $proof" "helperProof : 1 := $proof"
  let rejected ← verifySources env formal invalidSignature options
  let lean ← IO.ofExcept (rejected.getObjValAs? Msgs "lean_messages")
  unless !(← IO.ofExcept (rejected.getObjValAs? Bool "okay")) && !lean.errors.isEmpty do
    throw <| IO.userError s!"a permitted generated proof lost its statement error: {rejected}"
  let definition := "def helperValue : Nat := sorry\ntheorem required : True := trivial"
  let options := [("permitted_sorries", toJson #["helperValue"])]
  expectVerdict (← verifySources env formal definition options) false #["helperValue"]

def permittedGeneratedProofs (env : Environment) : IO Unit := do
  let formal := r#"import Init
namespace Tasks
theorem pending : True := sorry
theorem finished : True := sorry
end Tasks
"#
  let candidate := r#"import Init
open Lean
macro "emitProofPair" : command => do
  let pending := mkIdent `pending
  let finished := mkIdent `finished
  let a ← `(command| theorem $pending : True := by exact Nat.zero)
  let b ← `(command| theorem $finished : True := $pending)
  return ⟨mkNullNode #[a, b]⟩
namespace Tasks
emitProofPair
end Tasks
"#
  for name in ["pending", "Tasks.pending"] do
    let accepted ← verifySources env formal candidate [("permitted_sorries", toJson #[name])]
    expectVerdict accepted true #[]
    let lean ← IO.ofExcept (accepted.getObjValAs? Msgs "lean_messages")
    unless lean.errors.isEmpty do
      throw <| IO.userError s!"a permitted generated proof emitted a Lean error: {repr lean}"
  let options := [("permitted_sorries", toJson #["Tasks.pending"])]
  let broken := candidate.replace "$finished : True := $pending" "$finished : True := by exact Nat.succ"
  let rejected ← verifySources env formal broken options
  expectVerdict rejected false #["Tasks.finished"]
  let lean ← IO.ofExcept (rejected.getObjValAs? Msgs "lean_messages")
  unless lean.errors.size == 1 && lean.errors.any (fun e => (e.splitOn "Nat.succ").length > 1) do
    throw <| IO.userError s!"the unpermitted sibling lost its proof error: {repr lean}"
  let changed := candidate.replace "$pending : True" "$pending : False"
    |>.replace "$finished : True := $pending" "$finished : True := trivial"
  let rejected ← verifySources env formal changed options
  expectVerdict rejected false #["Tasks.pending"]
  let lean ← IO.ofExcept (rejected.getObjValAs? Msgs "lean_messages")
  unless lean.errors.isEmpty do
    throw <| IO.userError s!"comparison returned a proof error for a permitted statement: {repr lean}"
  let malformed := changed.replace "$pending : False" "$pending : MissingGeneratedStatementType"
  let rejected ← verifySources env formal malformed options
  let lean ← IO.ofExcept (rejected.getObjValAs? Msgs "lean_messages")
  unless !(← IO.ofExcept (rejected.getObjValAs? Bool "okay")) &&
      lean.errors.any (fun e => (e.splitOn "MissingGeneratedStatementType").length > 1) do
    throw <| IO.userError s!"the permitted statement's type error was lost: {rejected}"

def verifyStatementAxioms (env : Environment) : IO Unit := do
  let allow := [("allow_statement_axioms", toJson true)]
  let formal := "abbrev Label := True\naxiom premise : Label\ntheorem claim : True := sorry"
  let header := "abbrev Label := True\n"
  for options in [[], allow] do
    expectVerdict (← verifySources env formal (header ++ "theorem claim : True := trivial") options) true #[]
  expectVerdict (← verifySources env formal (header ++ "axiom premise : False\ntheorem claim : True := trivial") allow) true #[]
  for defEq in [false, true] do
    let options := ("use_def_eq", toJson defEq) :: allow
    for (ty, accepted) in [("Label", true), ("True", false)] do
      let src := header ++ "axiom premise : " ++ ty ++ "\ntheorem claim : True := premise"
      expectVerdict (← verifySources env formal src options) accepted (if accepted then #[] else #["claim"])
  let neg ← verifySources env "axiom unused : False\ntheorem claim : False := sorry"
    "theorem claim : ¬ False := id" (("verify_negation", toJson true) :: allow)
  expectVerdict neg false #["claim"]
  expectVerdict (← IO.ofExcept (neg.getObjVal? "negation")) true #[]
  let generic := "axiom Input : Type\ntheorem claim (x : Input) : x = x := sorry"
  let specialized := "def Input := Nat\ntheorem claim (x : Input) : x = x := rfl"
  expectVerdict (← verifySources env generic specialized allow) false #["Input"]
  let payload := "abbrev AnswerSort := Type\naxiom Input : AnswerSort\ninductive Payload where\n  | wrap : Input → Payload"
  expectVerdict (← verifySources env payload payload allow) true #[]
  expectVerdict (← verifySources env payload (payload.replace "Input : AnswerSort" "Input : Type") allow) false #["Payload"]
  let poly := "axiom choose.{u} {α : Type u} (x : α) : α\ntheorem chosen : ∃ _n : Nat, True := sorry"
  let proof := poly.replace "sorry" "⟨choose 0, trivial⟩"
  let renamed := (proof.replace ".{u}" ".{v}").replace "Type u" "Type v"
  let monomorphic := (proof.replace ".{u}" "").replace "Type u" "Type"
  expectVerdict (← verifySources env poly renamed allow) true #[]
  expectVerdict (← verifySources env poly monomorphic allow) false #["chosen"]

end Tests
