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
