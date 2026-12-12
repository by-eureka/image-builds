import EurekaEngine.Transform

open Lean EurekaEngine

namespace Tests

private def initBase (env : Environment) : IO BaseEnv := do
  let input := Parser.mkInputContext "import Init\n" "<header>"
  let (header, _, _) ← Parser.parseHeader input
  return { name := "core", headerText := "import Init", imports := Elab.headerToImports header, env }

private def transform (base : BaseEnv) (tool : Tool) (source : String)
    (opts : List (String × Json) := []) : IO Json := do
  match ← (tool base (Json.mkObj (("content", toJson source) :: opts)) none).run with
  | .ok r => return r
  | .error e => throw <| IO.userError s!"transformation failed: {e.toJson}"

private def output (r : Json) : IO String := do
  let msgs ← IO.ofExcept (r.getObjVal? "lean_messages")
  let src ← IO.ofExcept (r.getObjValAs? String "content")
  let errs ← IO.ofExcept (msgs.getObjValAs? (Array String) "errors")
  unless errs.isEmpty do throw <| IO.userError s!"{errs}\n{src}"
  return src

def sourceTransforms (env : Environment) : IO Unit := do
  let base ← initBase env
  let header := "import Init\n"
  let macroDecl := "macro \"lemma\" n:ident bs:bracketedBinder* \":\" t:term \":=\" p:term : command =>\n" ++
    "  `(theorem $n $bs* : $t := $p)\n"
  let source := header ++ macroDecl ++ "namespace T\ndef untouched := 7\n" ++
    "theorem first : True := trivial\ntheorem second : True := first\nend T\n"
  let selected := [("names", toJson #["T.second"])]
  let asLemma ← output (← transform base theorem2lemma source selected)
  unless asLemma == source.replace "theorem second" "lemma second" do throw <| IO.userError asLemma
  let restored ← output (← transform base theorem2lemma source (("target", toJson "theorem") :: selected))
  unless restored == source do throw <| IO.userError restored

  let proof := header ++ "namespace T\naxiom given : True\nstructure Point where\n  n : Nat\n" ++
    "def data (n : Nat) := (n, true)\ntheorem proved : True := trivial\nend T\n"
  let replaced ← output (← transform base theorem2sorry proof [("theorems_only", toJson false)])
  let compiled ← process base {} (replaced ++ "example : Nat → Nat × Bool := T.data\nexample : T.Point := ⟨2⟩\n")
  for n in [`T.proved, `T.data] do
    let some value := (compiled.state.env.find? n).bind constValue? | throw <| IO.userError replaced
    unless value.hasSorry && !compiled.hasErrors do throw <| IO.userError s!"{n}: {replaced}"
  let selectedProof ← output (← transform base theorem2sorry proof [("names", toJson #["proved"])])
  unless selectedProof == proof.replace "proved : True := trivial" "proved : True := sorry" do
    throw <| IO.userError selectedProof

  let inferred := header ++ "theorem task (n : Nat) : n = n := by\n  have h := Eq.refl n\n  exact h\n"
  let typed := header ++ "theorem task : True := have h : True := trivial; h\n"
  for (src, expected) in [(inferred, inferred.replace ":= Eq.refl n" ": n = n := sorry"),
                          (typed, typed.replace ":= trivial;" ":= sorry;")] do
    let actual ← output (← transform base have2sorry src)
    unless actual == expected do throw <| IO.userError actual

def eraseGeneratedProofArguments (env : Environment) : IO Unit := do
  let base ← initBase env
  let source := r#"import Init
macro "emitClaim " claim:ident " := " proof:term : command =>
  `(command| theorem $claim : True := $proof)
namespace Claims
emitClaim exampleClaim := True.intro
theorem nearby : True := exampleClaim
end Claims
"#
  let selectors : List (List (String × Json)) := [
    [("names", toJson #["Claims.exampleClaim"])],
    [("indices", toJson (#[-2] : Array Int))],
    [("names", toJson #["exampleClaim"]), ("reparse", toJson false)]]
  for args in selectors do
    let result ← output (← transform base theorem2sorry source args)
    unless result == source.replace "emitClaim exampleClaim := True.intro" "emitClaim exampleClaim := sorry" do
      throw <| IO.userError s!"the transformation did not preserve the macro invocation: {result}"
    let compiled ← process base {} result
    let some proved := (compiled.state.env.find? `Claims.exampleClaim).bind constValue?
      | throw <| IO.userError result
    unless !compiled.hasErrors && proved.hasSorry do
      throw <| IO.userError s!"the rewritten macro proof did not elaborate as a sorry: {result}"
  let shared := r#"import Init
open Lean
macro "emitPair " a:ident b:ident " := " proof:term : command => do
  let first ← `(command| theorem $a : True := $proof)
  let second ← `(command| theorem $b : True := $proof)
  return ⟨mkNullNode #[first, second]⟩
emitPair first second := True.intro
"#
  let one ← transform base theorem2sorry shared [("names", toJson #["first"])]
  let messages ← IO.ofExcept (one.getObjValAs? Msgs "tool_messages")
  unless (← output one) == shared && messages.warnings.size == 1 do
    throw <| IO.userError s!"erasing one proof changed its shared argument: {one}"
  let both ← output (← transform base theorem2sorry shared [("names", toJson #["first", "second"])])
  unless both == shared.replace "emitPair first second := True.intro" "emitPair first second := sorry" do
    throw <| IO.userError s!"erasing both proofs did not change their shared argument: {both}"
  let wrapped := shared.replace "theorem $b : True := $proof" "theorem $b : True := by exact $proof"
  let one ← transform base theorem2sorry wrapped [("names", toJson #["first"])]
  let messages ← IO.ofExcept (one.getObjValAs? Msgs "tool_messages")
  unless (← output one) == wrapped && messages.warnings.size == 1 do
    throw <| IO.userError s!"erasing a proof changed a sibling that uses its argument inside a tactic: {one}"
  let fixed := r#"import Init
macro "emitFixed " claim:ident : command =>
  `(command| theorem $claim : True := trivial)
emitFixed fixedProof
"#
  let fixedResult ← transform base theorem2sorry fixed [("names", toJson #["fixedProof"])]
  let messages ← IO.ofExcept (fixedResult.getObjValAs? Msgs "tool_messages")
  unless (← output fixedResult) == fixed && messages.warnings.size == 1 do
    throw <| IO.userError s!"erasing a generated proof edited a macro with a fixed proof: {fixedResult}"
  let dependent := r#"import Init
open Lean
macro "emitKind " claim:ident " := " proof:term : command => do
  if proof.raw.isIdent then
    `(command| theorem $claim : True := $proof)
  else
    `(command| theorem $claim : False := $proof)
emitKind chosen := True.intro
"#
  let result ← transform base theorem2sorry dependent [("names", toJson #["chosen"])]
  let warnings ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
  unless (← output result) == dependent && !warnings.warnings.isEmpty do
    throw <| IO.userError s!"erasing a proof changed the generated statement: {result}"

def eraseDeclarationSignatures (env : Environment) : IO Unit := do
  let base ← initBase env
  let source := "import Init\nnamespace Erasure\n" ++
    "theorem answer (n : Nat) : n = n := helper n\nwhere helper (m : Nat) : m = m := rfl\n" ++
    "def inferred (x : _) := identity (Nat.succ x)\nwhere identity y := y\n" ++
    "def paired (x b) := (Nat.succ x, !b)\n" ++
    "def equations : Nat → Nat\n  | 0 => companion 3\n  | n+1 => n\n" ++
    "where companion (m : Nat) := m + 1\n" ++
    "def typed : Nat := helper 3\nwhere helper (n : Nat) := default\n" ++
    "def byEquations : Nat := lookup 0\nwhere lookup\n  | 0 => 4\n  | n+1 => n\n" ++
    "end Erasure\n"
  let names := #["answer", "inferred", "paired", "equations", "typed", "byEquations"]
  let reader := "example : (3 : Nat) = 3 := Erasure.answer.helper 3\n" ++
    "example : Erasure.inferred.identity 7 = 7 := rfl\n" ++
    "example : Nat → Bool → Nat × Bool := Erasure.paired\n" ++
    "example : Erasure.equations.companion 7 = 8 := rfl\n" ++
    "example : Erasure.typed.helper 0 = 0 := rfl\n" ++
    "example : Erasure.byEquations.lookup 0 = 4 := rfl\n"
  unless !(← process base {} (source ++ reader)).hasErrors do
    throw <| IO.userError "the erasure fixture and consumers must elaborate before rewriting"
  let result ← transform base theorem2sorry source [
    ("names", toJson names), ("theorems_only", toJson false)]
  let rendered ← output result
  let compiled ← process base {} (rendered ++ reader)
  if compiled.hasErrors then
    let errors := (← compiled.leanMessages).errors
    throw <| IO.userError s!"erasure broke a helper or signature: {rendered}\n{errors}"
  for name in names do
    let full := `Erasure ++ Name.mkSimple name
    let some value := (compiled.state.env.find? full).bind constValue?
      | throw <| IO.userError s!"erasure dropped {full}: {rendered}"
    unless value.hasSorry do throw <| IO.userError s!"erasure left the original body of {full}"

  let unresolved := "import Init\ndef missing x := unknownErasureTerm x\n" ++
    "def undecided : Nat := 3\nwhere helper n := n\n"
  let partialResult ← transform base theorem2sorry (unresolved ++ "def complete x := Nat.succ x\n") [
    ("theorems_only", toJson false), ("reparse", toJson false)]
  let partialSource ← output partialResult
  let diagnostics ← IO.ofExcept (partialResult.getObjValAs? Msgs "tool_messages")
  unless partialSource == unresolved ++ "def complete (x : Nat) : Nat := sorry\n" &&
      diagnostics.warnings.size == 2 do
    throw <| IO.userError s!"an unresolved signature blocked or received an erasure: {partialResult}"

def eraseSectionParameters (env : Environment) : IO Unit := do
  let base ← initBase env
  let cases := [
    ("variable (value : Nat)\ndef read : Nat := value\n", "Nat → Nat"),
    ("variable {n : Nat} (index : Fin (n + 1))\ndef read : Nat := index.val\n",
      "(n : Nat) → Fin (n + 1) → Nat"),
    ("variable (n : Nat) (index : Fin (n + 1))\ndef read : Fin (n + 1) := index\n",
      "(n : Nat) → Fin (n + 1) → Fin (n + 1)"),
    ("variable (α : Type) [Inhabited α]\ndef read : Bool := let _ := (default : α); true\n",
      "(α : Type) → Inhabited α → Bool"),
    ("variable (value : Nat)\ndef read := Nat.succ value\n", "Nat → Nat"),
    ("variable (value : Nat)\ndef read : Nat := 7\n", "Nat"),
    ("variable (value : Nat)\ndef read (value : Bool) : Bool := value\n", "Bool → Bool"),
    ("variable (n : Nat) (index : Fin (n + 1))\ndef read (n : Bool) : Nat := index.val\n",
      "(n : Nat) → Fin (n + 1) → Bool → Nat"),
    ("variable (n : Nat)\nvariable (n : Nat)\ndef read : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩\n",
      "(n : Nat) → Fin (n + 1)"),
    ("variable (n : Nat)\nvariable (n : Nat)\ndef read : Nat := helper 0\n" ++
      "where helper (x : Nat) : Nat := x + n\n", "Nat → Nat"),
    ("variable (value : Nat)\nlocal notation \"value\" => (0 : Nat)\n" ++
      "def read : Nat := «value»\n", "Nat → Nat"),
    ("variable (value : Nat)\ndef read : Bool → Nat\n  | true => value\n  | false => 0\n",
      "Nat → Bool → Nat"),
    ("variable (value : Nat) in\ndef read : Nat := value\n", "Nat → Nat")]
  for (body, signature) in cases do
    let source := "import Init\nnamespace Scoped\n" ++ body ++ "end Scoped\n"
    let caller := s!"example : {signature} := @Scoped.read\n"
    let original ← process base {} (source ++ caller)
    if original.hasErrors then
      throw <| IO.userError s!"invalid section fixture: {body}\n{(← original.leanMessages).errors}"
    let result ← transform base theorem2sorry source [
      ("names", toJson #["Scoped.read"]), ("theorems_only", toJson false), ("reparse", toJson false)]
    let rendered ← output result
    let transformed ← process base {} (rendered ++ caller)
    let some value := (transformed.state.env.find? `Scoped.read).bind constValue?
      | throw <| IO.userError s!"erasure dropped Scoped.read: {rendered}"
    let diagnostics ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
    unless value.hasSorry && !transformed.hasErrors && diagnostics.warnings.isEmpty do
      throw <| IO.userError s!"erasure changed the section signature: {rendered}\n{(← transformed.leanMessages).errors}\n{diagnostics.warnings}"

def eraseUniverseBodyReferences (env : Environment) : IO Unit := do
  let base ← initBase env
  let cases := [
    (false, "universe u\ndef answer : Nat := (fun (_ : Type (u + 1)) => 3) (Type u)\n",
      "example : Nat := answer.{2}\n"),
    (false, "def answer.{u} : Nat := (fun (_ : Type (u + 1)) => 3) (Type u)\n",
      "example : Nat := answer.{2}\n"),
    (false, "universe u v\ndef answer : Type v := (fun (_ : Type (u + 1)) => PUnit.{v + 1}) (Type u)\n",
      "example : Type 3 := answer.{2, 3}\n"),
    (false, "universe u v\ndef answer := (none : Option (PUnit.{u + 1} × PUnit.{v + 1}))\n",
      "example : Option (PUnit.{3} × PUnit.{4}) := answer.{2, 3}\n"),
    (true, "universe u\ntheorem answer : True := by\n  let _ := Type u\n  exact True.intro\n",
      "example : True := answer.{2}\n"),
    (true, "section\nvariable (x : Type u)\n" ++
      "theorem answer : True := by\n  let _ := Type u\n  exact True.intro\nend\n",
      "example : True := answer.{2}\n"),
    (true, "theorem answer.{u} : True := by\n  let _ := Type u\n  exact True.intro\n",
      "example : True := answer.{2}\n")]
  for (theoremsOnly, declaration, caller) in cases do
    let source := "import Init\n" ++ declaration
    let original ← process base {} (source ++ caller)
    if original.hasErrors then
      throw <| IO.userError s!"invalid universe fixture: {(← original.leanMessages).errors}"
    let result ← transform base theorem2sorry source [
      ("names", toJson #["answer"]), ("theorems_only", toJson theoremsOnly), ("reparse", toJson false)]
    let rendered ← output result
    let transformed ← process base {} (rendered ++ caller)
    let originalParams := (original.state.env.find? `answer).map ConstantInfo.levelParams
    let some constant := transformed.state.env.find? `answer
      | throw <| IO.userError s!"erasure dropped answer: {rendered}"
    unless !transformed.hasErrors && some constant.levelParams == originalParams &&
        (constValue? constant).any Expr.hasSorry do
      throw <| IO.userError s!"erasure changed the universe signature: {rendered}\n{(← transformed.leanMessages).errors}"
  let invalid := "import Init\ntheorem answer.{u} : True := unavailableProof\n"
  let rendered ← output (← transform base theorem2sorry invalid)
  let compiled ← process base {} (rendered ++ "example : True := answer.{2}\n")
  if compiled.hasErrors then
    throw <| IO.userError s!"erasure lost an explicit universe from a broken proof: {rendered}"
  IO.FS.withTempDir fun dir => do
    let marker := dir / "elaborated"
    let source := "import Init\ntheorem answer : True := True.intro\nuniverse u\n" ++
      s!"#eval IO.FS.writeFile {reprStr marker.toString} \"unselected\"\n"
    let result ← transform base theorem2sorry source [
      ("names", toJson #["answer"]), ("reparse", toJson false)]
    unless (← output result) == source.replace "True := True.intro" "True := sorry" &&
        !(← marker.pathExists) do
      throw <| IO.userError "a later universe caused elaboration of an unrelated proof"

def eraseLocalProofs (env : Environment) : IO Unit := do
  let base ← initBase env
  let header := "import Init\ntheorem demo : True := "
  let signature := "(have P := True; P)"
  let cases := [
    ("by\n  have h : " ++ signature ++ " := trivial\n  exact h",
     "by\n  have h : " ++ signature ++ " := sorry\n  exact h"),
    ("have h : " ++ signature ++ " := trivial; have j : True := h; j",
     "have h : " ++ signature ++ " := sorry; have j : True := sorry; j"),
    ("by\n  have f (h : " ++ signature ++ ") : True := h\n  exact f trivial",
     "by\n  have f (h : " ++ signature ++ ") : True := sorry\n  exact f trivial"),
    ("by\n  have ⟨h, _⟩ : " ++ signature ++ " ∧ True := ⟨trivial, trivial⟩\n  exact h",
     "by\n  have ⟨h, _⟩ : " ++ signature ++ " ∧ True := sorry\n  exact h"),
    ("by\n  have f : Bool → " ++ signature ++ "\n    | true => trivial\n    | false => trivial\n  exact f true",
     "by\n  have f : Bool → " ++ signature ++ "\n    := sorry\n  exact f true"),
    ("have h : True := (by have inner := trivial; exact inner); h",
     "have h : True := sorry; h")]
  for (body, expected) in cases do
    let actual ← output (← transform base have2sorry (header ++ body ++ "\n"))
    unless actual == header ++ expected ++ "\n" do
      throw <| IO.userError s!"unexpected local proof replacement:\n{actual}"

def eraseInferredHaveTypes (env : Environment) : IO Unit := do
  let base ← initBase env
  let cases := [
    ("(n : Nat) : n = n := by\n  have h : _ /- keep -/ ∧ True := ⟨Eq.refl n, True.intro⟩\n  exact h.1",
      "have h : (n = n) /- keep -/ ∧ True := sorry"),
    ("(n : Nat) : n = n := have h : _ := Eq.refl n; h",
      "have h : (n = n) := sorry; h"),
    ("(n : Nat) : n = n := by\n  have ⟨h, _⟩ : _ ∧ True := ⟨Eq.refl n, True.intro⟩\n  exact h",
      "have ⟨h, _⟩ : (n = n) ∧ True := sorry"),
    (": True := by\n  have h (n : _) : Nat := Nat.succ n\n  exact True.intro",
      "have h (n : (Nat)) : Nat := sorry"),
    (": True := by\n  have h n : Nat := Nat.succ n\n  exact True.intro",
      "have h (n : Nat) : Nat := sorry"),
    (": True := by\n  have h {n} := Nat.succ n\n  exact True.intro",
      "have h {n : Nat} : Nat := sorry"),
    (": True := by\n  have h (n /- keep -/ b) : Nat × Bool := (Nat.succ n, decide (b = true))\n  exact True.intro",
      "have h (n : Nat) /- keep -/ (b : Bool) : Nat × Bool := sorry"),
    (": True := by\n  have h ⦃n⦄ (_ : Bool) : Nat := Nat.succ n\n  exact True.intro",
      "have h ⦃n : Nat⦄ (_ : Bool) : Nat := sorry"),
    (": True := by\n  have h : (match some 1 with | some _ => True | none => False) := True.intro\n  exact h",
      "have h : (match some 1 with | some _ => True | none => False) := sorry"),
    ("(n : Nat) : n = n := by\n  have ⟨h, _⟩ := And.intro (Eq.refl n) True.intro\n  exact h",
      ": n = n ∧ True := sorry"),
    (": True := by\n  have f : _ → True\n    | true => trivial\n    | false => trivial\n  exact f true",
      "have f : (Bool) → True\n    := sorry"),
    (": True := by\n  have f\n    | true => 1\n    | false => 0\n  exact True.intro",
      ": Bool → Nat := sorry"),
    (": True := by\n  have h : (∀ _ : Nat, True) := fun _ => True.intro\n  exact h 0",
      "have h : (∀ _ : Nat, True) := sorry")]
  for (body, expected) in cases do
    let source := "import Init\ntheorem answer " ++ body ++ "\n"
    let original ← process base {} source
    if original.hasErrors then throw <| IO.userError s!"invalid fixture: {(← original.leanMessages).errors}"
    let result ← transform base have2sorry source
    let content ← output result
    let warnings ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
    unless (content.splitOn expected).length == 2 && warnings.warnings.isEmpty do
      throw <| IO.userError s!"unexpected proof erasure: {result}"
  let split := "import Init\ntheorem answer : (∀ n : Nat, True) ∧ (∀ n : Bool, True) := by\n" ++
    "  constructor <;> intro n <;> (have h%s := [n]; trivial)\n"
  for annotation in [": List _", ""] do
    let source := split.replace "h%s" (if annotation.isEmpty then "h" else "h " ++ annotation)
    let result ← transform base have2sorry source
    let content ← output result
    let messages ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
    unless content == source && messages.warnings.any (fun w => (w.splitOn "different inferred types").length > 1) do
      throw <| IO.userError s!"the shared binding changed types: {result}"

def eraseManyInferredHaves (env : Environment) : IO Unit := do
  let base ← initBase env
  let header := "import Init\nset_option linter.unusedVariables false\nmutual\n"
  let proof (name type value : String) (inferred : Bool) :=
    let binding := if inferred then "have h := " ++ value else "have h : " ++ type ++ " := sorry"
    s!"theorem {name} : True := by\n" ++
      String.join (List.replicate 48 ("  " ++ binding ++ "\n  clear h\n")) ++
      "  exact True.intro\n"
  let document (inferred : Bool) := header ++ proof "first" "Nat" "Nat.succ 0" inferred ++
    proof "second" "Bool" "Bool.true" inferred ++ "end\n"
  let source := document true
  let expected := document false
  unless !(← process base {} source).hasErrors do
    throw <| IO.userError "the inferred-binding batch did not compile"
  let result ← transform base have2sorry source
  let messages ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
  unless (← output result) == expected && messages.warnings.isEmpty do
    throw <| IO.userError "erasure mixed inferred types between bindings in a mutual block"

def eraseHaveRepeatedAcrossGoals (env : Environment) : IO Unit := do
  let base ← initBase env
  let source := r#"import Init
set_option maxHeartbeats 1000000
abbrev Goal : Nat → Prop
  | 0 => True
  | n + 1 => Goal n ∧ Goal n
theorem repeated : Goal 8 := by
  repeat' apply And.intro
  all_goals
    have evidence := True.intro
    exact evidence
"#
  let result ← transform base have2sorry source
  let expected := source.replace "have evidence := True.intro" "have evidence : True := sorry"
  let messages ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
  unless (← output result) == expected && messages.warnings.isEmpty do
    throw <| IO.userError s!"erasing a binding shared by many goals changed the proof or reported a warning: {result}"

def eraseInferredHaveCancellation (env : Environment) : IO Unit := do
  let base ← initBase env
  let base ← loadStrictHeaders base {} #["import Lean\n"]
  IO.FS.withTempDir fun dir => do
    let source := "import Lean\nopen Lean PrettyPrinter.Delaborator\n" ++
      "def EraseTarget (_ : Nat) : Prop := True\n" ++
      "def evidence (n : Nat) : EraseTarget n := True.intro\n" ++
      "@[delab app.EraseTarget] def traceErasure : Delab := do\n" ++
      "  let some n := ← Meta.getNatValue? (← SubExpr.getExpr).appArg! | failure\n" ++
      s!"  let dir : System.FilePath := {reprStr dir.toString}\n" ++
      "  IO.FS.writeFile (dir / toString n) \"started\"\n" ++
      "  for _ in [0:5000] do\n" ++
      "    if ← (dir / \"resume\").pathExists then break\n" ++
      "    IO.sleep 2\n" ++
      "  let name := mkIdent `EraseTarget\n" ++
      "  let literal := Syntax.mkNumLit (toString n)\n" ++
      "  `($name:ident $literal:num)\n" ++
      "theorem answer : True := by\n  have h := evidence 0\n  clear h\n" ++
      "  have h := evidence 1\n  exact h\n"
    let args := Json.mkObj [
      ("content", toJson source), ("ignore_imports", toJson false), ("reparse", toJson false),
      ("timeout_seconds", toJson (0.125 : Float))]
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
    let result ← (have2sorry base args (some token)).run.toBaseIO
    unless ← IO.ofExcept (← IO.wait watcher) do
      throw <| IO.userError "the erasure fixture never started printing an inferred type"
    let .error (.runtime "lean worker timeout after 0.125s" (some "LeanTimeout")) ← IO.ofExcept result
      | throw <| IO.userError "erasure did not return the deadline error after type printing"
    if ← (dir / "1").pathExists then
      throw <| IO.userError "erasure printed another inferred type after cancellation"

def eraseHaveSelection (env : Environment) : IO Unit := do
  let base ← initBase env
  let header := "import Init\n"
  let broken := "theorem broken : True := by\n  have h : _ := missingProof\n  exact True.intro\n"
  let good := "theorem good : True := by\n  have h : _ := True.intro\n  exact h\n"
  let result ← transform base have2sorry (header ++ broken ++ good)
  let content ← IO.ofExcept (result.getObjValAs? String "content")
  let messages ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
  unless content == header ++ broken ++ good.replace ": _ := True.intro" ": (True) := sorry" &&
      messages.warnings.any (fun w => (w.splitOn "its inferred type could not be recovered").length > 1) do
    throw <| IO.userError s!"an unresolved annotation prevented or corrupted another edit: {result}"

  let source := header ++ good ++ good.replace "good" "second"
  let selected ← transform base have2sorry source [("indices", toJson #[(-1 : Int)]), ("reparse", toJson false)]
  let expected := header ++ good ++ (good.replace "good" "second").replace ": _ := True.intro" ": (True) := sorry"
  unless (← output selected) == expected && !(← process base {} expected).hasErrors do
    throw <| IO.userError s!"a partial type edit ignored the selection or required a reparse: {selected}"
  let args := Json.mkObj [("content", toJson source), ("names", toJson #["missing"])]
  let .error (.user _) ← (have2sorry base args none).run | throw <| IO.userError "invalid selection was accepted"

def eraseWrittenMacroHaves (env : Environment) : IO Unit := do
  let base ← initBase env
  let start := "import Init\nmacro \"prove_claim \" n:ident \" from \" proof:term : command =>\n" ++
    "  `(theorem $n : True := $proof)\n"
  let claim := "prove_claim claim from by\n  have supplied : _ := True.intro\n  exact supplied\n"
  let expected := claim.replace ": _ := True.intro" ": (True) := sorry"
  let source := start ++ claim
  for fields in #[[], [("names", toJson #["claim"])], [("indices", toJson #[(-1 : Int)])]] do
    let result ← transform base have2sorry source fields
    unless (← output result) == start ++ expected do
      throw <| IO.userError s!"the have written in the macro invocation was not erased: {result}"

  let shared := "import Init\nmacro \"pair_claim \" a:ident b:ident \" from \" proof:term : command =>\n" ++
    "  `(section\n    theorem $a : True := $proof\n    theorem $b : True := by exact $proof\n  end)\n"
  let pair := claim.replace "prove_claim claim" "pair_claim first second"
  let single ← transform base have2sorry (shared ++ pair) [("names", toJson #["first"])]
  let warnings ← IO.ofExcept (single.getObjValAs? Msgs "tool_messages")
  unless (← output single) == shared ++ pair &&
      warnings.warnings.any (fun w => (w.splitOn "supplies another declaration").length > 1) do
    throw <| IO.userError s!"erasing a shared have changed an unselected theorem: {single}"
  let both ← transform base have2sorry (shared ++ pair) [("names", toJson #["first", "second"])]
  unless (← output both) == shared ++ pair.replace ": _ := True.intro" ": (True) := sorry" do
    throw <| IO.userError s!"consistent erasures at a shared macro argument were not coalesced: {both}"

  let fixed := "import Init\nmacro \"fixed_claim \" n:ident : command =>\n" ++
    "  `(theorem $n : True := by have h : True := True.intro; exact h)\nfixed_claim fixed\n"
  let kept ← transform base have2sorry fixed [("names", toJson #["fixed"])]
  unless (← output kept) == fixed do
    throw <| IO.userError s!"a generated have outside the invocation was modified: {kept}"

  let typed := "import Init\nmacro \"typed_claim \" a:ident b:ident arg:ident \" from \" proof:term : command =>\n" ++
    "  `(section\n    theorem $a ($arg : Nat) : True := $proof\n" ++
    "    theorem $b ($arg : Bool) : True := $proof\n  end)\n" ++
    "typed_claim first second input from by\n  have values := [input]\n  exact True.intro\n"
  let mixed ← transform base have2sorry typed
  let mixedWarnings ← IO.ofExcept (mixed.getObjValAs? Msgs "tool_messages")
  unless (← output mixed) == typed &&
      mixedWarnings.warnings.any (fun w => (w.splitOn "different inferred types").length > 1) do
    throw <| IO.userError s!"a shared binding with different inferred types was changed: {mixed}"

  let changing := "import Init\nsyntax \"branch_claim \" ident \" from \" term : command\nmacro_rules\n" ++
    "  | `(branch_claim $n from (have $h:ident : True := sorry; $rest:term)) =>\n" ++
    "    `(theorem $n : True ∧ True := ⟨trivial, trivial⟩)\n" ++
    "  | `(branch_claim $n from $proof) => `(theorem $n : True := $proof)\n" ++
    "branch_claim changing from (have h : True := trivial; h)\n"
  let changed ← transform base have2sorry changing
  let changedWarnings ← IO.ofExcept (changed.getObjValAs? Msgs "tool_messages")
  unless (← output changed) == changing &&
      changedWarnings.warnings.any (fun w => (w.splitOn "generated proofs were kept").length > 1) do
    throw <| IO.userError s!"a macro was allowed to change its emitted signature: {changed}"

def rewrittenNumeralTypes (env : Environment) : IO Unit := do
  let base ← initBase env
  let statement := "(1 : Int) - 2 ≠ 0"
  let proof := s!"(show {statement} from by decide)"
  let checkSignature := s!"\nexample : {statement} := answer\n"
  let source := s!"import Init\ndef answer := {proof}\n"
  let erased ← output (← transform base theorem2sorry source [("theorems_only", toJson false)])
  unless (erased.splitOn ":= sorry").length == 2 && !(← process base {} (erased ++ checkSignature)).hasErrors do
    throw <| IO.userError s!"erasing the body changed the inferred result type: {erased}"

  let source := s!"import Init\ntheorem answer : {statement} := by\n  have h := {proof}\n  exact h\n"
  let erased ← output (← transform base have2sorry source)
  unless (erased.splitOn ":= sorry").length == 2 && !(← process base {} (erased ++ checkSignature)).hasErrors do
    throw <| IO.userError s!"erasing the local proof changed its inferred type: {erased}"

  let source := "import Init\nnamespace Literals\nscoped notation \"✦\" => ((1 : Int) - 2)\n" ++
    "end Literals\nopen scoped Literals\ndef answer := ✦\n"
  let result ← transform base normalize source
    [("normalizations", toJson #["expand_scoped_notations", "expand_decl_names", "remove_opens"])]
  let normalized ← output result
  let stats ← IO.ofExcept (result.getObjVal? "normalize_stats")
  unless (← IO.ofExcept (stats.getObjValAs? Nat "expand_scoped_notations")) == 1 &&
      !(← process base {} (normalized ++ "example : answer = (-1 : Int) := rfl\n")).hasErrors do
    throw <| IO.userError s!"expanding scoped notation changed the inferred value: {result}"

def normalization (env : Environment) : IO Unit := do
  let base ← initBase env
  let source := "import Init\nnamespace A\ndef seven := 7\nend A\nopen A\ndef read := seven\n"
  let run (src : String) (passes : Array String) (failsafe := true) :=
    transform base normalize src [("normalizations", toJson passes), ("failsafe", toJson failsafe)]
  let failed ← run source #["remove_opens"] false
  let failedMsgs ← IO.ofExcept (failed.getObjVal? "lean_messages")
  unless !(← IO.ofExcept (failedMsgs.getObjValAs? (Array String) "errors")).isEmpty do
    throw <| IO.userError "removing open A should leave seven unresolved"
  let rolledBack ← run source #["remove_opens"]
  unless (← output rolledBack) == source && (← IO.ofExcept (rolledBack.getObjVal? "normalize_stats")) == Json.mkObj [] do
    throw <| IO.userError s!"failsafe lost the original source: {rolledBack}"
  let normalized ← run source #["remove_sections", "remove_opens", "expand_decl_names"]
  let repaired ← output normalized
  let expected := Json.mkObj [("remove_sections", toJson 2), ("remove_opens", toJson 1), ("expand_decl_names", toJson 1)]
  unless (← IO.ofExcept (normalized.getObjVal? "normalize_stats")) == expected do
    throw <| IO.userError s!"wrong pass counts: {normalized}"
  unless !(← process base {} (repaired ++ "example : read = 7 := rfl")).hasErrors do throw <| IO.userError repaired
  let docs := "import Init\n/-! Module -/\nopen _root_.Nat\nopen _root_.Nat\n/-- Claim -/\ntheorem yes : True := trivial\n"
  let docsResult ← run docs #["normalize_doc_comments", "normalize_module_comments", "remove_duplicates"]
  let docsExpected := docs.replace "/-!" "/-" |>.replace "/--" "/-" |>.replace "open _root_.Nat\nopen _root_.Nat" "open _root_.Nat"
  unless (← output docsResult) == docsExpected do throw <| IO.userError s!"{docsResult}"

  let notationSrc := "import Init\nnamespace Choice\nscoped notation \"SEVEN\" => (7 : Nat)\nend Choice\n" ++
    "open Choice\ndef a := SEVEN\ndef b := ( SEVEN )\n"
  let expanded ← run notationSrc #["remove_opens", "expand_scoped_notations", "expand_decl_names"]
  let expandedSrc ← output expanded
  let counts ← IO.ofExcept (expanded.getObjVal? "normalize_stats")
  unless (← IO.ofExcept (counts.getObjValAs? Nat "expand_scoped_notations")) == 2 &&
      !(← process base {} (expandedSrc ++ "example : a = 7 ∧ b = 7 := ⟨rfl, rfl⟩")).hasErrors do
    throw <| IO.userError s!"scoped notation lost its meaning: {expanded}"
  let noncomputableSource := "import Init\nnamespace Settings\nnoncomputable section\n" ++
    "def pick : Nat := Classical.choice (show Nonempty Nat from ⟨7⟩)\nend\nend Settings\n"
  let flattened ← run noncomputableSource #["remove_sections"]
  let flattenedSource ← output flattened
  unless (flattenedSource.splitOn "noncomputable section").length == 2 &&
      (← IO.ofExcept (flattened.getObjVal? "normalize_stats")) == Json.mkObj [("remove_sections", toJson 4)] &&
      !(← process base {} (flattenedSource ++ "example : Nat := Settings.pick\n")).hasErrors do
    throw <| IO.userError s!"namespace normalization lost the noncomputable declaration: {flattened}"

  let scopedOpen := "import Init\nnamespace V\ndef x := 7\nend V\nopen V in def read := x\n"
  let split ← run scopedOpen #["split_open_in_commands"]
  unless (← output split) == (scopedOpen.replace "open V in " "section\nopen V\n") ++ "end\n" do throw <| IO.userError s!"{split}"
  let invalid := Json.mkObj [("content", toJson source), ("normalizations", toJson #["typo"])]
  let .error (.user _) ← (normalize base invalid none).run | throw <| IO.userError "unrecognized pass accepted"
  let badTarget := Json.mkObj [("content", toJson source), ("target", toJson "def")]
  let .error (.user _) ← (theorem2lemma base badTarget none).run | throw <| IO.userError "invalid target accepted"

def normalizationNotationCancellation (env : Environment) : IO Unit := do
  let base ← initBase env
  let base ← loadStrictHeaders base {} #["import Lean\n"]
  IO.FS.withTempDir fun dir => do
    let source := "import Lean\nopen Lean PrettyPrinter.Delaborator\n" ++
      "def ExpansionTarget (n : Nat) : Nat := n\n" ++
      "@[delab app.ExpansionTarget] def traceExpansion : Delab := do\n" ++
      "  let some n := ← Meta.getNatValue? (← SubExpr.getExpr).appArg! | failure\n" ++
      s!"  let dir : System.FilePath := {reprStr dir.toString}\n" ++
      "  IO.FS.writeFile (dir / toString n) \"started\"\n" ++
      "  if n == 0 then\n" ++
      "    for _ in [0:5000] do\n" ++
      "      if ← (dir / \"resume\").pathExists then break\n" ++
      "      IO.sleep 2\n" ++
      "  let name := mkIdent `ExpansionTarget\n" ++
      "  let literal := Syntax.mkNumLit (toString n)\n" ++
      "  `($name:ident $literal:num)\n" ++
      "namespace TracedNotation\nscoped prefix:max \"◇ \" => ExpansionTarget\n" ++
      "end TracedNotation\nopen scoped TracedNotation\n" ++
      "def values : List Nat := [◇ 0, ◇ 1]\n"
    let args := Json.mkObj [("content", toJson source), ("ignore_imports", toJson false),
      ("normalizations", toJson #["expand_scoped_notations"]),
      ("timeout_seconds", toJson (0.125 : Float))]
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
    let result ← (normalize base args (some token)).run.toBaseIO
    unless ← IO.ofExcept (← IO.wait watcher) do
      throw <| IO.userError "normalization did not start rendering the first scoped notation"
    if ← (dir / "1").pathExists then
      throw <| IO.userError "normalization rendered another scoped notation after cancellation"
    let .error (.runtime "lean worker timeout after 0.125s" (some "LeanTimeout")) ←
      IO.ofExcept result | throw <| IO.userError "normalization did not return the deadline error"

def normalizationNameScopes (env : Environment) : IO Unit := do
  let base ← initBase env
  let source := "import Init\nnamespace Values\ndef gift : Nat × Nat := (7, 9)\n" ++
    "def «match» := 5\nend Values\nsection\nopen Values (gift «match»)\n" ++
    "local notation \"Values.gift\" => (42, 44)\ndef direct := gift\n" ++
    "def keyword := «match»\nend\nnamespace Outer.Values\n" ++
    "def gift : Nat × Nat := (99, 100)\nend Outer.Values\nnamespace Outer\n" ++
    "open _root_.Values renaming gift → reward\ndef paired := reward\n" ++
    "def projected (Values : Nat) := reward.snd\nend Outer\nnamespace Selector\n" ++
    "export Values (gift)\ndef exported := gift\nend Selector\n"
  let reader := "example : direct.1 = 7 ∧ keyword = 5 := ⟨rfl, rfl⟩\n" ++
    "example : Outer.paired.1 = 7 ∧ Outer.projected 0 = 9 := ⟨rfl, rfl⟩\n" ++
    "example : Selector.exported.2 = 9 := rfl\n"
  for removeOpens in [false, true] do
    let passes := if removeOpens then
        #["expand_decl_names", "expand_scoped_notations", "remove_opens"]
      else #["expand_decl_names"]
    let result ← transform base normalize source [("normalizations", toJson passes)]
    let rendered ← output result
    let stats ← IO.ofExcept (result.getObjVal? "normalize_stats")
    let expanded := (stats.getObjValAs? Nat "expand_decl_names").toOption.getD 0
    let checked ← process base {} (rendered ++ reader)
    unless expanded == 5 && !checked.hasErrors &&
        (rendered.splitOn "def direct := Values.«gift»").length == 2 &&
        (rendered.splitOn "def projected (Values : Nat) := _root_.Values.gift.snd").length == 2 &&
        (rendered.splitOn "export Values (gift)").length == 2 &&
        ((rendered.splitOn "open Values (gift «match»)").length == 2) == !removeOpens do
      throw <| IO.userError s!"normalizing scoped names changed the proof: {result}\n{(← checked.leanMessages).errors}"

def normalizationScopes (env : Environment) : IO Unit := do
  let base ← initBase env
  let run (source : String) (passes : Array String) :=
    transform base normalize source [("normalizations", toJson passes)]
  let group := "namespace Ω\nopen _root_.Nat\nopen _root_.Nat\n"
  let source := "import Init\n" ++ group ++ "def first := succ 0\nend Ω\n" ++ group ++
    "def second := succ first\nend Ω\n"
  let dedup ← run source #["remove_duplicates"]
  let expected := source.replace "open _root_.Nat\nopen _root_.Nat\n" "open _root_.Nat\n"
  unless (← output dedup) == expected &&
      (← IO.ofExcept (dedup.getObjVal? "normalize_stats")) == Json.mkObj [("remove_duplicates", toJson 2)] do
    throw <| IO.userError s!"duplicate removal changed the scope of a declaration: {dedup}"

  let disabled := "set_option autoImplicit false\n"
  let enabled := "set_option autoImplicit true\n"
  let options := "import Init\n" ++ disabled ++ disabled ++ enabled ++
    "def before (x : α) := x\n" ++ disabled ++ "def after := 1\n"
  let optionResult ← run options #["remove_duplicates"]
  unless (← output optionResult) == options.replace (disabled ++ disabled) disabled do
    throw <| IO.userError s!"the later option setting must take effect: {optionResult}"
  let reopened := "import Init\nnamespace Ω\ndef first := 1\nend Ω\nnamespace Ω\ndef second := 2\nend Ω\n"
  unless (← output (← run reopened #["remove_duplicates"])) == reopened do
    throw <| IO.userError "deduplication silently moved the second declaration to the root namespace"
  let nested := "import Init\nnamespace A.A\ndef deep := 8\nend A.A\nopen A\nopen A\ndef value := deep\nopen _root_.Nat\nopen _root_.Nat\n"
  let dedup ← run nested #["remove_duplicates"]
  unless (← output dedup) == nested.replace "open _root_.Nat\nopen _root_.Nat\n" "open _root_.Nat\n" do
    throw <| IO.userError s!"two opens with the same spelling resolved to different namespaces: {dedup}"
  let invalid := "import Init\nopen NoSuchNamespace\nopen NoSuchNamespace\n"
  let rejected ← run invalid #["remove_duplicates"]
  let msgs ← IO.ofExcept (rejected.getObjValAs? Msgs "lean_messages")
  unless (← IO.ofExcept (rejected.getObjValAs? String "content")) == invalid && msgs.errors.size == 2 do
    throw <| IO.userError s!"duplicate removal swallowed a diagnostic: {rejected}"
  let noBody := "import Init\nopen Nat in open List\ndef untouched := 0\n"
  unless (← output (← run noBody #["remove_opens"])) == noBody.replace "open Nat in open List\n" "" do
    throw <| IO.userError "an inner open escaped into the rest of the file"

  let header := "import Init\nset_option autoImplicit false\n"
  let guardCmd := "set_option autoImplicit true in\n"
  let body := "open Nat in\ndef keep (x : α) := x\n"
  for outer in ["", "open List in\nopen Option in\n"] do
    let result ← run (header ++ outer ++ guardCmd ++ body) #["remove_opens"]
    let msgs ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
    let line := if outer.isEmpty then 4 else 6
    unless (← output result) == header ++ guardCmd ++ body &&
        msgs.warnings.any (fun w => (w.splitOn s!"line {line})").length == 2) do
      throw <| IO.userError s!"expected to retain the command-local option and report the nested open: {result}"
    let stats := if outer.isEmpty then Json.mkObj [] else Json.mkObj [("remove_opens", toJson 1)]
    unless (← IO.ofExcept (result.getObjVal? "normalize_stats")) == stats do
      throw <| IO.userError s!"wrong count for the removable outer chain: {result}"

  let raw := "import Init\n/- a comment\n\n\nwith paragraphs -/\ndef text := \"α\n\n\nβ\"\n"
  unless (← output (← run raw #[])) == raw do throw <| IO.userError "no-op normalization rewrote a string or comment"
  let original := raw ++ "open Nat\ndef one := succ 0"
  let rollback ← run original #["remove_opens"]
  unless (← output rollback) == original &&
      (← IO.ofExcept (rollback.getObjVal? "normalize_stats")) == Json.mkObj [] do
    throw <| IO.userError s!"failed normalization did not return the original source: {rollback}"

def normalizationLocalSettings (env : Environment) : IO Unit := do
  let base ← initBase env
  let preamble := "import Init\nclass Weight where\n  value : Nat\n" ++
    "instance (priority := low) outer : Weight := ⟨2⟩\n"
  let other := "namespace Independent\ndef witness := 11\nend Independent\n"
  let flattened := "def Independent.witness := 11\n"
  let block (setting localBody ambientBody : String) :=
    "namespace Trial.Inner\nsection Local\n" ++ setting ++ localBody ++
      "end Local\n" ++ ambientBody ++ "end Inner\nend Trial\n"
  let localValue := "def chosen := Weight.value\n"
  let ambientValue := "def ambient := Weight.value\n"
  let weightReader := "example : Trial.Inner.chosen = 7 ∧ Trial.Inner.ambient = 2 := ⟨rfl, rfl⟩\n"
  for (definitions, kept, reader) in [
      ("notation (priority := low) \"LEVEL\" => (2 : Nat)\n",
        block "local notation (priority := high) \"LEVEL\" => (7 : Nat)\n"
          "def chosen := LEVEL\n" "def ambient := LEVEL\n", weightReader),
      ("", block "local instance inner : Weight := ⟨7⟩\n" localValue ambientValue, weightReader),
      ("def preferred : Weight := ⟨7⟩\n",
        block "attribute [local instance] preferred\n" localValue ambientValue, weightReader),
      ("", block "@[local instance] def preferred : Weight := ⟨7⟩\n"
          localValue ambientValue, weightReader),
      ("", block "instance : Weight := ⟨7⟩\n" localValue ambientValue,
        "example : Trial.Inner.chosen = 7 ∧ Trial.Inner.ambient = 7 := ⟨rfl, rfl⟩\n"),
      ("", block "set_option autoImplicit false\n" "def chosen := 7\n"
          "def ambient (a : α) := a\n", "example : Trial.Inner.ambient true = true := rfl\n")] do
    let source := preamble ++ definitions ++ kept ++ other
    let expected := preamble ++ definitions ++ kept ++ flattened
    for passes in [#["remove_sections"], #["remove_sections", "remove_opens"]] do
      let result ← transform base normalize source [("normalizations", toJson passes)]
      let text ← output result
      unless text == expected && (← IO.ofExcept (result.getObjVal? "normalize_stats")) ==
          Json.mkObj [("remove_sections", toJson 2)] &&
          !(← process base {} (text ++ reader)).hasErrors do
        throw <| IO.userError s!"an independent block or a local setting changed incorrectly: {result}"

def normalizationValueFailsafe (env : Environment) : IO Unit := do
  let base ← initBase env
  let header := "import Init\nclass Weight where\n  value : Nat\n" ++
    "instance (priority := low) outer : Weight := ⟨2⟩\n" ++
    "namespace Bonus\nscoped instance inner : Weight := ⟨7⟩\nend Bonus\n"
  let opening := "open scoped Bonus\n"
  let passes := #["expand_decl_names", "expand_scoped_notations", "remove_sections", "remove_opens"]
  let removeOpens := #["remove_opens"]
  let wrapped := "macro \"asWritten \" inner:command : command => pure inner\n"
  let quoted := "macro \"defineWeight \" name:ident : command => `(def $name : Nat := Weight.value)\n"
  for (normalizations, macroSource, decl, name, witness) in [
      (passes, "", "def chosen := Weight.value", "chosen", "example : chosen = 2 := rfl\n"),
      (passes, "", "theorem statement : Weight.value = Weight.value := rfl", "statement",
        "example : (2 : Nat) = 2 := statement\n"),
      (removeOpens, quoted, "defineWeight chosen", "chosen", "example : chosen = 2 := rfl\n"),
      (removeOpens, wrapped, "asWritten theorem generated : Weight.value = Weight.value := rfl", "generated",
        "example : (2 : Nat) = 2 := generated\n"),
      (removeOpens, wrapped, "asWritten opaque hidden : Nat := Weight.value", "hidden",
        "example : Nat := hidden\n"),
      (removeOpens, wrapped, "asWritten axiom generated : Weight.value = Weight.value", "generated",
        "example : (2 : Nat) = 2 := generated\n"),
      (removeOpens, wrapped, "asWritten inductive GeneratedBox where | pack : Fin Weight.value → GeneratedBox",
        "GeneratedBox", "example : Fin 2 → GeneratedBox := GeneratedBox.pack\n"),
      (removeOpens, wrapped, "asWritten private def hidden : Nat := Weight.value\ndef exported := hidden",
        "hidden", "example : exported = 2 := rfl\n")] do
    let source := header ++ macroSource ++ opening ++ decl
    let run (failsafe : Bool) := transform base normalize source
      [("normalizations", toJson normalizations), ("failsafe", toJson failsafe)]
    let guarded ← run true
    let messages ← IO.ofExcept (guarded.getObjValAs? Msgs "tool_messages")
    unless (← output guarded) == source && (← IO.ofExcept (guarded.getObjVal? "normalize_stats")) ==
        Json.mkObj [] && messages.warnings.any (fun msg => msg.startsWith "normalization changed" &&
          ((msg.splitOn s!"'{name}'").length > 1 || (msg.splitOn s!"'{name}.").length > 1)) do
      throw <| IO.userError s!"failsafe missed the changed declaration: {guarded}"
    let unchecked ← run false
    let edited ← output unchecked
    unless (← IO.ofExcept (unchecked.getObjVal? "normalize_stats")) ==
        Json.mkObj [("remove_opens", toJson 1)] && !(← process base {} (edited ++ witness)).hasErrors do
      throw <| IO.userError s!"the explicit no-failsafe request did not remove the open: {unchecked}"

def normalizationGeneratedNames (env : Environment) : IO Unit := do
  let base ← initBase env
  let source := "import Init\nmacro \"asWritten \" inner:command : command => pure inner\n" ++
    "namespace Generated\nasWritten def value : Nat := 7\nasWritten theorem witness : True := trivial\n" ++
    "end Generated\nnamespace Independent\ndef value : Nat := 3\nend Independent\n"
  let expected := source.replace "namespace Independent\ndef value : Nat := 3\nend Independent\n"
    "def Independent.value : Nat := 3\n"
  let consumer := "example : Generated.value = 7 ∧ Independent.value = 3 := ⟨rfl, rfl⟩\n" ++
    "example : True := Generated.witness\n"
  let result ← transform base normalize source [("normalizations", toJson #["remove_sections"])]
  let edited ← output result
  unless edited == expected && (← IO.ofExcept (result.getObjVal? "normalize_stats")) ==
      Json.mkObj [("remove_sections", toJson 2)] && !(← process base {} (edited ++ consumer)).hasErrors do
    throw <| IO.userError s!"normalization changed a generated name or kept an independent namespace: {result}"

def normalizationDiagnosticFailsafe (env : Environment) : IO Unit := do
  let base ← initBase env
  let header := "import Init\n"
  let body := "namespace Ω\ndef present := 7\nend Ω\n"
  let invalidOpen := "open MissingNormalizeNamespace\n"
  let invalidCheck := "#check missingNormalizeName\n"
  let source := header ++ (body.replace "end Ω" "#check present\nend Ω") ++ invalidOpen
  let run (source : String) (failsafe := true) :=
    transform base normalize source
      [("normalizations", toJson #["remove_sections", "remove_opens"]), ("failsafe", toJson failsafe)]
  let original ← process base {} source
  let originalMessages ← original.leanMessages
  let guarded ← run source
  let guardedSource ← IO.ofExcept (guarded.getObjValAs? String "content")
  let guardedMessages ← IO.ofExcept (guarded.getObjValAs? Msgs "lean_messages")
  let warnings ← IO.ofExcept (guarded.getObjValAs? Msgs "tool_messages")
  unless originalMessages.errors.size == 1 && guardedSource == source &&
      guardedMessages.errors == originalMessages.errors &&
      warnings.warnings.any (·.startsWith "normalization introduced errors") &&
      (← IO.ofExcept (guarded.getObjVal? "normalize_stats")) == Json.mkObj [] do
    throw <| IO.userError s!"failsafe accepted a changed diagnostic: {guarded}"
  let unchecked ← run source false
  let uncheckedMessages ← IO.ofExcept (unchecked.getObjValAs? Msgs "lean_messages")
  unless uncheckedMessages.errors.size == 1 && uncheckedMessages.errors != originalMessages.errors &&
      (← IO.ofExcept (unchecked.getObjVal? "normalize_stats")) ==
        Json.mkObj [("remove_sections", toJson 2), ("remove_opens", toJson 1)] do
    throw <| IO.userError s!"explicitly unguarded normalization did not run both passes: {unchecked}"

  -- The matching diagnostic survives a namespace edit and then removal of the preceding open.
  let shifted ← run (header ++ "open Nat\n" ++ body ++ invalidCheck)
  let shiftedSource ← IO.ofExcept (shifted.getObjValAs? String "content")
  let shiftedMessages ← IO.ofExcept (shifted.getObjValAs? Msgs "lean_messages")
  unless shiftedSource == header ++ "def Ω.present := 7\n" ++ invalidCheck &&
      shiftedMessages.errors.size == 1 do
    throw <| IO.userError s!"failsafe rejected a surviving diagnostic: {shifted}"
  let resolved ← run (header ++ invalidOpen ++ body)
  unless (← output resolved) == header ++ "def Ω.present := 7\n" do
    throw <| IO.userError s!"failsafe rejected removal of a diagnostic: {resolved}"

  let good := "#check Nat\n"
  let before ← process base {} (header ++ invalidCheck ++ good)
  let split := header.utf8ByteSize + invalidCheck.utf8ByteSize
  let edits : Array Edit := #[
    { start := header.utf8ByteSize, stop := split, text := good },
    { start := split, stop := split + good.utf8ByteSize, text := invalidCheck }]
  let after ← process base {} (applyEdits before.content edits)
  let beforeMessages ← before.leanMessages
  let afterMessages ← after.leanMessages
  unless beforeMessages.errors.size == 1 && afterMessages.errors.size == 1 &&
      !(← preservesErrors before after #[edits]) do
    throw <| IO.userError "an identical error at a replacement site matched a removed diagnostic"

  let prepend := "-- a new α comment\n"
  let firstStage : Array Edit := #[{start := 0, stop := 0, text := prepend}]
  let headerEnd := prepend.utf8ByteSize + header.utf8ByteSize
  let secondStage : Array Edit := #[{start := headerEnd, stop := headerEnd, text := "-- another β comment\n"}]
  let shifted ← process base {} (applyEdits (applyEdits before.content firstStage) secondStage)
  let repeatCheckDiagnostic (p : Processed) : Processed :=
    { p with cmds := p.cmds.map fun cmd => { cmd with messages := cmd.messages ++ cmd.messages } }
  let repeatedBefore := repeatCheckDiagnostic before
  let repeatedAfter := repeatCheckDiagnostic shifted
  let stages := #[firstStage, secondStage]
  unless (← preservesErrors repeatedBefore repeatedAfter stages) &&
      (← preservesErrors repeatedBefore shifted stages) &&
      !(← preservesErrors before repeatedAfter stages) do
    throw <| IO.userError "identical diagnostics at a shifted byte position did not retain their count"

def commandLocalOpens (env : Environment) : IO Unit := do
  let base ← initBase env
  let header := "import Init\n"
  let run (source : String) (passes : Array String) :=
    transform base normalize source [("normalizations", toJson passes)]
  let split := #["split_open_in_commands"]
  let source := header ++
    "namespace Levels\ndef next := Nat.succ\nend Levels\n" ++
    "open Levels /- before -/ in -- α\nopen Nat in def first := next (succ 0) -- explanation\n" ++
    "open Nat in /-- Second value. -/\ndef second := succ 3\n" ++
    "/-- Combined value. -/\ndef third := first + second\n"
  let result ← run source split
  let rewritten ← output result
  let counts ← IO.ofExcept (result.getObjVal? "normalize_stats")
  unless counts == Json.mkObj [("split_open_in_commands", toJson 3)] &&
      (rewritten.splitOn "section\n").length == 3 &&
      (rewritten.splitOn "/- before -/").length == 2 && (rewritten.splitOn "-- α").length == 2 &&
      (rewritten.splitOn "-- explanation\nend\nsection\n").length == 2 &&
      (rewritten.splitOn "end\n/-- Combined value. -/").length == 2 do
    throw <| IO.userError s!"scoped opens lost their boundaries or comments: {result}"
  let reader := "example : first = 2 ∧ second = 4 ∧ third = 6 := ⟨rfl, rfl, rfl⟩\n"
  unless !(← process base {} (rewritten ++ reader)).hasErrors do throw <| IO.userError rewritten
  unless (← output (← run rewritten split)) == rewritten do throw <| IO.userError "split changed on a second pass"

  let adjacent := header ++ "  open Nat in def a := succ 0 /- adjacent -/ def b := a"
  let later ← output (← run adjacent split)
  unless (later.splitOn "/- adjacent -/").length == 2 &&
      !(← process base {} (later ++ "example : b = 1 := rfl\n")).hasErrors do
    throw <| IO.userError s!"an adjacent command was lost: {later}"
  let final := header ++ "open Nat in /-- Final value. -/\ndef value := succ 0 -- final comment"
  let closed ← output (← run final split)
  unless closed.endsWith "def value := succ 0 -- final comment\nend\n" do
    throw <| IO.userError s!"a trailing line comment swallowed the section end: {closed}"

  -- An option around an open still owns its body. It must not be pulled out with a nested open.
  let guarded := header ++ "set_option autoImplicit false in open Nat in def guarded := succ 2\n"
  let unchanged ← run guarded split
  unless (← output unchanged) == guarded && (← IO.ofExcept (unchanged.getObjVal? "normalize_stats")) == Json.mkObj [] do
    throw <| IO.userError s!"split crossed an enclosing option: {unchanged}"

  let fixture := header ++ "class Rating where\n  score : Nat\ninstance (priority := low) : Rating := ⟨2⟩\n" ++
    "namespace Bonus\nscoped instance (priority := high) : Rating := ⟨7⟩\nend Bonus\n"
  let proof := "open scoped Bonus in def inside := Rating.score\ndef outside := Rating.score\n"
  let normalized ← output (← run (fixture ++ proof) split)
  let values := "example : inside = 7 ∧ outside = 2 := ⟨rfl, rfl⟩\n"
  unless !(← process base {} (normalized ++ values)).hasErrors do
    throw <| IO.userError s!"a local instance escaped its declaration: {normalized}"

  let emptySection := "section Other\ndef untouched := 2\nend Other\n"
  let bounded := "section WithOpen\nopen Nat\ndef next := succ 2\nend WithOpen\n"
  let simplified ← run (header ++ bounded ++ emptySection) #["remove_sections"]
  unless (← output simplified) == header ++ bounded ++ "def untouched := 2\n" &&
      (← IO.ofExcept (simplified.getObjVal? "normalize_stats")) == Json.mkObj [("remove_sections", toJson 2)] do
    throw <| IO.userError s!"section removal lost an open's boundary: {simplified}"

  let passes := #["expand_decl_names", "remove_sections", "remove_opens"]
  let flat ← run (header ++ bounded) passes
  let flatSrc ← output flat
  let stats ← IO.ofExcept (flat.getObjVal? "normalize_stats")
  unless (stats.getObjValAs? Nat "remove_sections").toOption == some 2 &&
      (stats.getObjValAs? Nat "remove_opens").toOption == some 1 &&
      !(← process base {} (flatSrc ++ "example : next = 3 := rfl\n")).hasErrors &&
      (← output (← run flatSrc passes)) == flatSrc do
    throw <| IO.userError s!"removing the open should also remove its section: {flat}"

  let quotes := header ++ "namespace Values\ndef value : Nat := 5\nend Values\n" ++
    "section Expired\nopen List\nend Expired\n" ++
    "open Values in\nmacro \"five\" : term => `(value)\n"
  let result ← run quotes (passes.push "expand_scoped_notations")
  let text ← output result
  let stats ← IO.ofExcept (result.getObjVal? "normalize_stats")
  let checked ← process base {} (text ++ "example : five = 5 := rfl\n")
  unless !checked.hasErrors && (stats.getObjValAs? Nat "remove_opens").toOption == some 1 &&
      (stats.getObjValAs? Nat "remove_sections").toOption == some 4 &&
      (text.splitOn "open Values in").length == 2 && (text.splitOn "open List").length == 1 do
    throw <| IO.userError s!"normalization changed a quotation's scope: {result}"

def namespaceOpens (env : Environment) : IO Unit := do
  let base ← initBase env
  let run (source : String) := transform base normalize source [("normalizations", toJson #["remove_sections"])]
  let root := "import Init\nnamespace Other\ndef weight := 2\nend Other\n"
  let block := "namespace Trial\nnamespace Choices\ndef weight := 7\nend Choices\n" ++
    "namespace Inner\nopen Choices (weight)\ndef chosen := weight\nend Inner\nend Trial\n"
  let proof := "example : Trial.Inner.chosen = 7 ∧ Other.weight = 2 := ⟨rfl,rfl⟩\n"
  let selected ← run (root ++ block)
  unless (← output selected) == "import Init\ndef Other.weight := 2\n" ++ block &&
      (← IO.ofExcept (selected.getObjVal? "normalize_stats")) == Json.mkObj [("remove_sections", toJson 2)] &&
      !(← process base {} ((← output selected) ++ proof)).hasErrors do
    throw <| IO.userError s!"a relative open resolved against the wrong namespace: {selected}"

  let header := "import Init\n"
  let inside := "namespace A.B\nsection Mid\nopen Nat (succ)\ndef x := succ 0\nend Mid\n"
  for close in ["end A.B\n", "end B\nend A\n"] do
    let source := header ++ inside ++ close
    let result ← run source
    unless (← output result) == source && (← IO.ofExcept (result.getObjVal? "normalize_stats")) == Json.mkObj [] do
      throw <| IO.userError s!"normalization lost a delimiter from a dotted namespace: {result}"

  let inner := "section Inner\nopen Nat (succ)\ndef next := succ 0\nend Inner\n"
  let nested := header ++ "section Outer\n" ++ inner ++ "section Spare\ndef other := 2\nend Spare\nend Outer\n"
  let result ← run nested
  unless (← output result) == header ++ inner ++ "def other := 2\n" &&
      (← IO.ofExcept (result.getObjVal? "normalize_stats")) == Json.mkObj [("remove_sections", toJson 4)] do
    throw <| IO.userError s!"an independent section was kept alongside the open: {result}"

  let sharedEnd := "section Outer.Inner\nsection Local\nopen Nat\ndef x := succ 0\nend Inner.Local\nend Outer\n"
  let shared ← run (header ++ sharedEnd)
  unless (← output shared) == header ++ sharedEnd && (← IO.ofExcept (shared.getObjVal? "normalize_stats")) == Json.mkObj [] do
    throw <| IO.userError s!"a compound end closes both the open's section and part of a dotted section: {shared}"


end Tests
