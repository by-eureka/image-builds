import EurekaEngine.Lemmas

open Lean EurekaEngine

namespace Tests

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
  for reconstruct in [false, true] do
    let unnamed := prelude ++ "theorem p (a : Prop) : a → a := by\n  intro\n  sorry"
    let args := Json.mkObj [("content", toJson unnamed), ("reconstruct_callsite", toJson reconstruct)]
    let .ok r ← (sorry2lemma base args none).run | throw <| IO.userError "could not lift an unnamed hypothesis"
    let tool ← IO.ofExcept (r.getObjVal? "tool_messages")
    let errors ← IO.ofExcept (tool.getObjValAs? (Array String) "errors")
    let src ← IO.ofExcept (r.getObjValAs? String "content")
    unless !errors.isEmpty == reconstruct && ((src.splitOn "try using p.sorried").length > 1) == reconstruct do
      throw <| IO.userError s!"wrong diagnostics for the unnamed binder: {errors}"
  let bad := "theorem broken : True := doesNotExist"
  let (holes, _) ← run sorry2lemma bad [("extract_sorries", toJson false)]
  unless holes == #["broken.unsolved"] do throw <| IO.userError s!"missing synthetic error site: {holes}"

end Tests
