import EurekaEngine.Check

open Lean EurekaEngine

namespace Tests

def checkOptions : IO Unit := do
  let args := Json.mkObj [
    ("verbosity", toJson 2),
    ("delab_options", Json.mkObj [("pp.explicit", toJson false)]),
    ("global_options", Json.mkObj [("maxRecDepth", toJson 512)]),
    ("run_env_linters", toJson true), ("ignore_imports", toJson false)]
  let .ok configured ← (CommonArgs.parse args).run | throw <| IO.userError "valid check options rejected"
  let cfg := configured.toConfig none
  unless cfg.runEnvLinters && !cfg.ignoreImports && maxRecDepth.get cfg.globalOptions == 512 do
    throw <| IO.userError "check did not pass frontend options through"
  let .ok defaults ← (CommonArgs.parse (Json.mkObj [])).run | throw <| IO.userError "missing defaults"
  unless defaults.timeoutSeconds == 120 && defaults.ignoreImports && !defaults.runEnvLinters do
    throw <| IO.userError "default check settings changed"
  for (verbosity, binders, fullNames) in [(0, false, false), (1, true, false), (2, true, true)] do
    let opts := ({ defaults with verbosity } : CommonArgs).ppOptions
    unless opts.getBool `pp.funBinderTypes false == binders && opts.getBool `pp.fullNames false == fullNames do
      throw <| IO.userError s!"incorrect pretty-printer preset at verbosity {verbosity}"
  unless !(configured.ppOptions.getBool `pp.explicit true) && configured.ppOptions.getBool `pp.fullNames false do
    throw <| IO.userError "explicit printer override must take precedence over verbosity"

def deadlines : IO Unit := do
  for (seconds, expected) in [(120.0, "120.0"), (2.5, "2.5"), (0.007, "0.007"),
      (0.0704, "0.07"), (0.0001, "0.0"), (1.9999, "2.0"), (9.9994, "9.999")] do
    let actual := formatSeconds seconds
    unless actual == expected do
      throw <| IO.userError s!"timeout {seconds}: expected {expected}, got {actual}"

def checkDiagnostics (base : BaseEnv) : IO Unit := do
  let run (src : String) (options : List (String × Json) := []) := do
    let args := Json.mkObj (("content", toJson src) :: options)
    let .ok row ← (check base args none).run | throw <| IO.userError s!"check rejected {args}"
    let okay ← IO.ofExcept (row.getObjValAs? Bool "okay")
    let failed ← IO.ofExcept (row.getObjValAs? (Array String) "failed_declarations")
    let tool ← IO.ofExcept (row.getObjValAs? Msgs "tool_messages")
    let lean ← IO.ofExcept (row.getObjValAs? Msgs "lean_messages")
    return (okay, failed, tool, lean)
  -- Supply a small #lint command in the core environment so its diagnostic is deterministic.
  let implicitArg := "import Init\nmacro \"#lint\" : command => `(#check Nat.succ)\n" ++
    "theorem identity_claim (x : α) : x = x := rfl"
  let cases : List (List (String × Json) × Bool × Bool) := [
    ([], true, false), ([("run_env_linters", toJson true)], true, true),
    ([("mathlib_options", toJson true)], false, true),
    ([("mathlib_options", toJson true), ("global_options", Json.mkObj [("autoImplicit", toJson true)])], true, true)]
  for (options, accepted, linted) in cases do
    let (okay, failed, _, lean) ← run implicitArg options
    let lintMessage := lean.warnings.any fun msg => (msg.splitOn "Nat.succ").length > 1
    let expectedFailed := if accepted then #[] else #["identity_claim"]
    unless okay == accepted && failed == expectedFailed && lean.errors.isEmpty == accepted && lintMessage == linted do
      throw <| IO.userError s!"wrong elaboration or linter result for {Json.mkObj options}: {failed}, {repr lean}"

  let src := "import Init\nnamespace D\naxiom extra : True\ntheorem assumed : True := extra\n" ++
    "theorem t (n : Nat) : n = n := by sorry\ntheorem term : False := sorry\n" ++
    "unsafe def fast (n : Nat) := n\ntheorem good : True := trivial\nend D"
  let (okay, failed, tool, lean) ← run src
  unless okay && lean.errors.isEmpty && failed == #["D.assumed", "D.t", "D.term", "D.fast"] do
    throw <| IO.userError s!"wrong proof validation result: {failed}, {repr lean}"
  unless tool.warnings == #["In 'D.assumed': Axiom 'D.extra' is not in the allowed set of standard axioms",
      "Declaration 'D.t' is incomplete (uses 'sorry' or has errors)",
      "Declaration 'D.term' is incomplete (uses 'sorry' or has errors)", "Unsafe function 'D.fast' detected"] do
    throw <| IO.userError s!"missing declaration diagnostics: {tool.warnings}"
  unless tool.infos == #["-:5:34: info: unsolved goals at sorry:\nn : Nat\n⊢ n = n",
                         "-:6:24: info: unsolved goals at sorry:\n⊢ False"] do
    throw <| IO.userError s!"wrong goal locations, duplicates or missing local context: {tool.infos}"

  let src := "import Init\nnamespace D\ntheorem bad : False := by exact True.intro\ntheorem good : True := trivial\nend D"
  let (okay, failed, tool, lean) ← run src [("names", toJson #["good"])]
  unless okay && failed.isEmpty && tool.isEmpty && lean.isEmpty do
    throw <| IO.userError s!"unselected broken proof leaked into result: {repr tool}, {repr lean}"
  let (okay, failed, tool, lean) ← run src [("indices", toJson #[0])]
  unless !okay && failed == #["D.bad"] && !lean.errors.isEmpty &&
      tool.infos == #["-:3:26: info: unsolved goals at error:\n⊢ False"] do
    throw <| IO.userError s!"selected error lost its goal: {failed}, {repr tool}, {repr lean}"

  let sourceWithImport := "import MissingForProofCheck\ntheorem independent : True := trivial"
  let (okay, failed, tool, lean) ← run sourceWithImport
  unless okay && failed.isEmpty && lean.errors.isEmpty && tool.infos == #[
      "The imports did not match the environment's default header; the default header was substituted (ignore_imports=true)"] do
    throw <| IO.userError s!"default import substitution was not reported: {repr tool}, {repr lean}"

  let tk ← IO.CancelToken.new
  tk.set
  let .error (.runtime "lean worker timeout after 0.125s" (some "LeanTimeout")) ←
    (runProcess base { cancelTk? := some tk } src 0.125).run
    | throw <| IO.userError "pre-cancelled elaboration did not return the requested deadline"

def importHandling (base : BaseEnv) : IO Unit := do
  let body := "def SelectedEnv := Lean.Environment\n"
  let source := "import Lean.Environment\n" ++ body
  let missing := "import EurekaTestMissingHeader\n"
  let loaded ← loadStrictHeaders base {} #[source, missing, source]
  unless loaded.strictHeaders.size == 2 do throw <| IO.userError "duplicate imports loaded twice"
  let strict ← process loaded { ignoreImports := false } source
  unless !strict.headerSubstituted && strict.content == source && !strict.hasErrors &&
      strict.importEnv.contains ``Lean.Environment && strict.state.env.contains `SelectedEnv do
    throw <| IO.userError s!"strict imports did not elaborate the submitted source: {repr (← strict.leanMessages)}"

  let substituted ← process base {} source
  unless substituted.headerSubstituted && substituted.content == base.headerText ++ "\n" ++ body &&
      !substituted.importEnv.contains ``Lean.Environment && substituted.hasErrors do
    throw <| IO.userError "the default import policy used an environment from a previous request"

  let rejected ← process loaded { ignoreImports := false } missing
  let messages ← rejected.leanMessages
  unless !rejected.headerSubstituted && rejected.content == missing && rejected.hasErrors &&
      messages.errors.any (fun message => (message.splitOn "EurekaTestMissingHeader").length > 1) do
    throw <| IO.userError s!"missing strict import did not identify its module: {repr messages}"

end Tests
