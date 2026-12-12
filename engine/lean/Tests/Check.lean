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

def frontendDeadlines (base : BaseEnv) : IO Unit := do
  let expired ← IO.CancelToken.new
  expired.set
  let .error (.runtime "lean worker timeout after 1.0s" (some "LeanTimeout")) ←
    (runProcess base { cancelTk? := some expired, elaborate := false } "import Init\n" 1).run
    | throw <| IO.userError "an expired request finished scanning its header"

  let fixture := "import Lean\nopen Lean Elab Command\n" ++
    "elab \"#cancelFixture\" : command => do\n" ++
    "  let some token := (← readThe Command.Context).cancelTk?\n" ++
    "    | throwError \"missing fixture token\"\n  token.set\n"
  let base ← loadStrictHeaders base {} #[fixture]
  let token ← IO.CancelToken.new
  let cfg : ProcessConfig := { cancelTk? := some token, ignoreImports := false }
  let ready ← process base cfg fixture
  if ready.hasErrors then throw <| IO.userError s!"the deadline fixture did not elaborate: {(← ready.leanMessages).errors}"
  let .error (.runtime "lean worker timeout after 1.0s" (some "LeanTimeout")) ←
    (runProcess base cfg (fixture ++ "#cancelFixture\n") 1).run
    | throw <| IO.userError "cancellation in the final command became a successful result"
  unless ← token.isSet do throw <| IO.userError "the final command never set its token"

  let exampleSource := "import Lean\nopen Lean Elab Tactic\n" ++
    "elab \"cancelCopiedExample\" : tactic => do\n  evalTactic (← `(tactic| trivial))\n" ++
    "  if (← Term.getDeclName?).any (fun name => name.toString.startsWith \"_example_\") then\n" ++
    "    let some token := (← readThe Core.Context).cancelTk? | throwError \"missing fixture token\"\n" ++
    "    token.set\nexample : True := by cancelCopiedExample\n"
  let token ← IO.CancelToken.new
  let cfg := { cfg with cancelTk? := some token }
  let original ← process base cfg exampleSource
  if original.hasErrors || (← token.isSet) then
    throw <| IO.userError s!"the original example did not finish: {(← original.leanMessages).errors}"
  let .error (.runtime "lean worker timeout after 1.0s" (some "LeanTimeout")) ←
    (runProcess base { cfg with elaborateExamples := true } exampleSource 1).run
    | throw <| IO.userError "the example's second elaboration lost its cancellation"

def diagnosticDeadlines : IO Unit := do
  for withPending in [false, true] do
    let token ← IO.CancelToken.new
    let pendingRendered ← IO.mkRef false
    let first : Message := {
      fileName := "-", pos := ⟨1, 0⟩, severity := .information
      data := .ofLazy (fun _ => do
        token.set
        return Dynamic.mk (m!"cancel during formatting" : MessageData)) (fun _ => false) }
    let pending : Message := { first with
      data := .ofLazy (fun _ => do
        pendingRendered.set true
        return Dynamic.mk (m!"should remain pending" : MessageData)) (fun _ => false) }
    let messages := if withPending then #[first, pending] else #[first]
    let .error (.runtime "lean worker timeout after 1.0s" (some "LeanTimeout")) ←
      (tryLeanIO 1 (bucketMessages messages (some token))).run
      | throw <| IO.userError "diagnostic formatting did not report cancellation"
    unless (← token.isSet) && !(← pendingRendered.get) do
      throw <| IO.userError "cancellation did not stop at the active diagnostic"

def asyncProofDiagnostics (base : BaseEnv) : IO Unit := do
  let source := "import Init\nset_option Elab.async true\n" ++
    "theorem finished : True := by trivial\n" ++
    "theorem pending : False := by skip\n" ++
    "#check finished\n" ++
    "theorem after : True := by exact finished\n"
  let token ← IO.CancelToken.new
  let p ← process base { cancelTk? := some token } source
  let messages ← p.leanMessages
  let some pending := p.cmds[2]? | throw <| IO.userError "missing pending declaration"
  unless pending.messages.size == 1 && pending.messages[0]!.severity == .error &&
      messages.errors.size == 1 && (rtrim messages.errors[0]!).endsWith "unsolved goals\n⊢ False" &&
      messages.infos.size == 1 && (rtrim messages.infos[0]!).endsWith "finished : True" do
    throw <| IO.userError s!"incorrect asynchronous proof diagnostics: {toJson messages}"
  let fm := p.inputCtx.fileMap
  let hover := pending.stx.getTailPos?.getD pending.endPos
  unless pending.trees.any fun tree => !(tree.goalsAt? fm hover).isEmpty do
    throw <| IO.userError "the asynchronous command lost its tactic info"
  unless p.state.snapshotTasks.isEmpty && p.state.infoState.lazyAssignment.isEmpty do
    throw <| IO.userError "finished command tasks were kept in the final state"

def asyncCommandCancellation (base : BaseEnv) : IO Unit := do
  let p ← process base {} "import Init\n"
  let request ← IO.CancelToken.new
  let proof ← IO.CancelToken.new
  let proofCancelled ← IO.mkRef false
  let action := p.runCmd (cancelTk? := some request) do
    let task ← BaseIO.asTask (prio := .dedicated) do
      let limit := (← IO.monoMsNow) + 2000
      while !(← proof.isSet) && (← IO.monoMsNow) < limit do
        IO.sleep 5
      proofCancelled.set (← proof.isSet)
      return (default : Language.SnapshotTree)
    Elab.Command.logSnapshotTask { stx? := none, cancelTk? := some proof, task }
    request.set
  let .error (.runtime "lean worker timeout after 1.0s" (some "LeanTimeout")) ←
    (tryLeanIO 1 action).run
    | throw <| IO.userError "the cancelled command did not report a timeout"
  unless ← proofCancelled.get do
    throw <| IO.userError "the command returned before its proof observed cancellation"

def diagnosticTiming (base : BaseEnv) : IO Unit := do
  let processed ← process base {} "import Init\n"
  let renderedAt ← IO.mkRef 0
  let message : Message := {
    fileName := "-", pos := ⟨1, 0⟩, severity := .information
    data := .ofLazy (fun _ => do
      IO.sleep 20
      renderedAt.set (← IO.monoMsNow)
      return Dynamic.mk (m!"timed diagnostic" : MessageData)) (fun _ => false) }
  let started ← nowMs
  let fields ← baseResponse { processed with headerMessages := #[message] } {} started
    #[("parse_ms", toJson processed.elabMs)] none
  let timings ← IO.ofExcept ((Json.mkObj fields.toList).getObjVal? "timings")
  let elapsed ← IO.ofExcept (timings.getObjValAs? Nat "total_ms")
  let parseMs ← IO.ofExcept (timings.getObjValAs? Nat "parse_ms")
  let finished ← renderedAt.get
  unless finished > started && elapsed ≥ finished - started && parseMs == processed.elabMs do
    throw <| IO.userError "the total omitted diagnostic formatting or changed the elaboration time"

def scratchContexts (base : BaseEnv) : IO Unit := do
  let cfg : ProcessConfig := { globalOptions := setOption {} `maxRecDepth (.ofNat 333) }
  let source := "import Init\nnamespace Fixture\nopen Nat\nset_option maxRecDepth 777\ndef answer : Nat := 42\n"
  let original ← process base cfg source
  let some scope := original.state.scopes.head? | throw <| IO.userError "missing source namespace"
  unless scope.currNamespace == `Fixture && maxRecDepth.get scope.opts == 777 &&
      original.state.env.contains `Fixture.answer do
    throw <| IO.userError "the setup did not elaborate inside the source scope"

  let extra := setOption {} `maxRecDepth (.ofNat 555)
  let (scratchNamespace, depth, opens, visible, created) ← original.runCmd (extraOpts := extra) do
    let current ← Elab.Command.getScope
    let env ← getEnv
    let command ← match Parser.runParserCategory env `command "def eurekaScratchAnswer : Nat := Fixture.answer" with
      | .ok cmd => pure cmd
      | .error error => throwError error
    Elab.Command.elabCommandTopLevel command
    return (current.currNamespace, maxRecDepth.get current.opts, current.openDecls,
      env.contains `Fixture.answer, (← getEnv).contains `eurekaScratchAnswer)
  unless scratchNamespace.isAnonymous && depth == 555 && opens.isEmpty && visible && created do
    throw <| IO.userError "a scratch command did not get the root scope, override or final environment"

  let (hasExpectedType, depth, leaked) ← original.runMeta do
    let ty ← Meta.inferType (mkConst ``Nat.succ)
    let nat := mkConst ``Nat
    let expected := Expr.forallE .anonymous nat nat .default
    let sameType ← Meta.isDefEq ty expected
    return (sameType, maxRecDepth.get (← getOptions), (← getEnv).contains `eurekaScratchAnswer)
  unless hasExpectedType && depth == 333 && !leaked &&
      !original.state.env.contains `eurekaScratchAnswer do
    throw <| IO.userError "the scratch declaration or its option leaked into a later elaboration"
  let failure ← (original.runCmd (throwError "scratch command failed" : Elab.Command.CommandElabM Unit)).toBaseIO
  let .error error := failure | throw <| IO.userError "a failing scratch command reported success"
  unless toString error == "scratch command failed" do
    throw <| IO.userError s!"scratch command lost its diagnostic: {error}"

  let token ← IO.CancelToken.new
  let cancelDuringCommand := original.runCmd (cancelTk? := some token) do
    token.set
  let interrupted := original.runCmd (Lean.throwInterruptException :
    Elab.Command.CommandElabM Unit)
  let cancelBeforeLint := discard <| runExtraCommand original.state "#check Nat" (some token)
  for action in [cancelDuringCommand, interrupted, cancelBeforeLint] do
    let .error (.runtime "lean worker timeout after 1.0s" (some "LeanTimeout")) ←
      (tryLeanIO 1 action).run
      | throw <| IO.userError "a scratch command lost its timeout result"

def checkGeneratedDeclarations (base : BaseEnv) : IO Unit := do
  let source := r#"import Init
open Lean
macro (name := claim_lemma) "claims " first:ident second:ident " with " witness:term : command => do
  let support ← `(command| syntax "checkClaimWord" : term)
  let pending ← `(command| theorem $first : True := $witness)
  let complete ← `(command| theorem $second : True := trivial)
  return ⟨mkNullNode #[support, pending, complete]⟩
namespace Claims
claims pending complete with (by sorry)
theorem inherited : True := pending
end Claims
"#
  let cases := [(source, true), (source.replace "with (by sorry)" "with (by exact Nat.zero)", false)]
  for (content, okay) in cases do
    let args := Json.mkObj [("content", toJson content)]
    let .ok row ← (check base args none).run
      | throw <| IO.userError "full-file macro validation did not finish"
    let actual ← IO.ofExcept (row.getObjValAs? Bool "okay")
    let failed ← IO.ofExcept (row.getObjValAs? (Array String) "failed_declarations")
    let tool ← IO.ofExcept (row.getObjValAs? Msgs "tool_messages")
    let lean ← IO.ofExcept (row.getObjValAs? Msgs "lean_messages")
    unless actual == okay && lean.errors.isEmpty == okay && failed == #["Claims.pending", "Claims.inherited"] do
      throw <| IO.userError s!"macro validation returned {row}"
    if okay then
      unless tool.warnings == #["Declaration 'Claims.pending' is incomplete (uses 'sorry' or has errors)",
          "Declaration 'Claims.inherited' is incomplete (uses 'sorry' or has errors)"] &&
          tool.infos.any (fun info => (info.splitOn "⊢ True").length > 1) do
        throw <| IO.userError s!"macro validation lost warnings or goals: {repr tool}"

def checkGeneratedMutualDeclarations (base : BaseEnv) : IO Unit := do
  let source := r#"import Init
macro "emitClaim " claim:ident " from " proof:term : command =>
  `(theorem $claim : True := $proof)
macro "forwardClaim " claim:ident " from " proof:term : command =>
  `(emitClaim $claim from $proof)
namespace Claims
mutual
theorem first : True := trivial
emitClaim earlier from trivial
forwardClaim middle from (by sorry)
theorem last : True := trivial
end
end Claims
"#
  let allNames := #[`Claims.first, `Claims.earlier, `Claims.middle, `Claims.last]
  let .ok classified ← (processDeclarations base {} source {} 120).run
    | throw <| IO.userError "could not elaborate the mixed mutual block"
  let expectedNames := allNames.filter classified.processed.state.env.contains
  let some middleIndex := expectedNames.toList.idxOf? `Claims.middle
    | throw <| IO.userError "Lean did not elaborate the generated theorem in the fixture"
  unless classified.declarations.map (·.userName) == expectedNames &&
      classified.declarations.map (·.generated) ==
        expectedNames.map (fun name => name == `Claims.earlier || name == `Claims.middle) &&
      (expectedNames.size ≤ 1 ||
        classified.declarations.all (fun member => member.commandDeclarations == expectedNames)) do
    throw <| IO.userError "mixed mutual declarations lost their source order or group"

  let broken := source.replace "by sorry" "by exact Nat.zero"
  let middle := [("names", toJson #["Claims.middle"])]
  let last := [("indices", toJson (#[-1] : Array Int))]
  let cases := [(source, [], true, #["Claims.middle"]),
    (source, middle, true, #["Claims.middle"]),
    (source, [("indices", toJson #[middleIndex])], true, #["Claims.middle"]),
    (broken, middle, false, #["Claims.middle"]),
    (broken ++ "theorem trailing : True := trivial\n", last, true, #[])]
  for (content, selection, okay, expected) in cases do
    let args := Json.mkObj (("content", toJson content) :: selection)
    let .ok row ← (check base args none).run
      | throw <| IO.userError s!"invalid selection in mixed mutual block: {args}"
    let failed ← IO.ofExcept (row.getObjValAs? (Array String) "failed_declarations")
    let actual ← IO.ofExcept (row.getObjValAs? Bool "okay")
    unless actual == okay && failed == expected do
      throw <| IO.userError s!"mixed mutual check lost the selected verdict: {row}"

def checkGeneratedSelection (base : BaseEnv) : IO Unit := do
  let source := r#"import Init
open Lean
macro "emitClaims" : command => do
  let good := mkIdent `good
  let broken := mkIdent `broken
  let pending := mkIdent `good.pending
  let a ← `(command| theorem $good : True := trivial)
  let b ← `(command| theorem $broken : False := by exact True.intro)
  let c ← `(command| theorem $pending : False := by sorry)
  return ⟨mkNullNode #[a, b, c]⟩
namespace Claims
def count : Nat := 0
emitClaims
theorem later : False := by exact True.intro
end Claims
"#
  let run (base : BaseEnv) (content : String) (options : List (String × Json))
      (cancelTk? : Option IO.CancelToken := none) := do
    let args := Json.mkObj (("content", toJson content) :: options)
    let .ok row ← (check base args cancelTk?).run
      | throw <| IO.userError s!"generated selection rejected {args}"
    let okay ← IO.ofExcept (row.getObjValAs? Bool "okay")
    let failed ← IO.ofExcept (row.getObjValAs? (Array String) "failed_declarations")
    let tool ← IO.ofExcept (row.getObjValAs? Msgs "tool_messages")
    let lean ← IO.ofExcept (row.getObjValAs? Msgs "lean_messages")
    return (okay, failed, tool, lean)
  let completeSelectors : List (List (String × Json)) := [
    [("names", toJson #["good"])], [("indices", toJson (#[0] : Array Int))],
    [("indices", toJson (#[1] : Array Int)), ("theorems_only", toJson false)]]
  for selector in completeSelectors do
    let (okay, failed, tool, lean) ← run base source selector
    unless okay && failed.isEmpty && tool.isEmpty && lean.isEmpty do
      throw <| IO.userError s!"a generated sibling leaked into the check: {failed}, {repr tool}, {repr lean}"
  let (okay, failed, _, _) ← run base source []
  unless !okay && failed == #["Claims.broken", "Claims.good.pending", "Claims.later"] do
    throw <| IO.userError s!"the full check misattributed failures to a generated sibling: {failed}"
  let usesPending := source.replace "$good : True := trivial" "$good : True := False.elim $pending"
    |>.replace "#[a, b, c]" "#[c, a, b]"
  let (okay, failed, _, lean) ← run base usesPending [("names", toJson #["good"])]
  unless okay && failed == #["Claims.good"] && lean.isEmpty do
    throw <| IO.userError s!"a generated dependency's authored sorry was missed: {failed}, {repr lean}"
  let usesComplete := usesPending.replace "False.elim $pending" "$pending"
    |>.replace "$pending : False := by sorry" "$pending : True := trivial"
  let (okay, failed, tool, lean) ← run base usesComplete [("names", toJson #["good"])]
  unless okay && failed.isEmpty && tool.isEmpty && lean.isEmpty do
    throw <| IO.userError s!"a complete generated dependency failed: {failed}, {repr tool}, {repr lean}"
  let (okay, failed, tool, lean) ← run base source
    [("names", toJson #["Claims.good.pending"]), ("indices", toJson (#[-2, -2] : Array Int))]
  unless okay && failed == #["Claims.good.pending"] && lean.warnings.size == 1 && lean.errors.isEmpty &&
      tool.infos.size == 1 && tool.infos.any (·.endsWith "⊢ False") do
    throw <| IO.userError s!"wrong warnings or goals for the selected sorry: {failed}, {repr tool}, {repr lean}"

  let pair := source.replace "$good : True := trivial" "$good : True := sorry"
  let (okay, failed, tool, lean) ← run base pair [("names", toJson #["good", "pending"])]
  unless okay && failed == #["Claims.good", "Claims.good.pending"] && lean.warnings.size == 2 &&
      tool.infos.size == 2 && tool.infos.any (·.endsWith "⊢ True") && tool.infos.any (·.endsWith "⊢ False") do
    throw <| IO.userError s!"distinct generated goals at the same position were lost: {failed}, {repr tool}, {repr lean}"

  let mutualSource := r#"import Init
open Lean
macro "emitMutual" : command => do
  let pending := mkIdent `pending
  let complete := mkIdent `complete
  `(command| mutual
      theorem $pending : False := by sorry
      theorem $complete : True := trivial
    end)
emitMutual
"#
  let (okay, failed, tool, lean) ← run base mutualSource [("names", toJson #["complete"])]
  unless okay && failed.isEmpty && tool.isEmpty && lean.isEmpty do
    throw <| IO.userError s!"the omitted mutual member emitted diagnostics: {failed}, {repr tool}, {repr lean}"
  let (okay, failed, tool, lean) ← run base mutualSource [("indices", toJson (#[-2] : Array Int))]
  unless okay && failed == #["pending"] && lean.warnings.size == 1 && lean.errors.isEmpty &&
      tool.infos.size == 1 && tool.infos.any (·.endsWith "⊢ False") do
    throw <| IO.userError s!"the selected mutual sorry lost its diagnostics: {failed}, {repr tool}, {repr lean}"

  let mixed := r#"import Init
open Lean
macro "emitMixed" : command => do
  let value := mkIdent `fixtureValue
  let proof := mkIdent `fixtureProof
  let a ← `(command| def $value : Nat := sorry)
  let b ← `(command| theorem $proof : True := trivial)
  return ⟨mkNullNode #[a, b]⟩
emitMixed
"#
  let (okay, failed, tool, lean) ← run base mixed [("names", toJson #["fixtureProof"])]
  unless okay && failed.isEmpty && tool.isEmpty && lean.warnings.size == 1 && lean.errors.isEmpty do
    throw <| IO.userError s!"a selected theorem reported the generated definition’s goal: {failed}, {repr tool}, {repr lean}"
  let (okay, failed, tool, lean) ← run base mixed
    [("names", toJson #["fixtureValue"]), ("theorems_only", toJson false)]
  unless okay && failed == #["fixtureValue"] && lean.warnings.size == 1 && lean.errors.isEmpty &&
      tool.infos.size == 1 && tool.infos.any (·.endsWith "⊢ Nat") do
    throw <| IO.userError s!"the selected generated definition lost its goal: {failed}, {repr tool}, {repr lean}"
  let discovered ← process base { skipExpandedProofs := .all } mixed
  let decls ← collectElaboratedDecls discovered
  unless (decls.map (·.directlyUsesSorry)) == #[true, true] &&
      (decls.map (·.directlyUsesSorry (includeSynthetic := false))) == #[true, false] do
    throw <| IO.userError "discovery could not distinguish authored sorries from omitted proofs"


  let cancellable := r#"import Lean
open Lean Elab Tactic
elab "cancelIfElaborated" : tactic => do
  evalTactic (← `(tactic| trivial))
  let some token := (← readThe Core.Context).cancelTk? | throwError "missing fixture token"
  token.set
macro "emitTwo" : command => do
  let first := mkIdent `first
  let second := mkIdent `second
  let a ← `(command| theorem $first : True := by cancelIfElaborated)
  let b ← `(command| theorem $second : True := trivial)
  return ⟨mkNullNode #[a, b]⟩
emitTwo
"#
  let strictBase ← loadStrictHeaders base {} #[cancellable]
  let token ← IO.CancelToken.new
  let strict := [("ignore_imports", toJson false)]
  let (okay, failed, tool, lean) ← run strictBase cancellable (("names", toJson #["second"]) :: strict) (some token)
  unless okay && failed.isEmpty && tool.isEmpty && lean.isEmpty && !(← token.isSet) do
    throw <| IO.userError "an omitted generated proof ran during discovery or final elaboration"
  let args := Json.mkObj ([("content", toJson cancellable), ("names", toJson #["first"])] ++ strict)
  let .error (.runtime _ (some "LeanTimeout")) ← (check strictBase args (some token)).run
    | throw <| IO.userError "the selected generated proof did not run"
  unless ← token.isSet do throw <| IO.userError "the selected tactic never set the cancellation token"

  let dependent := cancellable.replace "theorem $second : True := trivial" "theorem $second : True := $first"
  let token ← IO.CancelToken.new
  let args := Json.mkObj ([("content", toJson dependent), ("names", toJson #["second"])] ++ strict)
  let .error (.runtime _ (some "LeanTimeout")) ← (check strictBase args (some token)).run
    | throw <| IO.userError "the audit ignored cancellation from a required proof"
  unless ← token.isSet do throw <| IO.userError "the required proof never set the cancellation token"

  let changing := r#"import Lean
open Lean Elab Command
elab "emitDependent" : command => do
  let some (.thmInfo earlier) := (← getEnv).find? `earlier | throwError "missing earlier theorem"
  let chosen := mkIdent (if earlier.value.hasSorry then `discovered else `replayed)
  elabCommand (← `(command| theorem $chosen : True := trivial))
theorem earlier : True := trivial
emitDependent
"#
  let (okay, failed, tool, lean) ← run strictBase changing (("names", toJson #["earlier"]) :: strict)
  unless okay && failed.isEmpty && tool.isEmpty && lean.isEmpty do
    throw <| IO.userError "a stable named selection failed when a later generated name changed"
  let args := Json.mkObj ([("content", toJson changing), ("indices", toJson (#[0, 1] : Array Int))] ++ strict)
  let .error (.user "The selected declarations changed during elaboration") ← (check strictBase args none).run
    | throw <| IO.userError "replay silently accepted a different declaration for an index"

def checkSharedGoalDiagnostics (base : BaseEnv) : IO Unit := do
  let leftAndRight := "case left\n⊢ True\n\ncase right\n⊢ 1 = 1"
  let cases := [
    ("True ∧ 1 = 1", "  constructor\n  all_goals sorry\n", "4:12", "sorry", leftAndRight),
    ("True ∧ 1 = 1", "  constructor <;> sorry\n", "3:18", "sorry", leftAndRight),
    ("True ∧ 1 = 1", "  constructor\n  all_goals exact (sorry)\n", "4:19", "sorry",
      "⊢ True\n\n⊢ 1 = 1"),
    ("True ∧ True", "  constructor\n  all_goals exact sorry\n", "4:18", "sorry", "⊢ True"),
    ("(1 = 2) ∧ (3 = 4)", "  constructor\n  all_goals rfl\n", "4:12", "error",
      "case left\n⊢ 1 = 2\n\ncase right\n⊢ 3 = 4"),
    ("(1 = 1) ∧ (3 = 4)", "  constructor\n  all_goals rfl\n", "4:12", "error", "case right\n⊢ 3 = 4"),
    ("(1 = 2) ∧ (3 = 3)", "  constructor <;> rfl\n", "3:18", "error", "case left\n⊢ 1 = 2"),
    ("True ∧ False", "  constructor\n  all_goals exact True.intro\n", "4:12", "error", "case right\n⊢ False")]
  for (statement, proof, location, kind, goals) in cases do
    let source := s!"import Init\ntheorem repeated : {statement} := by\n{proof}" ++
      "theorem unselected : False := by sorry\n"
    let args := Json.mkObj [("content", toJson source), ("names", toJson #["repeated"])]
    let .ok row ← (check base args none).run
      | throw <| IO.userError s!"could not check {proof}"
    let tool ← IO.ofExcept (row.getObjValAs? Msgs "tool_messages")
    let lean ← IO.ofExcept (row.getObjValAs? Msgs "lean_messages")
    let failed ← IO.ofExcept (row.getObjValAs? (Array String) "failed_declarations")
    let expected := s!"-:{location}: info: unsolved goals at {kind}:\n{goals}"
    unless failed == #["repeated"] && tool.infos == #[expected] &&
        lean.errors.isEmpty == (kind == "sorry") do
      throw <| IO.userError s!"wrong goals for {proof}: {failed}, {repr tool}, {repr lean}"

def checkSelectedWhereDeclarations (base : BaseEnv) : IO Unit := do
  let written := r#"import Init
theorem enclosing (n : Nat) : n = n := by exact True.intro
where innerProof := Eq.refl n
theorem target : (1 : Nat) = 1 := enclosing.innerProof 1
"#
  let generated := r#"import Init
macro "provide " name:ident inner:ident " from " proof:term : command =>
  `(theorem $name : True := $inner:ident
    where $inner:ident : True := $proof)
provide enclosing innerProof from trivial
theorem target : True := enclosing.innerProof
"#
  let equation := r#"import Init
theorem enclosing : (n : Nat) → n = n
  | n => innerProof n
where innerProof (n : Nat) : n = n := rfl
theorem target : (1 : Nat) = 1 := enclosing.innerProof 1
"#
  let siblings := r#"import Init
open Lean
macro "provideTwo " ignored:term " and " selected:term : command => do
  let enclosing := mkIdent `enclosing
  let inner := mkIdent `innerProof
  let target := mkIdent `target
  let a ← `(command| theorem $enclosing : True := $inner:ident
    where $inner:ident : True := $ignored)
  let b ← `(command| theorem $target : True := $selected)
  return ⟨mkNullNode #[a, b]⟩
provideTwo (by exact Nat.zero) and trivial
"#
  let incomplete := "Declaration 'target' is incomplete (uses 'sorry' or has errors)"
  let cases : List (String × Array String) :=
    [(written, #[]), (generated, #[]), (equation, #[]), (siblings, #[]),
      (generated.replace "from trivial" "from (by sorry)", #[incomplete]),
      (generated.replace "from trivial" "from (by exact Nat.zero)", #[incomplete]),
      (generated.replace "from trivial" "from (by exact Nat.zero)"
        |>.replace ":= enclosing.innerProof" ":= trivial", #[])]
  for (content, warnings) in cases do
    for selector in [("names", toJson #["target"]), ("indices", toJson (#[-1] : Array Int))] do
      let args := Json.mkObj [("content", toJson content), selector]
      let .ok row ← (check base args none).run
        | throw <| IO.userError s!"selected where check rejected {args}"
      let okay ← IO.ofExcept (row.getObjValAs? Bool "okay")
      let failed ← IO.ofExcept (row.getObjValAs? (Array String) "failed_declarations")
      let tool ← IO.ofExcept (row.getObjValAs? Msgs "tool_messages")
      let lean ← IO.ofExcept (row.getObjValAs? Msgs "lean_messages")
      let expected := if warnings.isEmpty then #[] else #["target"]
      unless okay && failed == expected && lean.isEmpty && tool.warnings == warnings &&
          tool.infos.isEmpty do
        throw <| IO.userError s!"incorrect result for a selected where dependency: {row}"

  let broken := siblings.replace "and trivial" "and (by exact Nat.succ)"
  let args := Json.mkObj [("content", toJson broken), ("names", toJson #["target"])]
  let .ok row ← (check base args none).run
    | throw <| IO.userError "checking the selected generated proof failed"
  let lean ← IO.ofExcept (row.getObjValAs? Msgs "lean_messages")
  let failed ← IO.ofExcept (row.getObjValAs? (Array String) "failed_declarations")
  let okay ← IO.ofExcept (row.getObjValAs? Bool "okay")
  unless !okay && failed == #["target"] && lean.errors.size == 1 &&
      (lean.errors[0]!.splitOn "Nat.succ").length > 1 do
    throw <| IO.userError s!"the selected proof lost its error in a shared macro invocation: {row}"

def checkRemainingGoals (base : BaseEnv) : IO Unit := do
  let run (source : String) (names failed : Array String) (pos goals : String) := do
    let fields := [("content", toJson source)]
    let args := Json.mkObj (fields ++ if names.isEmpty then [] else [("names", toJson names)])
    let .ok row ← (check base args none).run
      | throw <| IO.userError s!"check rejected {source}"
    let lean ← IO.ofExcept (row.getObjValAs? Msgs "lean_messages")
    let tool ← IO.ofExcept (row.getObjValAs? Msgs "tool_messages")
    let actual ← IO.ofExcept (row.getObjValAs? (Array String) "failed_declarations")
    unless actual == failed && lean.errors.size == failed.size &&
        tool.infos == #[s!"-:{pos}: info: unsolved goals at error:\n{goals}"] do
      throw <| IO.userError s!"wrong remaining goals for {source}: {actual}, {repr lean}, {repr tool}"
  let cases := [
    ("theorem missing : True ∧ 1 = 1 := by\n  constructor\n  · exact True.intro",
      "2:34", "case right\n⊢ 1 = 1"),
    ("theorem missing (x : Nat) : x = x ∧ x + 0 = x := by\n  constructor",
      "2:49", "case left\nx : Nat\n⊢ x = x\n\ncase right\nx : Nat\n⊢ x + 0 = x")]
  for (proof, pos, goals) in cases do
    let source := s!"import Init\n{proof}\ntheorem skipped : False := by trivial\n"
    run source #["missing"] #["missing"] pos goals
  let generated := r#"import Init
open Lean
macro "unfinishedPair " firstName:ident secondName:ident : command => do
  let firstDecl ← `(command| theorem $firstName : True ∧ 1 = 1 := by
    constructor
    · trivial)
  let secondDecl ← `(command| theorem $secondName : True ∧ 2 = 2 := by
    constructor
    · trivial)
  return ⟨mkNullNode #[firstDecl, secondDecl]⟩
unfinishedPair firstWork secondWork
"#
  let first := "case right\n⊢ 1 = 1"
  let second := "case right\n⊢ 2 = 2"
  run generated #[] #["firstWork", "secondWork"] "11:0" (first ++ "\n\n" ++ second)
  run generated #["firstWork"] #["firstWork"] "11:0" first
  run generated #["secondWork"] #["secondWork"] "11:0" second

def checkSelectedDependencies (base : BaseEnv) : IO Unit := do
  let source := r#"import Init
namespace Scoped
axiom foreignProof : True
section
variable {P : Prop} (h : P)
include h in
private theorem contextual : P := h
end
theorem actual : True := WITNESS
mutual
  theorem helper : True := contextual actual
  theorem unrelated : False := by exact Nat.zero
end
theorem target : True := helper
end Scoped
"#
  let target := "Scoped.target"
  let incomplete := s!"Declaration '{target}' is incomplete (uses 'sorry' or has errors)"
  let disallowed := s!"In '{target}': Axiom 'Scoped.foreignProof' is not in the allowed set of standard axioms"
  let cases : List (String × Array String) :=
    [("trivial", #[]), ("sorry", #[incomplete]), ("by exact Nat.zero", #[incomplete]),
      ("foreignProof", #[disallowed])]
  let selectors := [[("names", toJson #[target])], [("indices", toJson (#[-1] : Array Int))]]
  for (witness, warnings) in cases do
    for selector in selectors do
      let content := source.replace "WITNESS" witness
      let args := Json.mkObj (("content", toJson content) :: selector)
      let .ok row ← (check base args none).run
        | throw <| IO.userError s!"dependency check rejected {args}"
      let actual ← IO.ofExcept (row.getObjValAs? (Array String) "failed_declarations")
      let okay ← IO.ofExcept (row.getObjValAs? Bool "okay")
      let lean ← IO.ofExcept (row.getObjValAs? Msgs "lean_messages")
      let tool ← IO.ofExcept (row.getObjValAs? Msgs "tool_messages")
      let expected := if warnings.isEmpty then #[] else #[target]
      unless okay && actual == expected && lean.isEmpty && tool.warnings == warnings &&
          tool.infos.isEmpty do
        throw <| IO.userError s!"incorrect dependency verdict with {witness}: {row}"

  let auxiliary := r#"import Init
axiom foreignProof : True
theorem helper : True := innerProof
where innerProof : True := foreignProof
theorem target : True := helper
"#
  let args := Json.mkObj [("content", toJson auxiliary), ("names", toJson #["target"])]
  let .ok row ← (check base args none).run
    | throw <| IO.userError "dependency check rejected a helper with a nested declaration"
  let actual ← IO.ofExcept (row.getObjValAs? (Array String) "failed_declarations")
  let lean ← IO.ofExcept (row.getObjValAs? Msgs "lean_messages")
  let tool ← IO.ofExcept (row.getObjValAs? Msgs "tool_messages")
  unless actual == #["target"] && lean.isEmpty &&
      tool.warnings == #["In 'target': Axiom 'foreignProof' is not in the allowed set of standard axioms"] do
    throw <| IO.userError s!"the helper's nested assumption was missed: {row}"

def checkPrintedAxioms (base : BaseEnv) : IO Unit := do
  let source := r#"import Init
namespace Claims
axiom extra : True
private theorem helper : True := WITNESS
#print axioms helper
theorem target : True := helper
axiom relation : helper = helper
#print axioms target
#print axioms relation
end Claims
"#
  for (witness, expected) in [("trivial", #[]), ("by sorry", #["Claims.target"]),
      ("extra", #["Claims.target"])] do
    let args := [("content", toJson (source.replace "WITNESS" witness))]
    let .ok full ← (check base (Json.mkObj args) none).run
      | throw <| IO.userError "the full-file axiom command was rejected"
    let .ok selected ← (check base (Json.mkObj (("names", toJson #["target"]) :: args)) none).run
      | throw <| IO.userError "the selected axiom command was rejected"
    let fullMsgs ← IO.ofExcept (full.getObjValAs? Msgs "lean_messages")
    let selectedMsgs ← IO.ofExcept (selected.getObjValAs? Msgs "lean_messages")
    let okay ← IO.ofExcept (selected.getObjValAs? Bool "okay")
    let failed ← IO.ofExcept (selected.getObjValAs? (Array String) "failed_declarations")
    unless okay && failed == expected && selectedMsgs.errors.isEmpty &&
        fullMsgs.infos.size == 3 && selectedMsgs.infos == fullMsgs.infos do
      throw <| IO.userError s!"selected axiom output disagreed for {witness}: {selected}"
  let moduleSource := "module\n" ++ (source.replace "WITNESS" "trivial")
  let strict ← loadStrictHeaders base {} #[moduleSource]
  let args := [("content", toJson moduleSource), ("ignore_imports", toJson false)]
  let .ok full ← (check strict (Json.mkObj args) none).run
    | throw <| IO.userError "the module axiom command was rejected"
  let .ok selected ← (check strict (Json.mkObj (("names", toJson #["target"]) :: args)) none).run
    | throw <| IO.userError "the selected module axiom command was rejected"
  let fullMsgs ← IO.ofExcept (full.getObjValAs? Msgs "lean_messages")
  let selectedMsgs ← IO.ofExcept (selected.getObjValAs? Msgs "lean_messages")
  unless selectedMsgs.errors == fullMsgs.errors && selectedMsgs.infos == fullMsgs.infos &&
      (if Lean.version.minor < 30 then fullMsgs.errors.size == 3 else fullMsgs.infos.size == 3) do
    throw <| IO.userError s!"the selected result changed Lean's module axiom command: {selected}"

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

  let mixed := "import Init\ntheorem mixed : True := by\n  have h : True := sorry\n  clear h\n  sorry\n"
  let processed ← process base {} mixed
  unless (← goalInfos processed) == #[
      "-:5:2: info: unsolved goals at sorry:\n⊢ True",
      "-:3:19: info: unsolved goals at sorry:\n⊢ True"] do
    throw <| IO.userError "reporting one proof duplicated or reordered its tactic and term goals"
  let some cmd := processed.cmds.find? (fun cmd => !cmd.trees.isEmpty)
    | throw <| IO.userError "the mixed proof has no tactic information"
  let pos := processed.inputCtx.fileMap.ofPosition ⟨5, 2⟩
  let insideTerm := processed.inputCtx.fileMap.ofPosition ⟨3, 19⟩
  let some (ctx, tactic) := tacticAt? cmd pos
    | throw <| IO.userError "point lookup missed the written sorry tactic"
  unless (← ppGoals ctx tactic.goalsBefore) == "⊢ True" &&
      (tacticAt? cmd pos (fun _ => false)).isNone &&
      (tacticAt? cmd insideTerm).isNone do
    throw <| IO.userError "point lookup confused a skipped context or a term hole with a tactic"
  let some (ctx, tactic) := tacticContaining? cmd insideTerm
    | throw <| IO.userError "range lookup missed the tactic that contains a term hole"
  unless stxText mixed tactic.stx == "have h : True := sorry" &&
      (← ppGoals ctx tactic.goalsBefore) == "⊢ True" && (tacticContaining? cmd 0).isNone do
    throw <| IO.userError "range lookup picked an outer tactic or a range before the proof"

  let holeCount := 128
  let wide := "import Init\ntheorem wide : True := by\n" ++
    String.join (List.replicate holeCount "  have h : True := sorry\n  clear h\n") ++ "  trivial\n"
  let processedWide ← process base {} wide
  let expected := (Array.range holeCount).map fun i =>
    s!"-:{i * 2 + 3}:19: info: unsolved goals at sorry:\n⊢ True"
  unless !processedWide.hasErrors && (← goalInfos processedWide) == expected do
    throw <| IO.userError "goal lookup lost term contexts in a wide proof tree"

  let expired ← IO.CancelToken.new
  expired.set
  let .error (.runtime "lean worker timeout after 1.0s" (some "LeanTimeout")) ←
    (tryLeanIO 1 (goalInfos processed (cancelTk? := some expired))).run
    | throw <| IO.userError "goal rendering ignored an expired deadline after elaboration"
  let .error (.runtime "lean worker timeout after 1.0s" (some "LeanTimeout")) ←
    (tryLeanIO 1 (goalInfos { processed with cmds := #[] } (cancelTk? := some expired))).run
    | throw <| IO.userError "goal rendering ignored an expired deadline in an empty document"

  let src := "import Init\nmutual\n  theorem pending : True := by exact Nat.zero\n" ++
    "  theorem neighbor : (1 : Nat) = 1 := rfl\nend\ntheorem selected : True := trivial"
  let (okay, failed, tool, lean) ← run src [("names", toJson #["selected"])]
  unless okay && failed.isEmpty && tool.isEmpty && lean.isEmpty do
    throw <| IO.userError s!"unselected mutual proofs leaked into the check: {repr tool}, {repr lean}"
  let (okay, failed, tool, lean) ← run src [("names", toJson #["neighbor"])]
  unless okay && failed.isEmpty && tool.isEmpty && lean.isEmpty do
    throw <| IO.userError s!"checking one mutual member included another: {repr tool}, {repr lean}"
  let (okay, failed, tool, lean) ← run src [("indices", toJson #[0])]
  unless !okay && failed == #["pending"] && !lean.errors.isEmpty &&
      tool.infos.any (fun info => (info.splitOn "⊢ True").length > 1) do
    throw <| IO.userError s!"the selected mutual member lost its proof error: {repr tool}, {repr lean}"

  let headerSource := "import Init\nmacro \"asOne\" first:command _second:command : command => pure first\n" ++
    "asOne #check Nat #check Int\n"
  let standalone := headerSource ++ "theorem bad : False := by exact True.intro\n"
  let mutualBlock := headerSource ++ "mutual\n  theorem unselected : True := by exact Nat.zero\n" ++
    "  theorem bad : False := by exact True.intro\nend\n"
  for (input, location) in [(standalone, "-:4:26"), (mutualBlock, "-:6:28")] do
    for selector in [[("names", toJson #["bad"])], [("indices", toJson (#[-1] : Array Int))]] do
      let (okay, failed, tool, lean) ← run input selector
      unless !okay && failed == #["bad"] && lean.errors.size == 1 &&
          tool.infos == #[location ++ ": info: unsolved goals at error:\n⊢ False"] do
        throw <| IO.userError s!"custom command displaced the selected diagnostic: {failed}, {repr tool}, {repr lean}"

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
  let selection := [("names", toJson #["selected"])]
  for options in [[], selection] do
    let args := Json.mkObj ([("content", toJson src), ("timeout_seconds", toJson (0.125 : Float))] ++ options)
    let .error (.runtime "lean worker timeout after 0.125s" (some "LeanTimeout")) ←
        (check base args (some tk)).run
      | throw <| IO.userError s!"pre-cancelled check did not return the requested deadline for {args}"
  let (okay, failed, tool, lean) ← run src selection
  unless okay && failed.isEmpty && tool.isEmpty && lean.isEmpty do
    throw <| IO.userError "cancellation affected the next check"
  for (field, value, expected) in [
      ("names", toJson #["missing"], "No declaration named 'missing' found"),
      ("indices", toJson #[3], "Index 3 out of range: the file has 3 selectable declarations")] do
    let args := Json.mkObj [("content", toJson src), (field, value)]
    let .error (.user message) ← (check base args none).run
      | throw <| IO.userError s!"check accepted an invalid selector: {args}"
    unless message == expected do
      throw <| IO.userError s!"unexpected selection diagnostic: {message}"

def importOrder (base : BaseEnv) : IO Unit := do
  let first : Import := { module := `Init.Data.Nat.Basic }
  let second : Import := { module := `Init.Data.List.Basic }
  let ordered := { base with imports := #[first, second] }
  unless ordered.matches #[first, second] do throw <| IO.userError "the configured import sequence did not match"
  if ordered.matches #[second, first] then throw <| IO.userError "reordered imports reused the configured environment"
  if ordered.matches #[{ first with importAll := true }, second] then
    throw <| IO.userError "changed import modifiers reused the configured environment"
  if ordered.matches #[first, second, second] then throw <| IO.userError "repeated imports reused the configured environment"

def declarationAttribution (base : BaseEnv) : IO Unit := do
  let source := "import Init\nnamespace Reports\n" ++
    "theorem ordinary : True := trivial\ntheorem ordinary : False := by decide\n" ++
    "private theorem hidden : True := trivial\nprivate theorem hidden : False := by decide\n" ++
    "theorem _root_.Nat.add_comm : False := by decide\n" ++
    "instance : Inhabited (Option Nat) := ⟨some 11⟩\nend Reports\n"
  let processed ← process base {} source
  let decls ← collectDecls processed
  let #[ordinary, repeated, hidden, repeatedHidden, imported, autoNamed] := decls
    | throw <| IO.userError "unexpected declarations in the attribution fixture"
  let expected := #[(ordinary, `Reports.ordinary), (hidden, `Reports.hidden)]
  for (decl, name) in expected do
    let actualType := (decl.name?.bind decl.env.find?).map (·.type)
    unless decl.userName == name && actualType == some (mkConst ``True) do
      throw <| IO.userError s!"could not identify {name} and its type"
  for (decl, name) in #[(repeated, `Reports.ordinary), (repeatedHidden, `Reports.hidden), (imported, `Nat.add_comm)] do
    unless decl.userName == name && decl.name?.isNone do
      throw <| IO.userError s!"rejected declaration {decl.userName} resolved to {decl.name?}"
  let instanceType := (autoNamed.name?.bind autoNamed.env.find?).map (·.type)
  unless instanceType.any (·.isAppOf ``Inhabited) do
    throw <| IO.userError s!"could not identify the anonymous instance by its source range: {instanceType}"
  let reports ← reportDecls processed decls
  let failed := (reports.filter (·.failed)).map (·.decl.userName)
  unless failed == #[`Reports.ordinary, `Reports.hidden, `Nat.add_comm] do
    throw <| IO.userError s!"incorrect failed declarations: {failed}"

def commandConstantInventory (base : BaseEnv) : IO Unit := do
  let source := "import Init\nnamespace Reports\ninductive Tag where\n  | first\n  | last\n" ++
    "private theorem hidden : True := trivial\nexample : True := hidden\n" ++
    "def final : Tag := .last\nend Reports\n"
  let processed ← process base { elaborateExamples := true } source
  if processed.hasErrors then throw <| IO.userError "the command inventory fixture did not elaborate"
  for cmd in processed.cmds do
    let expected := (localConstants cmd.envAfter).filter (!isLocalConstant cmd.envBefore ·)
    unless cmd.newConsts == expected do
      throw <| IO.userError s!"command {cmd.index} added {cmd.newConsts}, expected {expected}"
  let names := processed.cmds.flatMap (·.newConsts)
  unless names.contains `Reports.Tag.casesOn && names.contains `Reports.final do
    throw <| IO.userError "the inventory missed a generated recursor or a later definition"
  let some exampleCmd := processed.cmds.find? (·.exampleEnv?.isSome)
    | throw <| IO.userError "the example did not elaborate in its own environment"
  let some (name, env) := exampleCmd.exampleEnv? | throw <| IO.userError "missing example environment"
  unless env.contains name && !processed.state.env.contains name && exampleCmd.newConsts.isEmpty do
    throw <| IO.userError "the example changed the surrounding command inventory"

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

  let proof := "example : True := trivial\n"
  let prefixes : List (String × Position) := [
    ("/- License\r\n  /- nested -/\r\n-/\r\nimport Lean.Environment\r\n\r\n", ⟨6, 0⟩),
    ("/- α -/ import Lean.Environment ", ⟨1, 32⟩)]
  for (header, input) in prefixes do
    let result ← process base {} (header ++ proof)
    let some positions := result.sourceMap? | throw <| IO.userError "substituted input had no source map"
    unless positions.input = input ∧ positions.content = ⟨2, 0⟩ ∧
        result.content = base.headerText ++ "\n" ++ proof ∧ !result.hasErrors do
      throw <| IO.userError s!"the replaced import header displaced the original body: {toJson positions}"

  let rejected ← process loaded { ignoreImports := false } missing
  let messages ← rejected.leanMessages
  unless !rejected.headerSubstituted && rejected.content == missing && rejected.hasErrors &&
      messages.errors.any (fun message => (message.splitOn "EurekaTestMissingHeader").length > 1) do
    throw <| IO.userError s!"missing strict import did not identify its module: {repr messages}"
  let some entry := loaded.strictHeaders[1]? | throw <| IO.userError "missing cached import diagnostics"
  unless !entry.messages.isEmpty && entry.matches entry.syntaxTree (missing ++ "\n") &&
      !entry.matches entry.syntaxTree ("\n" ++ missing) do
    throw <| IO.userError "reparsing must keep import diagnostics at their original positions"

end Tests
