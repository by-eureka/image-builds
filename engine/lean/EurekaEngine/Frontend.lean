/-
Eureka Engine: the frontend.

Processes a Lean source string against a pre-imported environment (normally
`import Mathlib`), one command at a time, recording for each command its
messages, info trees, timing and the constants it added. Theorem proofs can be
replaced by `sorry` before elaboration (declaration selection, `elaborate_proofs`).
-/
import Lean
import Std.Sync.Mutex
import EurekaEngine.AxiomAudit
import EurekaEngine.Compat
import EurekaEngine.Util

open Lean Elab

namespace EurekaEngine

/-- One submitted header, loaded before elaboration in a single-request worker. -/
structure LoadedHeader where
  syntaxTree : Syntax
  text : String
  env : Environment
  messages : Array Message
  simpExtensions : Array Meta.SimpExtension

def LoadedHeader.matches (entry : LoadedHeader) (header : Syntax) (text : String) : Bool :=
  -- Reparsed bodies can add trailing space after exactly the same header and diagnostics.
  entry.syntaxTree == header && (entry.messages.isEmpty || rtrim entry.text == rtrim text)

/-- An imported environment that requests run on top of. -/
structure BaseEnv where
  name : String
  /-- The header text whose imports produced `env`, e.g. `import Mathlib`. -/
  headerText : String
  imports : Array Import
  env : Environment
  simpExtensions : Array Meta.SimpExtension := #[Meta.simpExtension]
  strictHeaders : Array LoadedHeader := #[]

/-- Snapshot the simp sets immediately after loading an environment. An extension registered
by a later import may have no slot in an environment loaded earlier. -/
def importedSimpExtensions : IO (Array Meta.SimpExtension) := do
  return (← Meta.simpExtensionMapRef.get).toArray.map (·.2)

/-- Match the ordered import entries. Import order can change the active instance. -/
def BaseEnv.matches (base : BaseEnv) (imports : Array Import) : Bool :=
  -- The JSON representation includes the modifiers on every supported compiler,
  -- including releases before Import had a BEq instance.
  imports.map toJson == base.imports.map toJson

/-- Everything recorded about one top-level command. -/
structure CmdInfo where
  /-- Position among the body commands, starting at 0. -/
  index : Nat
  /-- The command as parsed from the source. -/
  stx : Syntax
  /-- The command as elaborated (differs from `stx` when a proof was skipped). -/
  elabStx : Syntax
  startPos : RawPos
  endPos : RawPos
  /-- Namespace and open declarations in effect when the command was elaborated. -/
  currNamespace : Name
  openDecls : List OpenDecl
  levelNames : List Name := []
  /-- Whether a section variable can be in scope for this command. -/
  hasSectionVars : Bool := false
  /-- Number of namespace and section frames still open after this command. -/
  scopeDepthAfter : Nat := 0
  openedScopeHeaders : Array String := #[]
  /-- The scope stack after this command, innermost first and including the base scope. -/
  scopeHeadersAfter : List String := [""]
  /-- Whether elaboration made a persistent change to the command scope stack. -/
  scopeChanged : Bool := false
  messages : Array Message
  trees : Array InfoTree
  wallMs : Nat
  heartbeats : Nat
  envBefore : Environment
  envAfter : Environment
  /-- Constants this command added to the environment. -/
  newConsts : Array Name
  /-- Whether the proof was replaced by `sorry` before elaboration. -/
  skipped : Bool := false
  /-- The error produced when elaboration itself aborted (not a logged message). -/
  aborted? : Option String := none
  /-- For an `example`: the name it was given and the environment holding it, from a second
  elaboration as a `def` (discarded otherwise). -/
  exampleEnv? : Option (Name × Environment) := none

/-- The start of the preserved body before and after substituting the import header. -/
structure SourceMap where
  input : Position
  content : Position
deriving ToJson

/-- The result of processing a source string. -/
structure Processed where
  /-- The source that was processed (the header may have been substituted). -/
  content : String
  inputCtx : Parser.InputContext
  header : Syntax
  headerMessages : Array Message
  /-- Byte offset where the body (first command) starts. -/
  bodyPos : RawPos
  /-- Environment right after the imports, before any command. -/
  importEnv : Environment
  simpExtensions : Array Meta.SimpExtension
  cmds : Array CmdInfo
  /-- The command state after the last command. -/
  state : Command.State
  /-- Environment with the file's local and scoped extensions closed, when requested. -/
  readerEnv? : Option Environment := none
  /-- Options the commands were elaborated with. -/
  opts : Options
  elabMs : Nat
  /-- Messages from the `#lint` environment linters, if they were run. -/
  envLinterMessages : Array String := #[]
  /-- The source coordinates of the unchanged body, when the import header was replaced. -/
  sourceMap? : Option SourceMap := none

def Processed.headerSubstituted (p : Processed) : Bool := p.sourceMap?.isSome

/-- Which theorem proofs to replace by `sorry` before elaboration. -/
inductive SkipProofs where
  /-- Elaborate everything. -/
  | none
  /-- Skip every theorem proof (`elaborate_proofs=false`). -/
  | all
  /-- Skip a theorem using its enclosing namespace and declaration syntax. -/
  | some (skip : Name → Syntax → Bool)

/-- Request-local elaborations of skipped proofs, keyed by their constants. -/
abbrev DeferredProofs := Std.HashMap Name (IO (Option ProofReplay))

structure ProcessConfig where
  ignoreImports : Bool := true
  mathlibOptions : Bool := false
  runEnvLinters : Bool := false
  globalOptions : Options := {}
  skipProofs : SkipProofs := .none
  /-- Replace theorem bodies at declaration elaboration, including after macro expansion. -/
  skipExpandedProofs : SkipProofs := .none
  /-- Preserve skipped theorem bodies and their scopes for a selected check's dependency audit. -/
  deferredProofs? : Option (IO.Ref (Option DeferredProofs)) := none
  /-- Keep the supporting declarations attached to skipped proofs. -/
  keepWhereDecls : Bool := false
  /-- Leave `#eval` and `#eval!` to the final elaboration pass when discovering declarations. -/
  skipEvaluations : Bool := false
  /-- `false` parses declarations and tracks scope commands without elaborating the declarations. -/
  elaborate : Bool := true
  cancelTk? : Option IO.CancelToken := none
  /-- Header to substitute when ignoring imports; defaults to the base environment's. -/
  headerText? : Option String := none
  /-- Also elaborate each `example` as a named `def` so its type and value can be inspected. -/
  elaborateExamples : Bool := false
  /-- Retain an environment for printing terms that can be read after importing this file. -/
  captureReaderEnv : Bool := false
  /-- Record the universe names in scope when each declaration is elaborated. -/
  captureDeclarationUniverses : Bool := false
  /-- Keep the editor's incremental tactic spans in the elaborated info trees. -/
  captureTacticSnapshots : Bool := false

/-- The options Mathlib conventionally uses (`mathlib_options=true`). -/
def mathlibPreset (opts : Options) : Options :=
  opts
    |>.setBool `linter.mathlibStandardSet true
    |>.setBool `autoImplicit false
    |>.setBool `relaxedAutoImplicit false
    |>.setBool `pp.unicode.fun true

/-- Build the option set for a request. -/
def buildOptions (cfg : ProcessConfig) : Options := Id.run do
  let mut opts : Options := disableAsync {}
  if cfg.mathlibOptions then opts := mathlibPreset opts
  return mergeOptions opts cfg.globalOptions

/-! ## Syntax helpers for declarations -/

/-- Does this command declare a theorem (or Mathlib `lemma`)? Returns the declaration node
(`Lean.Parser.Command.declaration` or the lemma command) through `in` wrappers. -/
partial def theoremCommand? (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``Parser.Command.in then
    theoremCommand? stx[2]
  else if stx.isOfKind ``Parser.Command.declaration then
    if stx[1].isOfKind ``Parser.Command.theorem then some stx else none
  else if isLemmaCommand stx then some stx
  else none
where
  isLemmaCommand (stx : Syntax) : Bool :=
    stx.getKind.toString.endsWith "lemma" && stx.getNumArgs == 2 &&
      stx[1].getNumArgs ≥ 4 && stx[1][0].getAtomVal == "lemma"

/-- Give every position in `stx` the synthetic range `[b, e)`. -/
partial def setSyntheticRange (stx : Syntax) (b e : RawPos) : Syntax :=
  let info := SourceInfo.synthetic b e
  match stx with
  | .node _ k args => .node info k (args.map (setSyntheticRange · b e))
  | .atom _ v => .atom info v
  | .ident _ raw v pre => .ident info raw v pre
  | .missing => .missing

/-- Parse `:= sorry` with the `declVal` parser, so the node has exactly the shape the
elaborator expects. -/
def parseSorryDeclVal (env : Environment) : Option Syntax :=
  let ictx := Parser.mkInputContext ":= sorry" "<sorry>"
  let pmctx : Parser.ParserModuleContext := { env, options := {} }
  let s := Parser.Command.declVal.fn.run ictx pmctx (Parser.getTokenTable env) (Parser.mkParserState ictx.input)
  if s.hasError || s.stxStack.size == 0 then none else some s.stxStack.back

/-- The optional `where` syntax and the endpoint of the preceding declaration value. -/
def attachedWherePart? (body : Syntax) : Option (Syntax × RawPos) := do
  let parts := (if body.isOfKind ``Parser.Command.declValEqns then body[0] else body).getArgs
  let i ← parts.findIdx? (fun part => part[0].isOfKind ``Parser.Term.whereDecls)
  let prior ← (parts.extract 0 i).reverse.findSome? (·.getTailPos?)
  return (parts[i]!, prior)

/-- Replace the proof of the theorem command `stx` by `sorry`. -/
partial def sorryTheoremProof (env : Environment) (stx : Syntax)
    (skip : Syntax → Bool := fun _ => true)
    (mark : Syntax → Syntax → Syntax := fun _ val => val)
    (keepWhereDecls : Bool := false) : Option Syntax :=
  if stx.isOfKind ``Parser.Command.in then
    (sorryTheoremProof env stx[2] skip mark keepWhereDecls).map (stx.setArg 2 ·)
  else if stx.isOfKind ``Parser.Command.mutual then
    match stx[1] with
    | .node info kind decls => Id.run do
      let mut updated := decls
      let mut changed := false
      for i in [:decls.size] do
        if let some decl := sorryTheoremProof env decls[i]! skip mark keepWhereDecls then
          updated := updated.set! i decl
          changed := true
      return if changed then some (stx.setArg 1 (.node info kind updated)) else none
    | _ => none
  else if (theoremCommand? stx).isSome && skip stx then
    -- Both `declaration` and `lemma` have the decl core at index 1; the body is its last
    -- argument for `theorem` (`theorem declId declSig declVal`) and `lemma`.
    let core := stx[1]
    let bodyIdx := core.getNumArgs - 1
    let body := core[bodyIdx]
    let wherePart? := if keepWhereDecls then attachedWherePart? body else none
    let b := body.getPos?.getD (stx.getPos?.getD 0)
    let e := (wherePart?.map Prod.snd <|> body.getTailPos?).getD b
    (parseSorryDeclVal env).map fun val =>
      let val := mark body (setSyntheticRange val b e)
      let val := wherePart?.elim val fun part => val.setArg (val.getNumArgs - 1) part.1
      stx.setArg 1 (core.setArg bodyIdx val)
  else none

private def skippedProofKind : Name := `EurekaEngine.skippedProof

private partial def markSkippedProof (original? : Option Syntax) (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Parser.Term.sorry then
    if let some original := original? then
      .node stx.getHeadInfo skippedProofKind #[original]
    else stx.setKind skippedProofKind
  else match stx with
  | .node info kind args => .node info kind (args.map (markSkippedProof original?))
  | _ => stx

private def withCommandOverride (env : Environment) (kind : Name) (elaborate : Command.CommandElab) :
    Environment :=
  match (Command.commandElabAttribute.getEntries env kind).head? with
  | none => env
  | some entry => Command.commandElabAttribute.ext.addEntry env { entry with value := elaborate }

structure DeclarationUniverseInfo where
  levelNames : List Name
  deriving TypeName

private def withDeclarationUniverses (env : Environment) : Environment :=
  Command.commandElabAttribute.ext.modifyState env fun state =>
    let table := [``Parser.Command.declaration, ``Parser.Command.mutual].foldl
      (fun table kind => match table.find? kind with
        | none => table
        | some entries => table.insert kind (entries.map fun entry =>
          { entry with value := fun stx => do
            let levelNames ← Command.getLevelNames
            let info : DeclarationUniverseInfo := { levelNames }
            withInfoContext (entry.value stx) (pure (.ofCustomInfo { stx, value := Dynamic.mk info })) }))
      state.table
    { state with table }

private def printAxiomsWithDeferredProofs (deferred : IO.Ref (Option DeferredProofs)) :
    Command.CommandElab := fun stx =>
  match stx with
  | `(#print%$tk axioms $id) => withRef tk do
    let env ← getEnv
    -- The native command rejects module headers before Lean began exporting proof axioms.
    if Lean.version.minor < 30 && env.header.isModule then
      return ← Command.elabPrintAxioms stx
    let some proofs ← deferred.get | return ← Command.elabPrintAxioms stx
    if proofs.isEmpty then return ← Command.elabPrintAxioms stx
    let consts ← Command.liftCoreM <| realizeGlobalConstWithInfos id
    let cancelTk? := (← readThe Command.Context).cancelTk?
    for name in consts do
      let original ← Lean.collectAxioms name
      let actual? ← if original.contains ``sorryAx then
        auditPrintedAxioms env name (fun dep => proofs[dep]?.getD (pure none)) cancelTk?
        else pure none
      let axioms := ((actual?.getD original).qsort Name.lt).toList
      if axioms.isEmpty then
        logInfo m!"'{name}' does not depend on any axioms"
      else if Lean.version.minor < 29 then
        logInfo m!"'{name}' depends on axioms: {axioms}"
      else
        logInfo m!"'{name}' depends on axioms: {axioms.map MessageData.ofConstName}"
  | _ => throwUnsupportedSyntax

private def onCancellation : Option (IO.CancelToken → BaseIO Unit → BaseIO Unit) := by
  run_tac
    if (← getEnv).contains `IO.CancelToken.onSet then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact some IO.CancelToken.onSet))
    else
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact none))

open Lean.Language in
private def waitForSnapshots (finished : Task Unit)
    (tasks : Array (SnapshotTask SnapshotTree))
    (cancelTk? : Option IO.CancelToken) : BaseIO Unit := do
  if let some token := cancelTk? then
    if let some notify := onCancellation then
      let active ← Std.Mutex.new tasks
      notify token do
        let pending ← active.atomically get
        pending.forM (·.cancelRec)
      IO.wait finished
      -- The callback can live until the request ends. Release the completed snapshots now.
      active.atomically (set (#[] : Array (SnapshotTask SnapshotTree)))
      return
    -- Older compilers have no cancellation notification. Poll until the tasks finish or
    -- the request expires, then join the cancelled tasks before handing the worker back.
    while !(← IO.hasFinished finished) do
      if ← token.isSet then
        tasks.forM (·.cancelRec)
        break
      IO.sleep 1
  IO.wait finished

/-- Finish asynchronously elaborated proof bodies before recording the command's results. -/
private def completeCommand (state : Command.State) (ctx : Command.Context) :
    IO Command.State := do
  let mut state := state
  let mut tasks := state.snapshotTasks
  if let some snap := ctx.snap? then
    -- Incremental elaborators move diagnostics onto their command snapshot.
    -- Keep only the command messages that have not already been reported there.
    state := { state with messages := { state.messages with reported := {} } }
    tasks := tasks.push <| Language.SnapshotTask.finished none (Language.toSnapshotTree snap.new.result!.get)
  if !tasks.isEmpty then
    let snapshots : Lean.Language.SnapshotTree := .mk { diagnostics := .empty } tasks
    let finished ← snapshots.waitAll
    waitForSnapshots finished tasks ctx.cancelTk?
    checkCancellation ctx.cancelTk?
    let messages := snapshots.getAll.foldl (fun messages snapshot =>
      -- Reported messages were inherited from the parent command or snapshot.
      snapshot.diagnostics.msgLog.toArray.foldl (fun log msg => log.add msg) messages) state.messages
    state := { state with messages, snapshotTasks := #[] }
  if state.infoState.lazyAssignment.isEmpty then return state
  let infoState ← IO.wait state.infoState.substituteLazy
  return { state with infoState }

private def runElabCommand (ctx : Command.Context) (state : Command.State)
    (action : Command.CommandElabM α) : IO (Except Exception (α × Command.State)) := do
  checkCancellation ctx.cancelTk?
  let result ← (action.run ctx |>.run state).toIO'
  -- Commands without incremental elaboration can leave this promise unresolved.
  if let some snap := ctx.snap? then snap.new.resolve default
  match result with
  | .ok (value, state) =>
    let state ← completeCommand state ctx
    checkCancellation ctx.cancelTk?
    return .ok (value, state)
  | .error e =>
    checkCancellation ctx.cancelTk?
    if e.isInterrupt then throw (IO.userError timeoutMarker)
    return .error e

/-- The marker carries the original declaration value through command macro expansion. -/
private def restoreSkippedProof? (decl : Syntax) : Option Syntax := do
  let decl ← theoremCommand? decl
  let core := decl[1]
  let bodyIdx := core.getNumArgs - 1
  let marker := core[bodyIdx][1]
  guard (marker.isOfKind skippedProofKind)
  let original ← marker.getArgs[0]?
  return decl.setArg 1 (core.setArg bodyIdx original)

private def newLocalConstants (before after : Environment) : Array Name :=
  addedMapKeys before.constants.map₂ after.constants.map₂

private def recordDeferredProofs (proofs : IO.Ref (Option DeferredProofs)) (stx : Syntax)
    (elaborate : Command.CommandElab) (ctx : Command.Context) (before : Command.State)
    (keepWhereDecls : Bool) :
    Command.CommandElabM Unit := do
  let some pending ← proofs.get | return
  let after ← getEnv
  let ns := before.scopes.head!.currNamespace
  let isMutual := stx.isOfKind ``Parser.Command.mutual
  let decls := if isMutual then stx[1].getArgs else #[stx]
  let memberName? (decl : Syntax) : Option Name := do
    let id := decl[1][1][0]
    guard id.isIdent
    let written := qualifyDeclName ns id.getId
    [written, mkPrivateName after written].find? fun name =>
      !before.env.contains name && after.contains name
  let members := Std.HashSet.ofArray (decls.filterMap memberName?)
  -- A replay restores one body per mutual block. The other constants are still in the
  -- selected proof's environment and can be followed independently by the audit.
  let template := if isMutual then
    (sorryTheoremProof before.env stx (mark := fun _ => markSkippedProof none)
      (keepWhereDecls := keepWhereDecls)).getD stx
    else stx
  let checkpoint := { before with messages := {}, infoState := { enabled := false } }
  let mut pending := pending
  for i in [:decls.size] do
    let decl := decls[i]!
    let some original := restoreSkippedProof? decl | continue
    let some name := memberName? decl | continue
    let some (.thmInfo signature) := after.find? name | continue
    let cached ← IO.mkRef (none : Option (Option ProofReplay))
    let replay : IO (Option ProofReplay) := do
      if let some result ← cached.get then return result
      let revised := if isMutual then template.setArg 1 (template[1].setArg i original) else original
      let result ← match ← runElabCommand ctx checkpoint (elaborate revised) with
        | .error _ => pure none
        | .ok (_, replayed) => pure do
          let .thmInfo actual ← replayed.env.find? name | none
          guard (actual.levelParams == signature.levelParams && actual.type == signature.type)
          let auxiliaries := newLocalConstants checkpoint.env replayed.env |>.filter (!members.contains ·)
          return { root := name, env := replayed.env, auxiliaries := Std.HashSet.ofArray auxiliaries }
      cached.set (some result)
      return result
    pending := pending.insert name replay
  proofs.set (some pending)

/-- Install proof-skipping elaborators in this request's environment. The marker
distinguishes an omitted body from a written sorry. -/
private def withExpandedProofSkipping (env : Environment) (mode : SkipProofs)
    (proofs? : Option (IO.Ref (Option DeferredProofs))) (keepWhereDecls : Bool) : Environment := Id.run do
  if let .none := mode then
    if proofs?.isNone then return env
  let skip : Name → Syntax → Bool := match mode with
    | .none => fun _ _ => false
    | .all => fun _ _ => true
    | .some skip => skip
  let env := match (Term.termElabAttribute.getEntries env ``Parser.Term.sorry).head? with
    | none => env
    | some entry =>
      let elaborate : Term.TermElab := fun _ expected? => do
        let type ← match expected? with
          | some type => pure type
          | none => Meta.mkFreshTypeMVar
        Meta.mkLabeledSorry type true true
      Term.termElabAttribute.ext.addEntry env { entry with key := skippedProofKind, value := elaborate }
  return [``Parser.Command.declaration, ``Parser.Command.mutual].foldl (fun env kind =>
    withCommandOverride env kind fun stx => do
      let scope ← Command.getScope
      let revised := sorryTheoremProof (← getEnv) stx (skip scope.currNamespace)
        (fun body => markSkippedProof (proofs?.map fun _ => body)) keepWhereDecls
      let marked := revised.getD stx
      let wasDeferred := if marked.isOfKind ``Parser.Command.mutual then
        marked[1].getArgs.any (fun decl => (restoreSkippedProof? decl).isSome)
        else (restoreSkippedProof? marked).isSome
      if revised.isNone && !(proofs?.isSome && wasDeferred) then
        throwUnsupportedSyntax
      let elaborate := if kind == ``Parser.Command.mutual then Command.elabMutual else Command.elabDeclaration
      let before ← get
      elaborate marked
      if let some proofs := proofs? then
        recordDeferredProofs proofs marked elaborate (← read) before keepWhereDecls) env

/-- The `example` declaration node in a command, if any (through `in` wrappers). -/
partial def exampleDecl? (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``Parser.Command.in then exampleDecl? stx[2]
  else if stx.isOfKind ``Parser.Command.declaration && stx[1].isOfKind ``Parser.Command.example then some stx
  else none

/-- Rewrite `example sig := body` into `def <name> sig := body`, keeping modifiers. -/
partial def exampleToDef (stx : Syntax) (name : Name) : Syntax :=
  if stx.isOfKind ``Parser.Command.in then stx.setArg 2 (exampleToDef stx[2] name)
  else
    let core := stx[1]
    let kw := core[0]
    let b := kw.getPos?.getD 0
    let e := kw.getTailPos?.getD b
    let info := SourceInfo.synthetic b e
    let declId := Syntax.node info ``Parser.Command.declId #[Syntax.ident info name.toString.toSubstring name [], mkNullNode]
    let core' := Syntax.node core.getHeadInfo ``Parser.Command.definition
      #[Syntax.atom info "def", declId, core[1], core[2], mkNullNode]
    stx.setArg 1 core'

/-! ## Processing -/

/-- Load all input headers before any of the submitted commands can run. The caller owns a
single-request process with immutable module files. Its exit releases the imported regions. -/
def loadStrictHeaders (base : BaseEnv) (opts : Options) (sources : Array String) : IO BaseEnv := do
  let load (loaded : Array LoadedHeader) (source : String) := do
    let ictx := Parser.mkInputContext source "-"
    let (header, ps, _) ← Parser.parseHeader ictx
    let text := byteSlice ictx.fileMap.source 0 ps.pos.idx
    if loaded.any (·.matches header text) then return loaded
    -- Lean clears this flag after each import. No elaboration is running during this phase.
    unsafe Lean.enableInitializersExecution
    let (env, msgs) ← processHeader header opts {} ictx
    let simpExtensions ← importedSimpExtensions
    return loaded.push { syntaxTree := header, text, env, messages := allMessages msgs, simpExtensions }
  return { base with strictHeaders := ← sources.foldlM load #[] }

/-- Parse the header of `content` and decide which environment to use. -/
private def prepare (base : BaseEnv) (cfg : ProcessConfig) (content : String) :
    IO (String × Parser.InputContext × Syntax × Parser.ModuleParserState × Array Message ×
      Environment × Array Meta.SimpExtension × Option SourceMap) := do
  let ictx := Parser.mkInputContext content "-"
  -- Lean's syntax offsets index its LF-normalized source, including when slicing a header.
  let content := ictx.fileMap.source
  trace "prepare: input context"
  let (header, ps, msgs) ← Parser.parseHeader ictx
  trace "prepare: header parsed"
  let imports := headerToImports header
  trace s!"prepare: {imports.size} imports"
  if !cfg.ignoreImports then
    if let some entry := base.strictHeaders.find? (·.matches header (byteSlice content 0 ps.pos.idx)) then
      return (content, ictx, header, ps, allMessages msgs ++ entry.messages, entry.env, entry.simpExtensions, none)
  if HeaderSyntax.isModule header == base.env.header.isModule && base.matches imports then
    trace "prepare: header matches"
    return (content, ictx, header, ps, allMessages msgs, base.env, base.simpExtensions, none)
  if cfg.ignoreImports then
    -- Substitute the environment's default header, keeping the body as written.
    let headerText := cfg.headerText?.getD base.headerText
    let body := byteSlice content ps.pos.idx content.utf8ByteSize
    trace "prepare: body sliced"
    let content' := headerText ++ (if body.startsWith "\n" then "" else "\n") ++ body
    let ictx' := Parser.mkInputContext content' "-"
    let (header', ps', msgs') ← Parser.parseHeader ictx'
    let bodyStart := RawPos.ofIdx (ictx'.fileMap.source.utf8ByteSize - body.utf8ByteSize)
    let sourceMap : SourceMap := {
      input := ictx.fileMap.toPosition ps.pos
      content := ictx'.fileMap.toPosition bodyStart }
    trace "prepare: substituted header parsed"
    return (ictx'.fileMap.source, ictx', header', ps', allMessages msgs', base.env, base.simpExtensions, some sourceMap)
  -- Process the imports as written: slow, and the module may be missing.
  let opts := buildOptions cfg
  let (env, msgs') ← processHeader header opts msgs ictx
  return (content, ictx, header, ps, allMessages msgs', env, ← importedSimpExtensions, none)

/-- Elaborate one extra command (given as text) on top of a state, returning its messages.
Used for `#lint`. -/
def runExtraCommand (st : Command.State) (text : String)
    (cancelTk? : Option IO.CancelToken := none) : IO (Array Message × Command.State) := do
  let ictx := Parser.mkInputContext text "<extra>"
  let scope := st.scopes.head!
  let pmctx : Parser.ParserModuleContext :=
    { env := st.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let (cmd, _, pmsgs) := Parser.parseCommand ictx pmctx { : Parser.ModuleParserState } {}
  let cmdCtx : Command.Context :=
    { fileName := "<extra>", fileMap := ictx.fileMap, snap? := none, cancelTk? }
  let st := { st with messages := {} }
  match ← runElabCommand cmdCtx st (Command.elabCommandTopLevel cmd) with
  | .ok (_, st') => return (allMessages pmsgs ++ allMessages st'.messages, st')
  | .error e => return (allMessages pmsgs ++ #[{ fileName := "<extra>", pos := ⟨1, 0⟩, data := e.toMessageData, severity := .error }], st)

/-- Parse-only scans need Lean's namespace stack to qualify declaration names.
Only the built-in scope handlers run during a scan. -/
private def commandAction? (elaborate : Bool) (cmd : Syntax) : Option (Command.CommandElabM Unit) :=
  if elaborate then some (Command.elabCommandTopLevel cmd)
  else if cmd.isOfKind ``Parser.Command.namespace then some (Command.elabNamespace cmd)
  else if cmd.isOfKind ``Parser.Command.section then some (Command.elabSection cmd)
  else if cmd.isOfKind ``Parser.Command.end then some (Command.elabEnd cmd)
  else none

private partial def hasLocalVariables (cmd : Syntax) : Bool :=
  cmd.isOfKind ``Parser.Command.in &&
    (cmd[0].isOfKind ``Parser.Command.variable || hasLocalVariables cmd[2])

private def sameSourceScope (before after : Command.Scope) : Bool :=
  before.header == after.header && before.currNamespace == after.currNamespace &&
  before.openDecls == after.openDecls && before.levelNames == after.levelNames &&
  before.varUIds == after.varUIds && before.includedVars == after.includedVars &&
  before.omittedVars == after.omittedVars && before.opts == after.opts &&
  before.isNoncomputable == after.isNoncomputable &&
  before.varDecls.isEqv after.varDecls (fun a b => a.raw == b.raw) &&
  before.attrs.isEqv after.attrs (fun a b => a.raw == b.raw)

/-- Process `content` on top of `base`. Throws an `IO.userError timeoutMarker` on cancellation. -/
def process (base : BaseEnv) (cfg : ProcessConfig) (content : String) : IO Processed := do
  checkCancellation cfg.cancelTk?
  trace "process: start"
  let (content, ictx, header, ps0, headerMsgs, env0, simpExtensions, sourceMap?) ← prepare base cfg content
  trace "process: prepared"
  let opts := buildOptions cfg
  let t0 ← IO.monoMsNow
  let readerExtensions ← if cfg.captureReaderEnv then scopedEnvExtensionsRef.get else pure #[]
  -- Global extension entries reach the saved scope as well as the active one.
  let commandEnv := readerExtensions.foldl (fun env ext => ext.pushScope env) env0
  let commandEnv := withExpandedProofSkipping commandEnv cfg.skipExpandedProofs
    cfg.deferredProofs? cfg.keepWhereDecls
  let commandEnv := cfg.deferredProofs?.elim commandEnv fun proofs =>
    withCommandOverride commandEnv ``Parser.Command.printAxioms (printAxiomsWithDeferredProofs proofs)
  let commandEnv := if cfg.skipEvaluations then
    [``Parser.Command.eval, ``Parser.Command.evalBang].foldl
      (fun env kind => withCommandOverride env kind (fun _ => pure ())) commandEnv
    else commandEnv
  let commandEnv := if cfg.captureDeclarationUniverses then withDeclarationUniverses commandEnv
    else commandEnv
  let mut st := Command.mkState commandEnv {} opts
  trace "process: state made"
  let mut ps := ps0
  let mut cmds : Array CmdInfo := #[]
  let mut idx := 0
  let mut done := false
  while !done do
    checkCancellation cfg.cancelTk?
    let scopesBefore := st.scopes
    let scopeDepthBefore := scopesBefore.length
    let scope := scopesBefore.head!
    let pmctx : Parser.ParserModuleContext :=
      { env := st.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let cmdPos := ps.pos
    let (cmd, ps', pmsgs) := Parser.parseCommand ictx pmctx ps {}
    trace s!"process: parsed command {idx} at {cmdPos.idx}"
    ps := ps'
    if Parser.isTerminalCommand cmd then
      done := true
      -- Still record parse errors produced while looking for the next command.
      if (allMessages pmsgs).size > 0 then
        cmds := cmds.push {
          index := idx, stx := cmd, elabStx := cmd, startPos := cmdPos, endPos := ps.pos
          currNamespace := scope.currNamespace, openDecls := scope.openDecls
          messages := allMessages pmsgs, trees := #[], wallMs := 0, heartbeats := 0
          envBefore := st.env, envAfter := st.env, newConsts := #[] }
      continue
    let mark := fun body val =>
      if cfg.deferredProofs?.isSome then markSkippedProof (some body) val else val
    let skipped? := match cfg.skipProofs with
      | .none => none
      | .all => sorryTheoremProof st.env cmd (mark := mark) (keepWhereDecls := cfg.keepWhereDecls)
      | .some p => sorryTheoremProof st.env cmd (p scope.currNamespace) mark cfg.keepWhereDecls
    let elabStx := skipped?.getD cmd
    let envBefore := st.env
    let hb0 ← IO.getNumHeartbeats
    let w0 ← IO.monoMsNow
    let mut messages := allMessages pmsgs
    let mut trees : Array InfoTree := #[]
    let mut aborted? : Option String := none
    if let some action := commandAction? cfg.elaborate elabStx then
      let snap? : Option (Language.SnapshotBundle Language.DynamicSnapshot) ←
        if cfg.captureTacticSnapshots then
          pure <| some { old? := none, new := ← IO.Promise.new }
        else pure none
      let cmdCtx : Command.Context :=
        { cmdPos, fileName := ictx.fileName, fileMap := ictx.fileMap, snap?, cancelTk? := cfg.cancelTk? }
      -- Older compilers append each command's trees to the incoming forest.
      let st0 := { st with messages := {}, infoState := { st.infoState with trees := {} } }
      match ← runElabCommand cmdCtx st0 action with
      | .ok (_, st') =>
        messages := messages ++ allMessages st'.messages
        trees := st'.infoState.trees.toArray
        st := st'
      | .error e =>
        -- `maxRecDepth`, stack overflow and the like: record as an error at the command.
        let msg ← e.toMessageData.toString
        aborted? := some msg
        messages := messages.push {
          fileName := ictx.fileName, pos := ictx.fileMap.toPosition cmdPos
          endPos := some (ictx.fileMap.toPosition ps.pos), data := e.toMessageData, severity := .error }
    let w1 ← IO.monoMsNow
    let hb1 ← IO.getNumHeartbeats
    trace s!"process: elaborated command {idx}"
    let mut exampleEnv? := none
    if cfg.elaborate && cfg.elaborateExamples then
      if let some decl := exampleDecl? cmd then
        let kwPos := ictx.fileMap.toPosition (decl[1][0].getPos?.getD cmdPos)
        let name := Name.mkSimple s!"_example_{kwPos.line}_{kwPos.column}"
        let stx' := exampleToDef elabStx name
        let cmdCtx : Command.Context :=
          { cmdPos, fileName := ictx.fileName, fileMap := ictx.fileMap, snap? := none, cancelTk? := cfg.cancelTk? }
        if let .ok (_, st') ←
            runElabCommand cmdCtx { st with messages := {} } (Command.elabCommandTopLevel stx') then
          -- The definition lands in the current namespace; find it among the new constants.
          let added := newLocalConstants st.env st'.env
          match added.find? (fun n => n.toString.endsWith name.toString) with
          | some n => exampleEnv? := some (n, st'.env)
          | none => pure ()
    let newConsts := if cfg.elaborate then newLocalConstants envBefore st.env else #[]
    cmds := cmds.push {
      index := idx, stx := cmd, elabStx, startPos := cmd.getPos?.getD cmdPos
      endPos := cmd.getTailPos?.getD ps.pos
      currNamespace := scope.currNamespace, openDecls := scope.openDecls, levelNames := scope.levelNames
      hasSectionVars := !scope.varDecls.isEmpty || hasLocalVariables cmd
      scopeDepthAfter := st.scopes.length - 1
      openedScopeHeaders := ((st.scopes.take (st.scopes.length - scopeDepthBefore)).reverse.map (·.header)).toArray
      scopeHeadersAfter := st.scopes.map (·.header)
      scopeChanged := !scopesBefore.isEqv st.scopes sameSourceScope
      messages, trees, wallMs := w1 - w0, heartbeats := hb1 - hb0
      envBefore, envAfter := st.env, newConsts, skipped := skipped?.isSome, aborted?, exampleEnv? }
    idx := idx + 1
  let t1 ← IO.monoMsNow
  let mut lintMsgs : Array String := #[]
  if cfg.elaborate && (cfg.runEnvLinters || cfg.mathlibOptions) then
    let (msgs, _) ← runExtraCommand st "#lint" cfg.cancelTk?
    for m in msgs do
      checkCancellation cfg.cancelTk?
      let s ← m.data.toString
      lintMsgs := lintMsgs.push (if s.endsWith "\n" then s else s ++ "\n")
  checkCancellation cfg.cancelTk?
  trace "process: done"
  let readerEnv? := if cfg.captureReaderEnv then Id.run do
    let mut env := st.env
    for _ in [:st.scopes.length] do
      env := readerExtensions.foldl (fun env ext => ext.popScope env) env
    return some env
  else none
  return {
    content, inputCtx := ictx, header, headerMessages := headerMsgs, bodyPos := ps0.pos
    importEnv := env0, simpExtensions, cmds, state := st, readerEnv?, opts, elabMs := t1 - t0
    envLinterMessages := lintMsgs, sourceMap? }

/-- All Lean messages of a processed file, in order. -/
def Processed.allMessages (p : Processed) : Array Message :=
  p.headerMessages ++ p.cmds.flatMap (·.messages)

/-- Lean messages in the API's buckets, plus linter output. -/
def Processed.leanMessages (p : Processed) (cancelTk? : Option IO.CancelToken := none) : IO Msgs := do
  let mut m ← bucketMessages p.allMessages cancelTk?
  for s in p.envLinterMessages do
    -- `#lint` findings carry no useful position in our scratch context; report them plain.
    m := m.warning s
  return m

/-- Does the file have any Lean error (header or commands)? -/
def Processed.hasErrors (p : Processed) : Bool :=
  p.allMessages.any (·.severity == .error)

/-- Every remaining error must match an original message at a surviving source position.
Each edit stage is relative to the source produced by the preceding stage. -/
def preservesErrors (before after : Processed) (stages : Array (Array Edit)) : IO Bool := do
  if !after.hasErrors then return true
  if !before.hasErrors then return false
  let stages := stages.map orderedEdits
  let mut remaining : Std.HashMap (Nat × String) Nat := {}
  for m in before.allMessages do
    if m.severity != .error then continue
    let start := (before.inputCtx.fileMap.ofPosition m.pos).idx
    let shifted := stages.foldl (fun pos edits => pos.bind (editedPosition? edits)) (some start)
    let some pos := shifted | continue
    let key := (pos, ← m.data.toString)
    remaining := remaining.insert key (remaining.getD key 0 + 1)
  for m in after.allMessages do
    if m.severity != .error then continue
    let key := ((after.inputCtx.fileMap.ofPosition m.pos).idx, ← m.data.toString)
    let count := remaining.getD key 0
    if count == 0 then return false
    remaining := remaining.insert key (count - 1)
  return true

/-- Run a scratch `CommandElabM` computation. Use the final environment and root scope for
fully qualified output, or restore the environment and scope captured for a declaration. -/
def Processed.runCmd (p : Processed) (x : Command.CommandElabM α) (extraOpts : Options := {})
    (cancelTk? : Option IO.CancelToken := none) (context? : Option ContextInfo := none) : IO α := do
  let env := (context?.map (·.env)).getD p.state.env
  let opts := mergeOptions ((context?.map (·.options)).getD p.opts) extraOpts
  let scope : Command.Scope := {
    header := "", opts
    currNamespace := (context?.map (·.currNamespace)).getD .anonymous
    openDecls := (context?.map (·.openDecls)).getD [] }
  let st := { p.state with env, messages := {}, scopes := [scope] }
  let ctx : Command.Context :=
    { fileName := p.inputCtx.fileName, fileMap := p.inputCtx.fileMap, snap? := none, cancelTk? }
  match ← runElabCommand ctx st x with
  | .ok (a, _) => return a
  | .error e => throw (IO.userError (← e.toMessageData.toString))

/-- Run a `MetaM` computation on the final environment (root scope). -/
def Processed.runMeta (p : Processed) (x : MetaM α) (extraOpts : Options := {}) : IO α :=
  p.runCmd (Command.liftTermElabM x) extraOpts

/-- Run a `MetaM` computation in a specific environment with the request's options. -/
def runMetaIn (env : Environment) (opts : Options) (x : MetaM α) (lctx : LocalContext := {}) : IO α := do
  let ctx : Core.Context := { fileName := "-", fileMap := FileMap.ofString "", options := opts }
  let st : Core.State := { env }
  let ((a, _), _) ← (x.run { lctx } {}).toIO ctx st
  return a

end EurekaEngine
