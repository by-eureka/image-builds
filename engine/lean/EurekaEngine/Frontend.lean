/-
Eureka Engine: the frontend.

Processes a Lean source string against a pre-imported environment (normally
`import Mathlib`), one command at a time, recording for each command its
messages, info trees, timing and the constants it added. Theorem proofs can be
replaced by `sorry` before elaboration (declaration selection, `elaborate_proofs`).
-/
import Lean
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

def LoadedHeader.matches (entry : LoadedHeader) (header : Syntax) (text : String) : Bool :=
  entry.syntaxTree == header && (entry.messages.isEmpty || entry.text == text)

/-- An imported environment that requests run on top of. -/
structure BaseEnv where
  name : String
  /-- The header text whose imports produced `env`, e.g. `import Mathlib`. -/
  headerText : String
  imports : Array Import
  env : Environment
  strictHeaders : Array LoadedHeader := #[]

/-- Does this header's import list match the base environment's? -/
def BaseEnv.matches (base : BaseEnv) (imports : Array Import) : Bool :=
  let names (xs : Array Import) := (xs.map (·.module)).qsort Name.lt
  names imports == names base.imports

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
  /-- Number of namespace and section frames still open after this command. -/
  scopeDepthAfter : Nat := 0
  openedScopeHeaders : Array String := #[]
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
  cmds : Array CmdInfo
  /-- The command state after the last command. -/
  state : Command.State
  /-- Options the commands were elaborated with. -/
  opts : Options
  elabMs : Nat
  /-- Messages from the `#lint` environment linters, if they were run. -/
  envLinterMessages : Array String := #[]
  /-- Whether the header was replaced by the environment's default header. -/
  headerSubstituted : Bool := false

/-- Which theorem proofs to replace by `sorry` before elaboration. -/
inductive SkipProofs where
  /-- Elaborate everything. -/
  | none
  /-- Skip every theorem proof (`elaborate_proofs=false`). -/
  | all
  /-- Skip the proofs of the theorem commands whose index satisfies the predicate. -/
  | some (skip : Nat → Bool)

structure ProcessConfig where
  ignoreImports : Bool := true
  mathlibOptions : Bool := false
  runEnvLinters : Bool := false
  globalOptions : Options := {}
  skipProofs : SkipProofs := .none
  /-- `false` parses declarations and tracks scope commands without elaborating the declarations. -/
  elaborate : Bool := true
  cancelTk? : Option IO.CancelToken := none
  /-- Header to substitute when ignoring imports; defaults to the base environment's. -/
  headerText? : Option String := none
  /-- Also elaborate each `example` as a named `def` so its type and value can be inspected. -/
  elaborateExamples : Bool := false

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
    stx.getKind.toString.endsWith "lemma" && stx.getNumArgs == 2 && stx[1].getNumArgs ≥ 4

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

/-- Replace the proof of the theorem command `stx` by `sorry`. -/
partial def sorryTheoremProof (env : Environment) (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Parser.Command.in then
    stx.setArg 2 (sorryTheoremProof env stx[2])
  else
    -- Both `declaration` and `lemma` have the decl core at index 1; the body is its last
    -- argument for `theorem` (`theorem declId declSig declVal`) and `lemma`.
    let core := stx[1]
    let bodyIdx := core.getNumArgs - 1
    let body := core[bodyIdx]
    let b := body.getPos?.getD (stx.getPos?.getD 0)
    let e := body.getTailPos?.getD b
    match parseSorryDeclVal env with
    | some val => stx.setArg 1 (core.setArg bodyIdx (setSyntheticRange val b e))
    | none => stx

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
def loadStrictHeaders (base : BaseEnv) (opts : Options) (sources : Array String)
    (useMergeFallback := false) : IO BaseEnv := do
  let load (loaded : Array LoadedHeader) (source : String) := do
    let ictx := Parser.mkInputContext source "-"
    let (header, ps, _) ← Parser.parseHeader ictx
    let text := byteSlice ictx.fileMap.source 0 ps.pos.idx
    if loaded.any (·.matches header text) then return loaded
    -- Lean clears this flag after each import. No elaboration is running during this phase.
    unsafe Lean.enableInitializersExecution
    let (env, msgs) ← processHeader header opts {} ictx
    return loaded.push { syntaxTree := header, text, env, messages := allMessages msgs }
  let mut loaded ← sources.foldlM load #[]
  -- Merge inserts the configured header when reparsing a first document without a header.
  if useMergeFallback && loaded[0]?.any (fun entry => (trim entry.text).isEmpty) then
    loaded ← load loaded base.headerText
  return { base with strictHeaders := loaded }

/-- Parse the header of `content` and decide which environment to use. -/
private def prepare (base : BaseEnv) (cfg : ProcessConfig) (content : String) :
    IO (String × Parser.InputContext × Syntax × Parser.ModuleParserState × Array Message × Environment × Bool) := do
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
      return (content, ictx, header, ps, allMessages msgs ++ entry.messages, entry.env, false)
  if base.matches imports then
    trace "prepare: header matches"
    return (content, ictx, header, ps, allMessages msgs, base.env, false)
  if cfg.ignoreImports then
    -- Substitute the environment's default header, keeping the body as written.
    let headerText := cfg.headerText?.getD base.headerText
    let body := byteSlice content ps.pos.idx content.utf8ByteSize
    trace "prepare: body sliced"
    let body := if body.startsWith "\n" then body else "\n" ++ body
    let content' := headerText ++ body
    let ictx' := Parser.mkInputContext content' "-"
    let (header', ps', msgs') ← Parser.parseHeader ictx'
    trace "prepare: substituted header parsed"
    return (ictx'.fileMap.source, ictx', header', ps', allMessages msgs', base.env, true)
  -- Process the imports as written: slow, and the module may be missing.
  let opts := buildOptions cfg
  let (env, msgs') ← processHeader header opts msgs ictx
  return (content, ictx, header, ps, allMessages msgs', env, false)

/-- Elaborate one extra command (given as text) on top of a state, returning its messages.
Used for `#lint`. -/
def runExtraCommand (st : Command.State) (text : String) : IO (Array Message × Command.State) := do
  let ictx := Parser.mkInputContext text "<extra>"
  let scope := st.scopes.head!
  let pmctx : Parser.ParserModuleContext :=
    { env := st.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let (cmd, _, pmsgs) := Parser.parseCommand ictx pmctx { : Parser.ModuleParserState } {}
  let cmdCtx : Command.Context :=
    { fileName := "<extra>", fileMap := ictx.fileMap, snap? := none, cancelTk? := none }
  let st := { st with messages := {} }
  match ← (Command.elabCommandTopLevel cmd |>.run cmdCtx |>.run st).toIO' with
  | .ok (_, st') => return (allMessages pmsgs ++ allMessages st'.messages, st')
  | .error e => return (allMessages pmsgs ++ #[{ fileName := "<extra>", pos := ⟨1, 0⟩, data := e.toMessageData, severity := .error }], st)

/-- Thrown when the request's cancel token fired during elaboration. -/
def timeoutMarker := "__eureka_timeout__"

/-- Parse-only scans need Lean's namespace stack to qualify declaration names.
Only the built-in scope handlers run during a scan. -/
private def commandAction? (elaborate : Bool) (cmd : Syntax) : Option (Command.CommandElabM Unit) :=
  if elaborate then some (Command.elabCommandTopLevel cmd)
  else if cmd.isOfKind ``Parser.Command.namespace then some (Command.elabNamespace cmd)
  else if cmd.isOfKind ``Parser.Command.section then some (Command.elabSection cmd)
  else if cmd.isOfKind ``Parser.Command.end then some (Command.elabEnd cmd)
  else none

/-- Process `content` on top of `base`. Throws an `IO.userError timeoutMarker` on cancellation. -/
def process (base : BaseEnv) (cfg : ProcessConfig) (content : String) : IO Processed := do
  trace "process: start"
  let (content, ictx, header, ps0, headerMsgs, env0, substituted) ← prepare base cfg content
  trace "process: prepared"
  let opts := buildOptions cfg
  let t0 ← IO.monoMsNow
  let mut st := Command.mkState env0 {} opts
  trace "process: state made"
  let mut ps := ps0
  let mut cmds : Array CmdInfo := #[]
  let mut idx := 0
  let mut done := false
  while !done do
    let scopeDepthBefore := st.scopes.length
    let scope := st.scopes.head!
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
    let skip := match cfg.skipProofs with
      | .none => false
      | .all => (theoremCommand? cmd).isSome
      | .some p => (theoremCommand? cmd).isSome && p idx
    let elabStx := if skip then sorryTheoremProof st.env cmd else cmd
    let envBefore := st.env
    let hb0 ← IO.getNumHeartbeats
    let w0 ← IO.monoMsNow
    let mut messages := allMessages pmsgs
    let mut trees : Array InfoTree := #[]
    let mut aborted? : Option String := none
    if let some action := commandAction? cfg.elaborate elabStx then
      let cmdCtx : Command.Context :=
        { cmdPos, fileName := ictx.fileName, fileMap := ictx.fileMap, snap? := none, cancelTk? := cfg.cancelTk? }
      -- Older compilers append each command's trees to the incoming forest.
      let st0 := { st with messages := {}, infoState := { st.infoState with trees := {} } }
      match ← (action.run cmdCtx |>.run st0).toIO' with
      | .ok (_, st') =>
        messages := messages ++ allMessages st'.messages
        trees := st'.infoState.trees.toArray
        st := st'
      | .error e =>
        if e.isInterrupt then
          throw (IO.userError timeoutMarker)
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
        match ← (Command.elabCommandTopLevel stx' |>.run cmdCtx |>.run { st with messages := {} }).toIO' with
        | .ok (_, st') =>
          -- The definition lands in the current namespace; find it among the new constants.
          let added := (localConstants st'.env).filter fun n => !isLocalConstant st.env n
          match added.find? (fun n => n.toString.endsWith name.toString) with
          | some n => exampleEnv? := some (n, st'.env)
          | none => pure ()
        | .error e => if e.isInterrupt then throw (IO.userError timeoutMarker)
    let newConsts :=
      if cfg.elaborate then
        (localConstants st.env).filter fun n => !isLocalConstant envBefore n
      else #[]
    cmds := cmds.push {
      index := idx, stx := cmd, elabStx, startPos := cmd.getPos?.getD cmdPos
      endPos := cmd.getTailPos?.getD ps.pos
      currNamespace := scope.currNamespace, openDecls := scope.openDecls, levelNames := scope.levelNames
      scopeDepthAfter := st.scopes.length - 1
      openedScopeHeaders := ((st.scopes.take (st.scopes.length - scopeDepthBefore)).reverse.map (·.header)).toArray
      messages, trees, wallMs := w1 - w0, heartbeats := hb1 - hb0
      envBefore, envAfter := st.env, newConsts, skipped := skip, aborted?, exampleEnv? }
    idx := idx + 1
  let t1 ← IO.monoMsNow
  let mut lintMsgs : Array String := #[]
  if cfg.elaborate && (cfg.runEnvLinters || cfg.mathlibOptions) then
    let (msgs, _) ← runExtraCommand st "#lint"
    for m in msgs do
      let s ← m.data.toString
      lintMsgs := lintMsgs.push (if s.endsWith "\n" then s else s ++ "\n")
  trace "process: done"
  return {
    content, inputCtx := ictx, header, headerMessages := headerMsgs, bodyPos := ps0.pos
    importEnv := env0, cmds, state := st, opts, elabMs := t1 - t0
    envLinterMessages := lintMsgs, headerSubstituted := substituted }

/-- All Lean messages of a processed file, in order. -/
def Processed.allMessages (p : Processed) : Array Message :=
  p.headerMessages ++ p.cmds.flatMap (·.messages)

/-- Lean messages in the API's buckets, plus linter output. -/
def Processed.leanMessages (p : Processed) : IO Msgs := do
  let mut m ← bucketMessages p.allMessages
  for s in p.envLinterMessages do
    -- `#lint` findings carry no useful position in our scratch context; report them plain.
    m := m.warning s
  return m

/-- Does the file have any Lean error (header or commands)? -/
def Processed.hasErrors (p : Processed) : Bool :=
  p.allMessages.any (·.severity == .error)

/-- Run a `CommandElabM` computation on the final state (read-only: the state is discarded).
The scopes are reset to the root scope with the request's options, so names pretty-print fully
qualified. -/
def Processed.runCmd (p : Processed) (x : Command.CommandElabM α) (extraOpts : Options := {}) : IO α := do
  let opts := mergeOptions p.opts extraOpts
  let st := { p.state with messages := {}, scopes := [{ header := "", opts }] }
  let ctx : Command.Context :=
    { fileName := p.inputCtx.fileName, fileMap := p.inputCtx.fileMap, snap? := none, cancelTk? := none }
  match ← (x.run ctx |>.run st).toIO' with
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
