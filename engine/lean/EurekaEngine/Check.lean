/-
Eureka Engine: the `check` tool, and the request plumbing shared by every tool.
-/
import Lean
import EurekaEngine.Compat
import EurekaEngine.Util
import EurekaEngine.Frontend
import EurekaEngine.ElaboratedDecls

open Lean Elab

namespace EurekaEngine

/-- A tool: takes the base environment, the request arguments and a cancel token. -/
abbrev Tool := BaseEnv → Json → Option IO.CancelToken → EngineM Json

/-- The arguments every tool accepts. -/
structure CommonArgs where
  mathlibOptions : Bool
  runEnvLinters : Bool
  globalOptions : Options
  ignoreImports : Bool
  timeoutSeconds : Float
  delabOptions : Options
  verbosity : Nat
deriving Inhabited

def requestTimeout (args : Json) : Except Fatal Float := do
  let seconds ← Args.readFloat args "timeout_seconds" 120
  unless seconds > 0 && seconds * 1000 < UInt32.size.toFloat do
    throw (.user "invalid args: timeout_seconds: must be positive and fit in an unsigned 32-bit millisecond deadline")
  return seconds

def CommonArgs.parse (args : Json) : EngineM CommonArgs := do
  return {
    mathlibOptions := ← Args.bool args "mathlib_options" false
    runEnvLinters := ← Args.bool args "run_env_linters" false
    globalOptions := ← Args.options args "global_options"
    ignoreImports := ← Args.bool args "ignore_imports" true
    timeoutSeconds := ← liftExcept (requestTimeout args)
    delabOptions := ← Args.options args "delab_options" (onlyPP := true)
    verbosity := ← Args.nat args "verbosity" 0 }

def CommonArgs.toConfig (c : CommonArgs) (cancelTk? : Option IO.CancelToken) : ProcessConfig :=
  { ignoreImports := c.ignoreImports, mathlibOptions := c.mathlibOptions
    runEnvLinters := c.runEnvLinters, globalOptions := c.globalOptions, cancelTk? }

/-- Pretty-printer options for the tools that print Lean terms: the `verbosity` preset with
`delab_options` on top. -/
def CommonArgs.ppOptions (c : CommonArgs) : Options := Id.run do
  let mut o : Options := {}
  if c.verbosity ≥ 1 then
    o := o.setBool `pp.funBinderTypes true
    o := o.setBool `pp.piBinderTypes true
    o := o.setBool `pp.coercions.types true
    o := o.setBool `pp.numericTypes true
    o := o.setBool `pp.natLit true
    o := o.setBool `pp.fieldNotation false
    o := o.setBool `pp.unicode.fun true
  if c.verbosity ≥ 2 then
    o := o.setBool `pp.explicit true
    o := o.setBool `pp.universes true
    o := o.setBool `pp.fullNames true
  return mergeOptions o c.delabOptions

/-- Keep non-default literal types when writing an elaborated expression as Lean source. -/
def annotateNumeralTypes (type : Expr) : Expr :=
  type.replace fun e =>
    if e.isAppOfArity ``OfNat.ofNat 3 && !(e.getArg! 0).isConstOf ``Nat then
      some <| mkMData (KVMap.empty.setBool `pp.numericTypes true) e
    else if e.isAppOfArity ``OfScientific.ofScientific 5 && !(e.getArg! 0).isConstOf ``Float then
      -- The scientific literal printer ignores pp.numericTypes. Show the
      -- elaborated application, which carries the type as its first argument.
      some <| mkMData (KVMap.empty.setBool `pp.explicit true) e
    else none

/-- Return print options when instance synthesis would change a hidden argument. -/
def changedInstanceAnalysis? (e : Expr) : MetaM (Option PrettyPrinter.Delaborator.OptionsPerPos) := do
  let analyze (check : Bool) := withOptions (·.setBool `pp.analyze.checkInstances check) <|
    PrettyPrinter.Delaborator.topDownAnalyze e
  let unchecked ← analyze false
  let hidden := Std.HashSet.ofList <| unchecked.toList.filterMap fun (pos, options) =>
    if options.getBool `pp.analysis.skip false then some pos.asNat else none
  let checked ← analyze true
  if checked.toList.any (fun (pos, options) =>
      hidden.contains pos.asNat && options.getBool `pp.analysis.namedArg false) then
    return some checked
  return none

/-- Pretty-print an expression in an environment at the root scope. -/
def ppIn (env : Environment) (opts : Options) (e : Expr) : IO String :=
  runMetaIn env opts do
    let e := annotateNumeralTypes e
    unless opts.contains `pp.analyze || opts.contains `pp.analyze.checkInstances do
      if let some analysis ← changedInstanceAnalysis? e then
        return (← PrettyPrinter.ppExprWithInfos e analysis).fmt.pretty
    return (← Meta.ppExpr e).pretty

def Selection.parse (args : Json) (theoremsOnlyDefault : Bool := true) : EngineM Selection := do
  return {
    names? := ← Args.strList? args "names"
    indices? := ← Args.intList? args "indices"
    theoremsOnly := ← Args.bool args "theorems_only" theoremsOnlyDefault }

/-- Render a deadline to the nearest millisecond, keeping at least one decimal place. -/
def formatSeconds (t : Float) : String := Id.run do
  let millis := (t * 1000).round.toUInt64.toNat
  let whole := millis / 1000
  let remainder := millis % 1000
  let tenths := remainder / 100
  let hundredths := remainder / 10 % 10
  let thousandths := remainder % 10
  if thousandths != 0 then return s!"{whole}.{tenths}{hundredths}{thousandths}"
  if hundredths != 0 then return s!"{whole}.{tenths}{hundredths}"
  return s!"{whole}.{tenths}"

/-- The timeout result shared by the frontend and both worker modes. -/
def deadlineError (seconds : Float) : Fatal :=
  .runtime s!"lean worker timeout after {formatSeconds seconds}s" (some "LeanTimeout")

/-- Run a Lean action, converting cancellation into the API's timeout error. -/
def tryLeanIO (timeoutSeconds : Float) (action : IO α) : EngineM α := do
  match ← action.toBaseIO with
  | .ok result => return result
  | .error e =>
    if toString e == timeoutMarker then
      throw (deadlineError timeoutSeconds)
    else
      internalError (toString e)

/-- Run the frontend, converting cancellation into the API's timeout error. -/
def runProcess (base : BaseEnv) (cfg : ProcessConfig) (content : String)
    (timeoutSeconds : Float) : EngineM Processed :=
  tryLeanIO timeoutSeconds (process base cfg content)

/-- Lean's instance name generator uses the stem `inst`. Extraction can also report a
source-position name when there is no elaborated constant. -/
private def couldBeReportedInstanceName : Name → Bool
  | .str ns stem => stem.startsWith "inst" || (ns.isAnonymous && stem.startsWith "_decl_")
  | _ => false

def Selection.requestsReportedInstances (sel : Selection) : Bool :=
  !sel.theoremsOnly && sel.names?.any (fun names => names.any (couldBeReportedInstanceName ·.toName))

private def SkipProofs.withFilter (mode : SkipProofs) (skip : Name → Syntax → Bool) : SkipProofs :=
  match mode with
  | .none => .some skip
  | .all => .all
  | .some previous => .some fun ns decl => previous ns decl || skip ns decl

private def prepareScannedSelection (cfg : ProcessConfig) (sel : Selection)
    (decls : Array (SynDecl × Name)) (allowReportedInstances : Bool) : EngineM PreparedSelection := do
  let pending := allowReportedInstances && sel.requestsReportedInstances && decls.any (·.1.isAnonymousInstance)
  match resolveSelection sel decls (deferName := fun name => pending && couldBeReportedInstanceName name) with
  | .error e => userError e
  | .ok selected =>
    let skip (_ : Name) (decl : Syntax) :=
      decl.getPos?.any (!selected.includesStart ·)
    return {
      config := { cfg with skipProofs := cfg.skipProofs.withFilter skip }
      selected? := some selected
      scanned? := if pending then some decls else none }

/-- The common response fields, with elapsed time measured after formatting diagnostics. -/
def baseResponse (p : Processed) (toolMsgs : Msgs) (started : Nat) (timings : Array (String × Json))
    (cancelTk? : Option IO.CancelToken)
    (content := if p.content.endsWith "\n" then p.content else p.content ++ "\n") :
    IO (Array (String × Json)) := do
  let lean ← p.leanMessages cancelTk?
  let tool := if p.headerSubstituted then
    toolMsgs.info "The imports did not match the environment's default header; the default header was substituted (ignore_imports=true)"
    else toolMsgs
  let fields := #[("content", Json.str content), ("lean_messages", toJson lean), ("tool_messages", toJson tool)]
  let fields := p.sourceMap?.elim fields (fun positions => fields.push ("source_map", toJson positions))
  let total := (← nowMs) - started
  return fields.push ("timings", Json.mkObj (timings.push ("total_ms", toJson total)).toList)

private def whereContains (decl : SynDecl) (pos : RawPos) : Bool :=
  (do
    let (part, _) ← decl.body?.bind attachedWherePart?
    let start ← part.getPos?
    let stop ← part.getTailPos?
    return start.idx ≤ pos.idx && pos.idx ≤ stop.idx).getD false

private partial def containsWrittenPosition (cmd : CmdInfo) (stx : Syntax) (pos : RawPos) : Bool :=
  match invocationRange cmd stx with
  | some (start, stop) => start ≤ pos.idx && pos.idx < stop
  | none => stx.getArgs.any (fun child => containsWrittenPosition cmd child pos)

/-- Filter messages from skipped proofs and provisional proofs excluded by the final selection. -/
def restrictToSelection (p : Processed) (only? : Option ResolvedSelection)
    (provisional? : Option ResolvedSelection := none) (keepWhereDecls : Bool := false) : Processed :=
  match only? with
  | none => p
  | some only =>
    let fm := p.inputCtx.fileMap
    { p with cmds := p.cmds.map fun c =>
        -- Custom syntax can change command boundaries after the parse-only scan.
        let decls := declsInCommand c.index c.stx
        if c.skipped && !decls.any (only.includes ·) then { c with messages := #[] }
        else if !c.skipped && !provisional?.any (fun selected => decls.any (selected.includes ·)) then c
        else
          let unselected := decls.filter (!only.includes ·)
          let provisionalProofs := unselected.filter fun d => d.isTheorem && provisional?.any (·.includes d)
          { c with messages := c.messages.filter fun m =>
              let pos := fm.ofPosition m.pos
              if m.severity == .error then
                !provisionalProofs.any (proofContains · pos) &&
                  !(keepWhereDecls && unselected.any (fun d => d.isTheorem && whereContains d pos))
              else !unselected.any (·.containsPos pos) } }
where
  proofContains (decl : SynDecl) (pos : RawPos) : Bool :=
    (do
      let body ← decl.body?
      let start ← body.getPos?
      let stop ← body.getTailPos?
      return start.idx ≤ pos.idx && pos.idx ≤ stop.idx).getD false

/-! ## Process a declaration selection -/

structure ProcessedDeclarations where
  processed : Processed
  declarations : Array Decl
  expandedSelection : Bool := false
  generatedAliases : Std.HashMap Name Name := {}

/-- A custom command can emit declarations absent from the parse-only scan. -/
private partial def mayExpandToDeclaration (stx : Syntax) : Bool :=
  if stx.isOfKind ``Parser.Command.in then
    mayExpandToDeclaration stx[0] || mayExpandToDeclaration stx[2]
  else if stx.isOfKind ``Parser.Command.mutual then
    stx[1].getArgs.any mayExpandToDeclaration
  else
    (declsInCommand 0 stx).isEmpty &&
      ![``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end, ``Parser.Command.open,
        ``Parser.Command.set_option, ``Parser.Command.variable, ``Parser.Command.universe,
        ``Parser.Command.include, ``Parser.Command.omit, ``Parser.Command.check, ``Parser.Command.eval,
        ``Parser.Command.evalBang].contains stx.getKind

/-- Discover command-generated declarations without running theorem proofs or evaluations. -/
def discoverExpandedDeclarations (base : BaseEnv) (cfg : ProcessConfig) (parsed : Processed)
    (content : String) (timeout : Float) : EngineM (Option (Processed × Array Decl)) := do
  unless cfg.elaborate && parsed.cmds.any (fun c => !c.messages.isEmpty || mayExpandToDeclaration c.stx) do
    return none
  let discoveryCfg := { cfg with
    skipExpandedProofs := .all
    deferredProofs? := none
    skipEvaluations := true
    elaborateExamples := false
    mathlibOptions := false
    globalOptions := buildOptions cfg
    runEnvLinters := false }
  let discovered ← runProcess base discoveryCfg content timeout
  let decls ← stableGeneratedNames <$> tryIO (collectElaboratedDecls discovered)
  return some (discovered, decls)

-- A macro can emit several names at one position. Conversely, duplicate names written
-- at different positions must remain separate selections.
private def declarationKeyAt (name : Name) (pos? : Option RawPos) : Name :=
  .num name (pos?.elim 0 fun pos => pos.idx + 1)

def declarationKey (decl : Decl) (eraseMacroScopes := false) : Name :=
  let name := (decl.name?.map userFacingName).getD decl.userName
  let name := if eraseMacroScopes then name.eraseMacroScopes else name
  declarationKeyAt name (decl.syn.declId?.bind (·[0].getPos?))

/-- Key for a named theorem at the point when its expanded command is elaborated. -/
def expandedProofKey (ns : Name) (decl : Syntax) (eraseMacroScopes := false) : Name :=
  let id := decl[1][1][0]
  let name := qualifyDeclName ns id.getId
  declarationKeyAt (if eraseMacroScopes then name.eraseMacroScopes else name) id.getPos?

private def restrictExpandedSelection (p : Processed) (all selected : Array Decl) (keepWhereDecls : Bool) :
    Processed := Id.run do
  let keys := Std.HashSet.ofArray (selected.map (declarationKey ·))
  let byCommand := selected.foldl (fun (cmds : Std.HashMap Nat (Array Decl)) d =>
    cmds.insert d.cmd.index ((cmds.getD d.cmd.index #[]).push d)) {}
  let skippedByCommand := all.foldl (fun (cmds : Std.HashMap Nat (Array SynDecl)) d =>
    if d.syn.isTheorem && !keys.contains (declarationKey d) then
      cmds.insert d.cmd.index ((cmds.getD d.cmd.index #[]).push d.syn)
    else cmds) {}
  let cmds := p.cmds.map fun c => Id.run do
    let some skipped := skippedByCommand[c.index]? | return c
    let selectedHere := byCommand.getD c.index #[]
    let written := declsInCommand c.index c.stx
    if selectedHere.isEmpty && !written.isEmpty && written.all (·.isTheorem) then
      return { c with messages := #[] }
    let messages := if keepWhereDecls then c.messages.filter fun m =>
      let pos := p.inputCtx.fileMap.ofPosition m.pos
      if m.severity == .information || !skipped.any (whereContains · pos) then true
      else
        -- Generated sibling declarations can share a synthetic range. Prefer the source
        -- positions of written macro arguments when an omitted where block supplied them.
        let writtenWhere := skipped.any fun d =>
          (d.body?.bind attachedWherePart?).any fun (part, _) => containsWrittenPosition c part pos
        if writtenWhere then selectedHere.any (fun d => containsWrittenPosition c d.syn.decl pos)
        else selectedHere.any (·.syn.containsPos pos)
      else c.messages
    if Lean.version.minor ≥ 24 then
      return { c with messages := messages.filter fun m => m.data.kind != `hasSorry || !m.data.hasSyntheticSorry }
    -- Lean 4.21–4.23 omit the sorry expression from the warning. Declarations emitted by
    -- one macro may share a source position, so restore authored warnings by declaration.
    let some warning := messages.find? (·.data.kind == `hasSorry) | return { c with messages }
    let mut messages := messages.filter (·.data.kind != `hasSorry)
    for d in selectedHere do
      if d.directlyUsesSorry (includeSynthetic := false) then
        let pos := p.inputCtx.fileMap.toPosition ((d.syn.declId?.bind (·[0].getPos?)).getD d.syn.startPos)
        messages := messages.push { warning with pos, endPos := none }
    return { c with messages }
  return { p with cmds }

private def processExpandedSelection (base : BaseEnv) (cfg : ProcessConfig) (content : String)
    (sel : Selection) (timeout : Float) (discovered : Processed) (decls : Array Decl) :
    EngineM ProcessedDeclarations := do
  let selected ← match resolveElaboratedSelection discovered.inputCtx.fileMap sel decls with
    | .error error => userError error
    | .ok selected => pure selected
  let keys := Std.HashSet.ofArray (selected.map (declarationKey ·))
  let skip (ns : Name) (decl : Syntax) := !keys.contains (expandedProofKey ns decl)
  let p ← runProcess base { cfg with skipExpandedProofs := cfg.skipExpandedProofs.withFilter skip } content timeout
  let actual ← stableGeneratedNames <$> tryIO (collectElaboratedDecls p)
  let byKey := actual.foldl (fun (found : Std.HashMap Name Decl) d =>
    found.insert (declarationKey d) d) {}
  let checked := selected.map fun d =>
    match byKey[declarationKey d]? with
    | some found => { found with userName := d.userName }
    | none => { d with name? := none }
  let p := restrictExpandedSelection p actual checked cfg.keepWhereDecls
  if !p.hasErrors then
    let keysAfter := (resolveElaboratedSelection p.inputCtx.fileMap sel actual).map (·.map (declarationKey ·))
    if keysAfter.toOption != some (selected.map (declarationKey ·)) then
      userError "The selected declarations changed during elaboration"
  return {
    processed := { p with elabMs := discovered.elabMs + p.elabMs }
    declarations := checked
    expandedSelection := true
    generatedAliases := generatedAliases actual }

/-- Process a file and return the declarations in its selection. Discovery resolves names
and indices after command expansion. The final pass applies the requested proof policy. -/
def processDeclarations (base : BaseEnv) (cfg : ProcessConfig) (content : String) (sel : Selection)
    (timeout : Float) (allowReportedInstances : Bool := true) : EngineM ProcessedDeclarations := do
  if !sel.isActive then
    let p ← runProcess base cfg content timeout
    let decls ← stableGeneratedNames <$> tryIO (collectElaboratedDecls p)
    return { processed := p, declarations := decls, generatedAliases := generatedAliases decls }
  let parsed ← runProcess base { cfg with
    elaborate := false, skipProofs := .none, skipExpandedProofs := .none, deferredProofs? := none }
    content timeout
  let mut discoveryMs := 0
  if let some (discovered, decls) ← discoverExpandedDeclarations base cfg parsed content timeout then
    if decls.any (·.generated) then
      return ← processExpandedSelection base cfg content sel timeout discovered decls
    discoveryMs := discovered.elabMs
  let selection ← prepareScannedSelection cfg sel (scannedDecls parsed) allowReportedInstances
  let p ← runProcess base selection.config content timeout
  let reported ← if selection.scanned?.isSome then tryIO (collectDecls p) else pure #[]
  let only? ← selection.resolve sel reported
  let provisional? := selection.scanned?.bind fun _ => selection.selected?
  let p := restrictToSelection p only? provisional? selection.config.keepWhereDecls
  let decls ← tryIO (collectDecls p)
  return {
    processed := { p with elabMs := discoveryMs + p.elabMs }
    declarations := decls.filter fun d => only?.all (·.includes d.syn) }

/-! ## check -/

def check (base : BaseEnv) (args : Json) (cancelTk? : Option IO.CancelToken) : EngineM Json := do
  let t0 ← tryIO nowMs
  let content ← Args.str args "content"
  let common ← CommonArgs.parse args
  let sel ← Selection.parse args
  let deferred? ← if sel.isActive then some <$> IO.mkRef (some ({} : DeferredProofs)) else pure none
  let cfg := { common.toConfig cancelTk? with deferredProofs? := deferred?, keepWhereDecls := sel.isActive }
  tryIO (trace "check: args parsed")
  let (selected, deferred) ← try
    let selected ← processDeclarations base cfg content sel common.timeoutSeconds
    let deferred ← match deferred? with
      | some ref => (·.getD {}) <$> tryIO ref.get
      | none => pure {}
    pure (selected, deferred)
  finally
    -- Captured environments contain the elaborator that originally collected the proofs.
    -- Break that reference cycle even if processing timed out or the selection failed.
    if let some ref := deferred? then tryIO (ref.set none)
  let { processed := p, declarations := decls, expandedSelection, .. } := selected
  tryIO (trace "check: decls collected")
  let replay? := if deferred.isEmpty then none else
    some fun name => deferred[name]?.getD (pure none)
  let reports ← tryLeanIO common.timeoutSeconds (reportDecls p decls (cancelTk? := cancelTk?) (replay? := replay?))
  tryIO (trace "check: decls reported")
  let mut tool : Msgs := {}
  for w in validationMessages reports do
    tool := tool.warning w
  if usesOpenPrivate p then
    tool := tool.warning "Candidate uses banned 'open private' command"
  let ranges? := if sel.isActive then
    let ranges := decls.foldl (init := #[]) fun ranges d =>
      let ranges := ranges.push (d.syn.startPos, d.syn.endPos)
      if expandedSelection then ranges.push (d.cmd.startPos, d.cmd.endPos) else ranges
    some (SourceRangeIndex.ofRanges ranges)
    else none
  let visible (pos : RawPos) := ranges?.all (·.contains pos)
  let onlyCmds := if sel.isActive then some (Std.HashSet.ofArray (decls.map (·.cmd.index))) else none
  let owners? := if expandedSelection then some (Std.HashSet.ofArray (decls.filterMap (·.name?))) else none
  for i in ← tryLeanIO common.timeoutSeconds (goalInfos p onlyCmds visible owners? cancelTk?) do
    tool := tool.info i
  let failed := reports.filter (·.failed) |>.map (toString ·.decl.userName)
  let failed := if usesOpenPrivate p then reports.map (toString ·.decl.userName) else failed
  tryIO (trace "check: goal infos done")
  let fields ← tryLeanIO common.timeoutSeconds <|
    baseResponse p tool t0 #[("parse_ms", p.elabMs)] cancelTk?
  tryIO (trace "check: base response built")
  return Json.mkObj <| fields.toList ++ [
    ("okay", Json.bool (!p.hasErrors)),
    ("failed_declarations", toJson failed)]

end EurekaEngine
