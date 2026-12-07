/-
Eureka Engine: the `check` tool, and the request plumbing shared by every tool.
-/
import Lean
import EurekaEngine.Compat
import EurekaEngine.Util
import EurekaEngine.Frontend
import EurekaEngine.Decls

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

def CommonArgs.parse (args : Json) : EngineM CommonArgs := do
  return {
    mathlibOptions := ← Args.bool args "mathlib_options" false
    runEnvLinters := ← Args.bool args "run_env_linters" false
    globalOptions := ← Args.options args "global_options"
    ignoreImports := ← Args.bool args "ignore_imports" true
    timeoutSeconds := ← Args.float args "timeout_seconds" 120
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

/-- Run the frontend, converting cancellation into the API's timeout error. -/
def runProcess (base : BaseEnv) (cfg : ProcessConfig) (content : String) (timeoutSeconds : Float) : EngineM Processed := do
  match ← (process base cfg content).toBaseIO with
  | .ok p => return p
  | .error e =>
    if toString e == timeoutMarker then
      throw (.runtime s!"lean worker timeout after {formatSeconds timeoutSeconds}s" (some "LeanTimeout"))
    else
      internalError (toString e)

/-- The messages common to every response. -/
def baseResponse (p : Processed) (toolMsgs : Msgs) (timings : Array (String × Json)) : IO (Array (String × Json)) := do
  let lean ← p.leanMessages
  let mut tool := toolMsgs
  if p.headerSubstituted then
    tool := tool.info "The imports did not match the environment's default header; the default header was substituted (ignore_imports=true)"
  let content := if p.content.endsWith "\n" then p.content else p.content ++ "\n"
  return [("content", Json.str content), ("lean_messages", toJson lean), ("tool_messages", toJson tool),
    ("timings", Json.mkObj timings.toList)].toArray

/-- Filter messages of unselected commands out of a processed file. -/
def restrictToSelection (p : Processed) (only? : Option (Std.HashSet Nat)) : Processed :=
  match only? with
  | none => p
  | some only =>
    { p with cmds := p.cmds.map fun c =>
        if only.contains c.index || !c.skipped then c else { c with messages := #[] } }

/-! ## check -/

def check (base : BaseEnv) (args : Json) (cancelTk? : Option IO.CancelToken) : EngineM Json := do
  let t0 ← tryIO nowMs
  let content ← Args.str args "content"
  let common ← CommonArgs.parse args
  let sel ← Selection.parse args
  let cfg := common.toConfig cancelTk?
  tryIO (trace "check: args parsed")
  let (cfg, only?) ← applySelection base cfg content sel
  tryIO (trace "check: selection applied")
  let p ← runProcess base cfg content common.timeoutSeconds
  tryIO (trace "check: processed")
  let p := restrictToSelection p only?
  let decls ← tryIO (collectDecls p)
  tryIO (trace "check: decls collected")
  let decls := match only? with
    | some only => decls.filter fun d => only.contains d.cmd.index
    | none => decls
  let reports ← tryIO (reportDecls p decls)
  tryIO (trace "check: decls reported")
  let mut tool : Msgs := {}
  for w in validationMessages reports do
    tool := tool.warning w
  if usesOpenPrivate p then
    tool := tool.warning "Candidate uses banned 'open private' command"
  for i in ← tryIO (goalInfos p only?) do
    tool := tool.info i
  let failed := reports.filter (·.failed) |>.map (toString ·.decl.userName)
  let failed := if usesOpenPrivate p then reports.map (toString ·.decl.userName) else failed
  let t1 ← tryIO nowMs
  tryIO (trace "check: goal infos done")
  let fields ← tryIO <| baseResponse p tool #[("parse_ms", p.elabMs), ("total_ms", t1 - t0)]
  tryIO (trace "check: base response built")
  return Json.mkObj <| fields.toList ++ [
    ("okay", Json.bool (!p.hasErrors)),
    ("failed_declarations", toJson failed)]

end EurekaEngine
