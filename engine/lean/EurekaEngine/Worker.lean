import EurekaEngine
import EurekaEngine.Deadline
import EurekaEngine.StrictProcess

open Lean

namespace EurekaEngine.Worker

/-- Worker command line: `--imports TEXT` (newline-separated import lines) and `--name NAME`. -/
structure WorkerArgs where
  headerText : String := "import Mathlib"
  name : String := "lean"

partial def parseArgs : List String → WorkerArgs → WorkerArgs
  | "--imports" :: v :: rest, a => parseArgs rest { a with headerText := v.replace "\\n" "\n" }
  | "--name" :: v :: rest, a => parseArgs rest { a with name := v }
  | _ :: rest, a => parseArgs rest a
  | [], a => a

def configuredArgs (argv : List String) (imports? : Option String) : WorkerArgs :=
  let args := parseArgs argv {}
  { args with headerText := (imports?.map (·.replace "\\n" "\n")).getD args.headerText }

/-- The isolated worker receives an unsigned millisecond deadline from its parent. -/
def strictDeadline? (argv : List String) : Except String (Option UInt32) := do
  if argv.head? != some "--strict-request" then return none
  let some milliseconds := argv[1]?.bind String.toNat?
    | throw "missing strict-import deadline"
  if milliseconds ≥ UInt32.size then
    throw s!"strict-import deadline exceeds {UInt32.size - 1} milliseconds"
  return some milliseconds.toUInt32

private def responseLine (id result : Json) : String :=
  (Json.mkObj [("id", id), ("result", result)]).compress

private def writeResponse (out : IO.FS.Stream) (line : String) : IO Unit := do
  out.putStrLn line
  out.flush

def respond (out : IO.FS.Stream) (id : Json) (result : Json) : IO Unit :=
  writeResponse out (responseLine id result)

/-- A line submitted to an isolated frontend returns one tool result. -/
abbrev StrictRunner := String → Json → Float → IO Json

private def loadRequestHeaders (base : BaseEnv) (opts : Options) (tool : String) (args : Json) : IO BaseEnv := do
  if tool == "merge" then
    let docs := (args.getObjValAs? (Array String) "documents").toOption.getD #[]
    let reparse := (args.getObjValAs? Bool "reparse").toOption.getD true
    if reparse then
      let .ok header ← (strictMergeHeader docs).run | return base
      return ← loadStrictHeaders base opts (docs.push header.text)
    return ← loadStrictHeaders base opts docs
  let content := (args.getObjValAs? String "content").toOption.toList
  let formal := if tool == "verify_proof" then (args.getObjValAs? String "formal_statement").toOption.toList else []
  loadStrictHeaders base opts (formal ++ content).toArray

private def handleWithWatchdog (watchdog : Deadline.Watchdog) (base : BaseEnv) (line : String)
    (out : IO.FS.Stream) (runStrict? : Option StrictRunner) : IO Unit := do
  let req ← match Json.parse line with
    | .ok j => pure j
    | .error e =>
      respond out .null (Fatal.toJson (.user s!"invalid request JSON: {e}"))
      return
  let id := (req.getObjVal? "id").toOption.getD .null
  let tool := match req.getObjVal? "tool" with
    | .ok (.str t) => t
    | _ => ""
  let args := (req.getObjVal? "args").toOption.getD (Json.mkObj [])
  let timeout ← match requestTimeout args with
    | .ok seconds => pure seconds
    | .error error =>
      respond out id error.toJson
      return
  let milliseconds := (timeout * 1000).toUInt32
  if milliseconds == 0 then
    respond out id (deadlineError timeout).toJson
    return
  let strict := (args.getObjValAs? Bool "ignore_imports").toOption == some false
  if strict then
    if let some run := runStrict? then
      let result ← try run line id timeout
                   catch e => pure (Fatal.toJson (.internal (toString e)))
      respond out id result
      return
  let response ← match Tools.find? tool with
    | none => pure (responseLine id (Fatal.toJson (.user s!"Unknown tool: {tool}")))
    | some run => do
      let (tk, encoded) ← watchdog.withTimeout milliseconds fun tk => do
        let outcome ← (do
          let base ← if strict then do
            match ← (CommonArgs.parse args).run with
            | .ok common => loadRequestHeaders base (buildOptions (common.toConfig (some tk))) tool args
            | .error _ => pure base
          else pure base
          (run base args (some tk)).run : IO _).toBaseIO
        let result := match outcome with
          | .ok (.ok j) => j
          | .ok (.error f) => f.toJson
          | .error e => Fatal.toJson (.internal (toString e))
        return (tk, responseLine id result)
      if ← tk.isSet then pure (responseLine id (deadlineError timeout).toJson)
      else pure encoded
  writeResponse out response

/-- Handle a single request. A disposable worker passes `none` to load strict imports here. -/
def handle (base : BaseEnv) (line : String) (out : IO.FS.Stream)
    (runStrict? : Option StrictRunner := some (StrictProcess.run base)) : IO Unit :=
  Deadline.withWatchdog fun watchdog => handleWithWatchdog watchdog base line out runStrict?

/-- Load a complete configured header using Lean's import visibility and module mode. -/
private def loadConfiguredEnvironment (args : WorkerArgs) (err : IO.FS.Stream) : IO BaseEnv := do
  let ictx := Parser.mkInputContext (args.headerText ++ "\n") "<header>"
  let (header, ps, msgs) ← Parser.parseHeader ictx
  for m in allMessages msgs do
    err.putStrLn (← m.toString)
  if msgs.hasErrors then
    throw <| IO.userError "invalid worker import header"
  unless ps.pos.idx == ictx.fileMap.source.utf8ByteSize do
    let pos := ictx.fileMap.toPosition ps.pos
    throw <| IO.userError s!"<header>:{pos.line}:{pos.column}: expected only import declarations in the worker header"
  unsafe Lean.enableInitializersExecution
  let (env, diagnostics) ← Elab.processHeader header {} {} ictx
  for m in allMessages diagnostics do
    err.putStrLn (← m.toString)
  if diagnostics.hasErrors then
    throw <| IO.userError "could not load worker import header"
  let simpExtensions ← importedSimpExtensions
  return {
    name := args.name, headerText := args.headerText, imports := Elab.headerToImports header
    env, simpExtensions }

/-- Announce the loaded environment, then handle requests until EOF. -/
def serve (base : BaseEnv) (importMs : Nat) (stdin out : IO.FS.Stream)
    (runStrict : StrictRunner := StrictProcess.run base) : IO Unit :=
  Deadline.withWatchdog fun watchdog => do
    out.putStrLn (Json.mkObj [("event", "ready"), ("environment", base.name),
      ("imports", toJson (base.imports.map (toString ·.module))), ("import_ms", importMs)]).compress
    out.flush
    repeat
      let line ← stdin.getLine
      unless line.endsWith "\n" do return
      let line := rtrim line
      if line.isEmpty then continue
      try
        handleWithWatchdog watchdog base line out (some runStrict)
      catch e =>
        respond out .null (Fatal.toJson (.internal s!"worker failure: {e}"))

/-- Load the configured environment before announcing readiness or reading a request. -/
def serveWarm (args : WorkerArgs) (stdin out err : IO.FS.Stream)
    (sysroot? : Option System.FilePath := none) : IO Unit := do
  let start ← IO.monoMsNow
  let base ← loadConfiguredEnvironment args err
  serve base ((← IO.monoMsNow) - start) stdin out (StrictProcess.run base sysroot?)

end EurekaEngine.Worker
