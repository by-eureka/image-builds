/-
Eureka Engine worker.

Imports the environment once, then answers JSON requests line by line on stdin:

    {"id": "…", "tool": "check", "args": {...}}

with one JSON line per response on stdout:

    {"id": "…", "result": {...}}

`result` is the tool's response body, or the fatal-error envelope
(`user_error` / `internal_error` / `error` + `error_type`). A `{"event": "ready", …}`
line is printed once the environment is loaded.
-/
import Lean
import EurekaEngine

open Lean EurekaEngine

/-- Worker command line: `--imports TEXT` (newline-separated import lines) and `--name NAME`. -/
structure WorkerArgs where
  headerText : String := "import Mathlib"
  name : String := "lean"

partial def parseArgs : List String → WorkerArgs → WorkerArgs
  | "--imports" :: v :: rest, a => parseArgs rest { a with headerText := v.replace "\\n" "\n" }
  | "--name" :: v :: rest, a => parseArgs rest { a with name := v }
  | _ :: rest, a => parseArgs rest a
  | [], a => a

def respond (out : IO.FS.Stream) (id : Json) (result : Json) : IO Unit := do
  out.putStrLn (Json.mkObj [("id", id), ("result", result)]).compress
  out.flush

/-- Handle one request line. -/
def handle (base : BaseEnv) (line : String) (out : IO.FS.Stream) : IO Unit := do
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
  let timeout := match args.getObjVal? "timeout_seconds" with
    | .ok (.num n) => n.toFloat
    | _ => 120.0
  let tk ← IO.CancelToken.new
  -- A deadline thread per request: it sleeps until the timeout and then sets the cancel token,
  -- which elaboration checks at every heartbeat check. Nothing is shared between threads but the
  -- token (which `IO.asTask` marks for multi-threaded use); a shared `IO.Ref` polled by a
  -- long-lived thread corrupted memory on Lean 4.21 to 4.24. The thread lingers (asleep) after
  -- an early answer, at no cost; the stale token is never read again.
  let ms := (timeout * 1000).toUInt32
  let _ ← IO.asTask (prio := .dedicated) do
    IO.sleep ms
    tk.set
  let result ← match Tools.find? tool with
    | none => pure (Fatal.toJson (.user s!"Unknown tool: {tool}"))
    | some run =>
      match ← (run base args (some tk)).run.toBaseIO with
      | .ok (.ok j) => pure j
      | .ok (.error f) => pure (Fatal.toJson f)
      | .error e => pure (Fatal.toJson (.internal (toString e)))
  respond out id result

def main (argv : List String) : IO UInt32 := do
  let wargs := parseArgs argv {}
  let headerText := (← IO.getEnv "ENGINE_IMPORTS").map (·.replace "\\n" "\n") |>.getD wargs.headerText
  let out ← IO.getStdout
  let stdin ← IO.getStdin
  Lean.initSearchPath (← Lean.findSysroot)
  unsafe Lean.enableInitializersExecution
  let t0 ← IO.monoMsNow
  let ictx := Parser.mkInputContext (headerText ++ "\n") "<header>"
  let (header, _, msgs) ← Parser.parseHeader ictx
  for m in allMessages msgs do
    IO.eprintln (← m.toString)
  let imports := Elab.headerToImports header
  let env ← importModulesCompat imports {}
  let base : BaseEnv := { name := wargs.name, headerText, imports, env }
  let t1 ← IO.monoMsNow
  out.putStrLn (Json.mkObj [("event", "ready"), ("environment", wargs.name),
    ("imports", toJson (imports.map (toString ·.module))), ("import_ms", t1 - t0)]).compress
  out.flush
  repeat
    let line ← stdin.getLine
    if line.isEmpty then
      -- Stdin closed: leave at once rather than waiting for sleeping deadline threads.
      IO.Process.exit 0
    let line := rtrim line
    if line.isEmpty then continue
    try
      handle base line out
    catch e =>
      respond out .null (Fatal.toJson (.internal s!"worker failure: {e}"))
  return 0
