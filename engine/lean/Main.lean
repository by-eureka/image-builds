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
import EurekaEngine.Worker

open Lean EurekaEngine EurekaEngine.Worker

def main (argv : List String) : IO UInt32 := do
  let wargs := parseArgs argv {}
  let headerText := (← IO.getEnv "ENGINE_IMPORTS").map (·.replace "\\n" "\n") |>.getD wargs.headerText
  Lean.initSearchPath (← Lean.findSysroot)
  unsafe Lean.enableInitializersExecution
  let t0 ← IO.monoMsNow
  let imports ← configuredImports headerText (← IO.getStderr)
  let env ← importModulesCompat imports {}
  let base : BaseEnv := { name := wargs.name, headerText, imports, env }
  let elapsed := (← IO.monoMsNow) - t0
  serve base elapsed (← IO.getStdin) (← IO.getStdout)
  -- Do not wait for sleeping request deadline threads after stdin closes.
  IO.Process.exit 0
