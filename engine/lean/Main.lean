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

def main (argv : List String) : IO Unit := do
  let deadline ← IO.ofExcept (strictDeadline? argv)
  let wargs := configuredArgs argv (← IO.getEnv "ENGINE_IMPORTS")
  match deadline with
  | some 0 => exitStrictWorker 124
  | some milliseconds =>
    let out ← StrictProcess.openReplyStream
    let line ← StrictProcess.readOwnedRequest milliseconds
    Lean.initSearchPath (← Lean.findSysroot)
    let base : BaseEnv := { name := wargs.name, headerText := wargs.headerText, imports := #[], env := ← Lean.mkEmptyEnvironment }
    handle base line out none
    exitStrictWorker 0
  | none =>
    let sysroot ← Lean.findSysroot
    Lean.initSearchPath sysroot
    serveWarm wargs (← IO.getStdin) (← IO.getStdout) (← IO.getStderr) (some sysroot)
    -- Do not wait for tasks started during elaboration after stdin closes.
    IO.Process.exit 0
