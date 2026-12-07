import EurekaEngine.Check

open Lean

namespace EurekaEngine.StrictProcess

/-- Validate the child's result before passing it back to the warm worker's client. -/
def decodeResult (status : UInt32) (response : String) (id : Json) (timeout : Float) : IO Json := do
  if status == 124 then
    return Fatal.toJson (.runtime s!"lean worker timeout after {formatSeconds timeout}s" (some "LeanTimeout"))
  if status != 0 then throw <| IO.userError s!"strict-import worker exited with status {status}"
  let reply ← IO.ofExcept (Json.parse response)
  unless (reply.getObjVal? "id").toOption == some id do throw <| IO.userError "invalid strict-import reply"
  IO.ofExcept (reply.getObjVal? "result")

/-- Run strict imports in a disposable copy of this worker. Keep the input pipe open until exit
so a child can detect the loss of its parent even when the gateway kills a timed-out worker. -/
def run (base : BaseEnv) (line : String) (id : Json) (timeout : Float) : IO Json := do
  let child ← IO.Process.spawn {
    cmd := (← IO.appPath).toString
    args := #["--strict-request", toString ((timeout * 1000).toUInt32), "--name", base.name]
    env := #[("ENGINE_IMPORTS", some base.headerText)]
    stdin := .piped
    stdout := .piped }
  let response ← try
    child.stdin.putStrLn line
    child.stdin.flush
    child.stdout.readToEnd
  catch e =>
    try child.kill finally discard child.wait
    throw e
  let status ← child.wait
  decodeResult status response id timeout

/-- A strict worker belongs to its parent and has a deadline even during module initialization. -/
def readOwnedRequest (milliseconds : UInt32) : IO String := do
  let _ ← IO.asTask (prio := .dedicated) do
    IO.sleep milliseconds
    exitStrictWorker 124
  let stdin ← IO.getStdin
  let line ← stdin.getLine
  -- The parent holds its end open for the lifetime of this request.
  let _ ← IO.asTask (prio := .dedicated) do
    discard <| stdin.read 1
    exitStrictWorker 1
  return line

end EurekaEngine.StrictProcess
