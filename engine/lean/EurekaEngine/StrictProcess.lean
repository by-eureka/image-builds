import EurekaEngine.Check

open Lean

namespace EurekaEngine.StrictProcess

private def replyFileEnv := "EUREKA_STRICT_REPLY_FILE"

/-- Open the private result file when launched by a warm worker. A standalone
strict worker can still write its reply to stdout. -/
def openReplyStream : IO IO.FS.Stream := do
  let some name ← IO.getEnv replyFileEnv | return ← IO.getStdout
  let path := System.FilePath.mk name
  let handle ← IO.FS.Handle.mk path .write
  -- The parent already holds its read handle. On POSIX the file can be
  -- unlinked now, even if the parent is later terminated.
  unless System.Platform.isWindows do IO.FS.removeFile path
  return .ofHandle handle

/-- Validate the child's result before passing it back to the warm worker's client. -/
def decodeResult (status : UInt32) (response : String) (id : Json) (timeout : Float) : IO Json := do
  if status == 124 then
    return (deadlineError timeout).toJson
  if status != 0 then throw <| IO.userError s!"strict-import worker exited with status {status}"
  if response.isEmpty then throw <| IO.userError "strict-import worker exited without a reply"
  unless response.endsWith "\n" do throw <| IO.userError "strict-import worker exited with an incomplete reply"
  let reply ← IO.ofExcept (Json.parse response)
  unless (reply.getObjVal? "id").toOption == some id do throw <| IO.userError "invalid strict-import reply"
  IO.ofExcept do
    let result ← reply.getObjVal? "result"
    let .obj _ := result | throw "strict-import worker returned a non-object result"
    return result

/-- Run strict imports in a disposable copy of this worker. Keep the input pipe open until exit
so a child can detect the loss of its parent even when the gateway kills a timed-out worker. -/
def run (base : BaseEnv) (sysroot? : Option System.FilePath := none)
    (line : String) (id : Json) (timeout : Float) : IO Json := do
  let (reply, path) ← IO.FS.createTempFile
  try
    let env := #[("ENGINE_IMPORTS", some base.headerText), (replyFileEnv, some path.toString)]
    let env := sysroot?.elim env fun sysroot => env.push ("LEAN_SYSROOT", some sysroot.toString)
    let child ← IO.Process.spawn {
      cmd := (← IO.appPath).toString
      args := #["--strict-request", toString ((timeout * 1000).toUInt32), "--name", base.name]
      env
      stdin := .piped
      stdout := .null }
    try
      child.stdin.putStrLn line
      child.stdin.flush
    catch e =>
      if let .resourceVanished .. := e then
        -- Use the same exit and empty-reply diagnostics when a child closes its input early.
        return ← decodeResult (← child.wait) "" id timeout
      try child.kill finally discard child.wait
      throw e
    -- An external command started by Lean can outlive the strict worker.
    -- Wait for the worker itself and read its reply without waiting for pipe EOF.
    let status ← child.wait
    let response ← if status == 0 then reply.readToEnd else pure ""
    decodeResult status response id timeout
  finally
    if ← path.pathExists then IO.FS.removeFile path

/-- A strict worker belongs to its parent and has a deadline even during module initialization. -/
def readOwnedRequest (milliseconds : UInt32) : IO String := do
  let _ ← IO.asTask (prio := .dedicated) do
    IO.sleep milliseconds
    exitStrictWorker 124
  let stdin ← IO.getStdin
  let line ← stdin.getLine
  unless line.endsWith "\n" do exitStrictWorker 1
  -- The parent holds its end open for the lifetime of this request.
  let _ ← IO.asTask (prio := .dedicated) do
    discard <| stdin.read 1
    exitStrictWorker 1
  return line

end EurekaEngine.StrictProcess
