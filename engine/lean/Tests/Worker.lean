import EurekaEngine.Worker

open Lean EurekaEngine

namespace Tests

def workerRequests (base : BaseEnv) : IO Unit := do
  let defaults := Worker.parseArgs [] {}
  unless defaults.name == "lean" && defaults.headerText == "import Mathlib" do
    throw <| IO.userError "worker CLI defaults changed"
  let flags := ["--name", "old", "--imports", "import Init\\nimport Lean", "--unknown", "--name", "core", "--imports"]
  let parsed := Worker.parseArgs flags {}
  unless parsed.name == "core" && parsed.headerText == "import Init\nimport Lean" do
    throw <| IO.userError "worker CLI lost the last complete flag or escaped newline"

  let buffer ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let out := IO.FS.Stream.ofBuffer buffer
  let request (id : Json) (tool : Json) (options : List (String × Json)) :=
    (Json.mkObj [("id", id), ("tool", tool), ("args", Json.mkObj (("timeout_seconds", toJson 2) :: options))]).compress
  let src := "import Init\ntheorem proof : True := trivial\n"
  for line in ["{", request (toJson 0) Json.null [], request (toJson "bad") "check" [("content", toJson 7)],
               request (toJson "next") "check" [("content", src)]] do
    Worker.handle base line out
  let some text := String.fromUTF8? (← buffer.get).data | throw <| IO.userError "non-UTF-8 worker output"
  let [broken, unknown, invalid, checked, ""] := text.splitOn "\n" | throw <| IO.userError text
  let broken ← IO.ofExcept (Json.parse broken)
  let brokenId ← IO.ofExcept (broken.getObjVal? "id")
  let result ← IO.ofExcept (broken.getObjVal? "result")
  unless brokenId == .null && (← IO.ofExcept (result.getObjValAs? String "user_error")).startsWith "invalid request JSON" do
    throw <| IO.userError s!"wrong error for malformed JSON: {broken}"
  for (line, id, msg) in [(unknown, toJson 0, "Unknown tool: "), (invalid, toJson "bad", "invalid args: content: String expected")] do
    let row ← IO.ofExcept (Json.parse line)
    unless row == Json.mkObj [("id", id), ("result", Json.mkObj [("user_error", msg)])] do
      throw <| IO.userError line
  let row ← IO.ofExcept (Json.parse checked)
  let result ← IO.ofExcept (row.getObjVal? "result")
  unless (← IO.ofExcept (row.getObjValAs? String "id")) == "next" &&
      (← IO.ofExcept (result.getObjValAs? Bool "okay")) && (← IO.ofExcept (result.getObjValAs? String "content")) == src &&
      (← IO.ofExcept (result.getObjValAs? (Array String) "failed_declarations")).isEmpty do
    throw <| IO.userError checked

def workerStartup (base : BaseEnv) : IO Unit := do
  let request := "{\"id\":12,\"tool\":\"check\",\"args\":{\"content\":\"example : True := trivial\",\"timeout_seconds\":2}}"
  let input ← IO.mkRef ({ data := ("\n  \n" ++ request).toUTF8 } : IO.FS.Stream.Buffer)
  let output ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let err ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  for (header, expected) in [("import", "invalid worker import header"),
      ("-- Ω\nimport Init\r\n  #check Nat", "<header>:3:2")] do
    let result ← (Worker.configuredImports header (.ofBuffer err)).toBaseIO
    let .error failure := result | throw <| IO.userError s!"accepted incomplete deployment header: {header}"
    unless ((toString failure).splitOn expected).length > 1 do
      throw <| IO.userError s!"wrong startup diagnostic: {failure}"
  let diagnostics := String.fromUTF8? (← err.get).data
  unless diagnostics.any (fun s => (s.splitOn "expected identifier").length > 1) do
    throw <| IO.userError s!"missing Lean header diagnostic: {diagnostics}"
  err.set {}
  let headerText := "-- Ω\nimport Init -- core\n/- trailing comment -/\n"
  let imports ← Worker.configuredImports headerText (.ofBuffer err)
  unless base.matches imports do throw <| IO.userError "unexpected module in the deployment header"
  Worker.serve { base with name := "reader", imports, headerText } 17 (.ofBuffer input) (.ofBuffer output)
  let some text := String.fromUTF8? (← output.get).data | throw <| IO.userError "non-UTF-8 worker output"
  let [first, second, ""] := text.splitOn "\n" | throw <| IO.userError s!"expected one ready event and one proof: {text}"
  let ready ← IO.ofExcept (Json.parse first)
  let reply ← IO.ofExcept (Json.parse second)
  let imports ← IO.ofExcept (ready.getObjValAs? (Array String) "imports")
  let result ← IO.ofExcept (reply.getObjVal? "result")
  unless (← IO.ofExcept (ready.getObjValAs? String "event")) == "ready" &&
      (← IO.ofExcept (ready.getObjValAs? String "environment")) == "reader" &&
      (← IO.ofExcept (ready.getObjValAs? Nat "import_ms")) == 17 && imports.contains "Init" && (← err.get).data.isEmpty &&
      (← IO.ofExcept (reply.getObjValAs? Nat "id")) == 12 &&
      (← IO.ofExcept (result.getObjValAs? Bool "okay")) do
    throw <| IO.userError s!"unexpected successful startup: {text}"

def workerPipeFailures (base : BaseEnv) : IO Unit := do
  let request := "{\"id\":\"first\",\"tool\":\"bad\",\"args\":{\"timeout_seconds\":0.1}}\n"
  let nextRequest := request.replace "first" "second"
  let input := fun (text : String) => do
    let buffer ← IO.mkRef ({ data := text.toUTF8 } : IO.FS.Stream.Buffer)
    return IO.FS.Stream.ofBuffer buffer
  let response ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let writer := IO.FS.Stream.ofBuffer response
  let broken := IO.userError "worker pipe closed"
  let expectClosed (action : IO Unit) := do
    let .error e ← action.toBaseIO | throw <| IO.userError "the worker accepted a broken pipe"
    unless toString e == toString broken do throw <| IO.userError s!"wrong pipe failure: {e}"
  -- A failed ready write or flush must stop before the first request is consumed.
  for stream in [{ writer with putStr := fun _ => throw broken }, { writer with flush := throw broken }] do
    let reader ← input request
    expectClosed (Worker.serve base 0 reader stream)
    unless (← reader.getLine) == request do throw <| IO.userError "a request was consumed before readiness"
  let reader ← input ""
  expectClosed (Worker.serve base 0 { reader with getLine := throw broken } writer)
  expectClosed (discard <| Worker.configuredImports "import" { writer with putStr := fun _ => throw broken })

  -- A transient write failure is reported on the same stream. A permanently
  -- closed response pipe must also stop the loop if it cannot send that error.
  for recovers in [true, false] do
    response.set {}
    let failNext ← IO.mkRef true
    let stream := { writer with putStr := fun s => do
      if (Json.parse s).toOption.any (fun j => (j.getObjVal? "id").isOk) && (← failNext.get) then
        failNext.set (!recovers)
        throw broken
      writer.putStr s }
    let reader ← input (request ++ nextRequest)
    if recovers then
      Worker.serve base 3 reader stream
      let some data := String.fromUTF8? (← response.get).data | throw <| IO.userError "unreadable worker reply"
      let [_ready, failure, next, ""] := data.splitOn "\n" | throw <| IO.userError data
      let errorRow ← IO.ofExcept (Json.parse failure)
      let result ← IO.ofExcept (errorRow.getObjVal? "result")
      let reason ← IO.ofExcept (result.getObjValAs? String "internal_error")
      let nextRow ← IO.ofExcept (Json.parse next)
      unless (← IO.ofExcept (errorRow.getObjVal? "id")) == .null &&
          reason == "worker failure: worker pipe closed" &&
          (← IO.ofExcept (nextRow.getObjValAs? String "id")) == "second" do
        throw <| IO.userError s!"a transient output failure lost the next reply: {data}"
    else
      expectClosed (Worker.serve base 3 reader stream)
      unless (← reader.getLine) == nextRequest do throw <| IO.userError "read past a broken response pipe"

end Tests
