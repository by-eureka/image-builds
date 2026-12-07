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

  let incomplete := Worker.parseArgs ["--name"] parsed
  unless incomplete.name == parsed.name && incomplete.headerText == parsed.headerText do
    throw <| IO.userError "an incomplete name option changed the configured worker"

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

/-- Subprocess peer used by the supervisor unit test. Echo exactly what the parent supplied. -/
def strictPeer (argv : List String) : IO Unit := do
  let stdin ← IO.getStdin
  let request ← IO.ofExcept (Json.parse (← stdin.getLine))
  let id ← IO.ofExcept (request.getObjVal? "id")
  let args ← IO.ofExcept (request.getObjVal? "args")
  let result := Json.mkObj [("argv", toJson argv), ("header", toJson (← IO.getEnv "ENGINE_IMPORTS")), ("args", args)]
  (← IO.getStdout).putStrLn (Json.mkObj [("id", id), ("result", result)]).compress

def strictRequests (base : BaseEnv) : IO Unit := do
  let send (tool : String) (fields : List (String × Json)) (runner : Option Worker.StrictRunner := none) := do
    let args := Json.mkObj (("ignore_imports", toJson false) :: ("timeout_seconds", toJson 10.5) :: fields)
    let req := Json.mkObj [("id", toJson 17), ("tool", toJson tool), ("args", args)]
    let buffer ← IO.mkRef ({} : IO.FS.Stream.Buffer)
    Worker.handle base req.compress (.ofBuffer buffer) runner
    let some text := String.fromUTF8? (← buffer.get).data | throw <| IO.userError "invalid response"
    let row ← IO.ofExcept (Json.parse text)
    unless (row.getObjValAs? Nat "id").toOption == some 17 do throw <| IO.userError s!"lost request ID: {row}"
    IO.ofExcept (row.getObjVal? "result")

  let returned := Json.mkObj [("id", toJson 17), ("result", toJson "checked")]
  unless (← StrictProcess.decodeResult 0 returned.compress (toJson 17) 1) == toJson "checked" do
    throw <| IO.userError "valid child reply rejected"
  let timed ← StrictProcess.decodeResult 124 "" (toJson 17) 1.25
  unless (timed.getObjValAs? String "error_type").toOption == some "LeanTimeout" do
    throw <| IO.userError s!"wrong deadline verdict: {timed}"
  for (status, output) in [(1, ""), (0, "invalid"), (0, "{\"id\":8}"), (0, "{\"id\":17}")] do
    let reply ← (StrictProcess.decodeResult status output (toJson 17) 1).toBaseIO
    if reply.isOk then throw <| IO.userError s!"accepted broken child reply: {output}"
  let source := "import Init\ntheorem a : True := trivial"
  let viaProcess ← send "check" [("content", toJson source)] (some (StrictProcess.run base))
  unless (viaProcess.getObjValAs? (List String) "argv").toOption ==
      some ["--strict-request", "10500", "--name", base.name] &&
      (viaProcess.getObjValAs? String "header").toOption == some base.headerText do
    throw <| IO.userError s!"child received wrong launch settings: {viaProcess}"
  let sentArgs ← IO.ofExcept (viaProcess.getObjVal? "args")
  unless (sentArgs.getObjValAs? String "content").toOption == some source &&
      (sentArgs.getObjValAs? Bool "ignore_imports").toOption == some false do
    throw <| IO.userError s!"child received a different proof: {sentArgs}"
  let routed ← send "check" [("content", toJson source)] (some fun line id limit => do
    let request ← IO.ofExcept (Json.parse line)
    unless id == toJson 17 && limit == 10.5 && (request.getObjValAs? String "tool").toOption == some "check" do
      throw <| IO.userError "wrong isolated request"
    return toJson "isolated")
  unless routed == toJson "isolated" do throw <| IO.userError s!"wrong dispatch: {routed}"
  let failed ← send "check" [] (some fun _ _ _ => throw <| IO.userError "could not start isolated worker")
  unless (failed.getObjValAs? String "internal_error").toOption == some "could not start isolated worker" do
    throw <| IO.userError s!"lost startup diagnostic: {failed}"
  let checked ← send "check" [("content", toJson source)]
  let verified ← send "verify_proof" [("content", toJson source), ("formal_statement", toJson source)]
  for row in [checked, verified] do
    unless (row.getObjValAs? Bool "okay").toOption == some true do throw <| IO.userError s!"strict verdict: {row}"
  let invalid ← send "check" [("content", toJson source), ("verbosity", Json.str "high")]
  unless (invalid.getObjVal? "user_error").isOk do throw <| IO.userError s!"bad options accepted: {invalid}"
  for (tool, fields) in [
      ("check", []), ("check", [("content", toJson 7)]), ("verify_proof", [("content", toJson source)]),
      ("merge", []), ("merge", [("documents", toJson ["a", "b"]), ("reparse", toJson "no")])] do
    let result ← send tool fields
    unless (result.getObjVal? "user_error").isOk do throw <| IO.userError s!"invalid input accepted: {result}"
  let noReparse ← send "merge" [("documents", toJson #[source, source]), ("reparse", toJson false)]
  unless (noReparse.getObjValAs? String "content").isOk do throw <| IO.userError s!"merge without reparse: {noReparse}"
  let empty ← send "merge" [("documents", toJson (#[] : Array String))]
  unless (empty.getObjVal? "user_error").isOk do throw <| IO.userError s!"empty merge accepted: {empty}"
  for text in [source, "theorem a : True := trivial"] do
    let merged ← send "merge" [("documents", toJson #[text])]
    let messages ← IO.ofExcept (merged.getObjValAs? Msgs "lean_messages")
    unless messages.errors.isEmpty do throw <| IO.userError s!"bad merge header: {repr messages}"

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
  -- A disconnect also has to propagate when replying to a parse error or a completed child.
  let closed := { writer with flush := throw broken }
  expectClosed (Worker.handle base "{" closed)
  let strict := Json.mkObj [("id", toJson 31), ("tool", toJson "check"),
    ("args", Json.mkObj [("ignore_imports", toJson false), ("content", toJson "example := 1")])]
  expectClosed (Worker.handle base strict.compress closed)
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
