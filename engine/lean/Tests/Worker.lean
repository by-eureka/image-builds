import EurekaEngine.Worker

open Lean EurekaEngine

namespace Tests

def warmDeadlines : IO Unit := Deadline.withWatchdog fun watchdog => do
  let completed ← watchdog.withTimeout 200 pure
  let interrupted ← IO.mkRef (none : Option IO.CancelToken)
  let result : Except IO.Error Unit ← (watchdog.withTimeout 200 fun token => do
    interrupted.set (some token)
    throw (IO.userError "request interrupted")).toBaseIO
  let .error error := result | throw <| IO.userError "deadline watcher swallowed a request failure"
  unless toString error == "request interrupted" do throw error
  let some failed ← interrupted.get | throw <| IO.userError "the failed request did not run"

  let current ← watchdog.withTimeout 5000 fun token => do
    IO.sleep 300
    if ← token.isSet then throw <| IO.userError "an earlier deadline cancelled the next request"
    return token
  if (← completed.isSet) || (← failed.isSet) || (← current.isSet) then
    throw <| IO.userError "a completed or failed request kept an armed deadline"

  let expired ← watchdog.withTimeout 25 fun token => do
    let limit := (← IO.monoMsNow) + 2000
    while !(← token.isSet) && (← IO.monoMsNow) < limit do
      IO.sleep 5
    return ← token.isSet
  let late ← watchdog.withTimeout 1 fun token => do
    IO.sleep 20
    return token
  let immediate ← watchdog.withTimeout 0 fun token => do return ← token.isSet
  let recovered ← watchdog.withTimeout 5000 fun token => do return ← token.isSet
  unless expired && (← late.isSet) && immediate && !recovered do
    throw <| IO.userError "the deadline watcher did not cancel and recover across requests"

def workerRequests (base : BaseEnv) : IO Unit := do
  let defaults := Worker.configuredArgs [] none
  unless defaults.name == "lean" && defaults.headerText == "import Mathlib" do
    throw <| IO.userError "worker CLI defaults changed"
  let flags := ["--name", "old", "--imports", "import Init\\nimport Lean", "--unknown", "--name", "core", "--imports"]
  let parsed := Worker.parseArgs flags {}
  unless parsed.name == "core" && parsed.headerText == "import Init\nimport Lean" do
    throw <| IO.userError "worker CLI lost the last complete flag or escaped newline"

  let incomplete := Worker.parseArgs ["--name"] parsed
  unless incomplete.name == parsed.name && incomplete.headerText == parsed.headerText do
    throw <| IO.userError "an incomplete name option changed the configured worker"
  let overridden := Worker.configuredArgs flags (some "module\\nimport Init")
  unless overridden.name == "core" && overridden.headerText == "module\nimport Init" &&
      (Worker.configuredArgs flags (some "")).headerText.isEmpty do
    throw <| IO.userError "the environment header did not override the CLI imports"

  let buffer ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let out := IO.FS.Stream.ofBuffer buffer
  let request (id : Json) (tool : Json) (options : List (String × Json)) :=
    (Json.mkObj [("id", id), ("tool", tool), ("args", Json.mkObj (("timeout_seconds", toJson 2) :: options))]).compress
  let src := "import Init\ntheorem proof : True := trivial\n"
  let incomplete := (Json.mkObj [("args", Json.mkObj [("timeout_seconds", toJson 2)])]).compress
  let noArgs := (Json.mkObj [("id", "no-args"), ("tool", "check")]).compress
  for line in ["{", request (toJson 0) Json.null [], incomplete, noArgs, request (toJson "bad") "check" [("content", toJson 7)],
               request (toJson "next") "check" [("content", src)]] do
    Worker.handle base line out
  let some text := String.fromUTF8? (← buffer.get).data | throw <| IO.userError "non-UTF-8 worker output"
  let [broken, unknown, missing, missingArgs, invalid, checked, ""] := text.splitOn "\n" | throw <| IO.userError text
  let broken ← IO.ofExcept (Json.parse broken)
  let brokenId ← IO.ofExcept (broken.getObjVal? "id")
  let result ← IO.ofExcept (broken.getObjVal? "result")
  unless brokenId == .null && (← IO.ofExcept (result.getObjValAs? String "user_error")).startsWith "invalid request JSON" do
    throw <| IO.userError s!"wrong error for malformed JSON: {broken}"
  for (line, id, msg) in [(unknown, toJson 0, "Unknown tool: "), (missing, .null, "Unknown tool: "),
      (missingArgs, toJson "no-args", "invalid args: content: String expected"),
      (invalid, toJson "bad", "invalid args: content: String expected")] do
    let row ← IO.ofExcept (Json.parse line)
    unless row == Json.mkObj [("id", id), ("result", Json.mkObj [("user_error", msg)])] do
      throw <| IO.userError line
  let row ← IO.ofExcept (Json.parse checked)
  let result ← IO.ofExcept (row.getObjVal? "result")
  unless (← IO.ofExcept (row.getObjValAs? String "id")) == "next" &&
      (← IO.ofExcept (result.getObjValAs? Bool "okay")) && (← IO.ofExcept (result.getObjValAs? String "content")) == src &&
      (← IO.ofExcept (result.getObjValAs? (Array String) "failed_declarations")).isEmpty do
    throw <| IO.userError checked

  for (id, timeout) in [("submillisecond", toJson (0.0001 : Float)), ("invalid-timeout", Json.str "fast")] do
    buffer.set {}
    let args := Json.mkObj [("content", toJson src), ("ignore_imports", toJson true), ("timeout_seconds", timeout)]
    let line := (Json.mkObj [("id", toJson id), ("tool", "check"), ("args", args)]).compress
    Worker.handle base line out
    let some response := String.fromUTF8? (← buffer.get).data | throw <| IO.userError "non-UTF-8 worker output"
    let row ← IO.ofExcept (Json.parse response)
    let result ← IO.ofExcept (row.getObjVal? "result")
    unless (row.getObjValAs? String "id").toOption == some id do
      throw <| IO.userError s!"a deadline error lost the request ID: {row}"
    if id == "submillisecond" then
      unless (result.getObjValAs? String "error_type").toOption == some "LeanTimeout" do
        throw <| IO.userError s!"a submillisecond request budget was accepted: {result}"
    else
      unless (result.getObjValAs? String "user_error").toOption ==
          some "invalid args: timeout_seconds: Float expected" do
        throw <| IO.userError s!"an invalid timeout was accepted: {result}"

  let rangeError := "invalid args: timeout_seconds: must be positive and fit in an unsigned 32-bit millisecond deadline"
  for (timeout, expected) in [(toJson 0, rangeError), (toJson (-1 : Int), rangeError),
      (toJson (4294967.296 : Float), rangeError), (Json.str "fast", "invalid args: timeout_seconds: Float expected")] do
    let args := Json.mkObj [("content", toJson src), ("ignore_imports", toJson false), ("timeout_seconds", timeout)]
    let id := toJson "bad-strict-deadline"
    let line := (Json.mkObj [("id", id), ("tool", "check"), ("args", args)]).compress
    buffer.set {}
    Worker.handle base line out (some fun _ _ _ => throw <| IO.userError "invalid deadline started a worker")
    let some response := String.fromUTF8? (← buffer.get).data | throw <| IO.userError "non-UTF-8 worker output"
    let actual ← IO.ofExcept (Json.parse response)
    let verdict := Json.mkObj [("id", id), ("result", Json.mkObj [("user_error", toJson expected)])]
    unless actual == verdict do throw <| IO.userError s!"wrong error for an invalid strict deadline: {actual}"

def expiredRequestDispatch (base : BaseEnv) : IO Unit := do
  let request (id : Nat) (ignoreImports : Bool) (timeout : Float) : String :=
    let args := Json.mkObj [("content", toJson "example : True := trivial"),
      ("ignore_imports", toJson ignoreImports), ("timeout_seconds", toJson timeout)]
    (Json.mkObj [("id", toJson id), ("tool", "check"), ("args", args)]).compress
  let requests := request 12 true 0.0001 ++ "\n" ++ request 13 false 0.0001 ++ "\n" ++
    request 14 false 0.001 ++ "\n"
  let input ← IO.mkRef ({ data := requests.toUTF8 } : IO.FS.Stream.Buffer)
  let output ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let dispatched ← IO.mkRef (#[] : Array Json)
  let accepted := Json.mkObj [("dispatched", toJson true)]
  Worker.serve base 0 (.ofBuffer input) (.ofBuffer output) fun _ id timeout => do
    dispatched.modify (·.push id)
    unless (timeout * 1000).toUInt32 == 1 do
      throw <| IO.userError s!"unexpected budget at strict dispatch: {timeout}"
    return accepted
  unless (← dispatched.get) == #[toJson 14] do
    throw <| IO.userError "an expired request reached strict dispatch or prevented the next dispatch"
  let some text := String.fromUTF8? (← output.get).data | throw <| IO.userError "invalid worker reply"
  let [_, cached, strict, boundary, ""] := text.splitOn "\n" | throw <| IO.userError text
  let timedOut := (deadlineError 0.0001).toJson
  for (line, id, result) in [(cached, 12, timedOut), (strict, 13, timedOut), (boundary, 14, accepted)] do
    let actual ← IO.ofExcept (Json.parse line)
    unless actual == Json.mkObj [("id", toJson (id : Nat)), ("result", result)] do
      throw <| IO.userError s!"unexpected worker response: {actual}"

/-- Echo the supervisor's request through the production strict reader and exit path. -/
def strictPeer (argv : List String) : IO Unit := do
  match argv with
  | ["--strict-request", _, "--name", "deadline-before-read"] => return ← exitStrictWorker 124
  | ["--strict-request", _, "--name", "failed-before-read"] => return ← exitStrictWorker 17
  | ["--strict-request", _, "--name", "missing-reply"] => return ()
  | _ => pure ()
  let some deadline ← IO.ofExcept (Worker.strictDeadline? argv)
    | throw <| IO.userError "strict peer started without a deadline"
  let line ← StrictProcess.readOwnedRequest deadline
  if argv[3]? == some "exit-after-read" then return ← exitStrictWorker 17
  if argv[3]? == some "await-owner" then
    IO.sleep 30000
    throw <| IO.userError "the strict peer outlived its request"
  let request ← IO.ofExcept (Json.parse line)
  let id ← IO.ofExcept (request.getObjVal? "id")
  let args ← IO.ofExcept (request.getObjVal? "args")
  let result ← if argv[3]? == some "nonobject-reply" then pure Json.null
    else pure <| Json.mkObj [("argv", toJson argv), ("header", toJson (← IO.getEnv "ENGINE_IMPORTS")),
      ("sysroot", toJson (← IO.getEnv "LEAN_SYSROOT")), ("args", args)]
  let out ← StrictProcess.openReplyStream
  if argv[3]? == some "unterminated-reply" then
    out.putStr (Json.mkObj [("id", id), ("result", result)]).compress
    out.flush
  else
    Worker.respond out id result
  exitStrictWorker 0

def strictReaderLifetimes : IO Unit := do
  let executable ← IO.appPath
  let start (deadline : String) (name := "await-owner") := IO.Process.spawn {
    cmd := executable.toString
    args := #["--strict-request", deadline, "--name", name]
    stdin := .piped, stdout := .null }
  let finish {cfg : IO.Process.StdioConfig} (peer : IO.Process.Child cfg) : IO UInt32 := do
    let limit := (← IO.monoMsNow) + 5000
    while (← IO.monoMsNow) < limit do
      if let some status ← peer.tryWait then return status
      IO.sleep 5
    try peer.kill finally discard peer.wait
    throw <| IO.userError "the strict peer did not stop"
  let waitingForInput ← start "100"
  unless (← finish waitingForInput) == 124 do
    throw <| IO.userError "the strict reader did not report a deadline while waiting for input"
  let disconnected ← do
    let (stdin, child) ← (← start "30000").takeStdin
    stdin.putStrLn "{}"
    stdin.flush
    pure child
  unless (← finish disconnected) == 1 do
    throw <| IO.userError "the strict reader did not exit when the parent closed its pipe"
  for incomplete in ["", "{}"] do
    let disconnected ← do
      let (stdin, child) ← (← start "30000" "exit-after-read").takeStdin
      stdin.putStr incomplete
      stdin.flush
      pure child
    unless (← finish disconnected) == 1 do
      throw <| IO.userError "the strict reader returned before receiving a complete line"
  let complete ← start "30000" "exit-after-read"
  complete.stdin.putStrLn "{}"
  complete.stdin.flush
  unless (← finish complete) == 17 do
    throw <| IO.userError "the strict reader did not return the complete line"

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

  let checked := Json.mkObj [("okay", toJson true)]
  let returned := Json.mkObj [("id", toJson 17), ("result", checked)]
  unless (← StrictProcess.decodeResult 0 (returned.compress ++ "\n") (toJson 17) 1) == checked do
    throw <| IO.userError "valid child reply rejected"
  let timed ← StrictProcess.decodeResult 124 "" (toJson 17) 1.25
  unless (timed.getObjValAs? String "error_type").toOption == some "LeanTimeout" do
    throw <| IO.userError s!"wrong deadline verdict: {timed}"
  for (status, output) in [(1, ""), (0, "invalid\n"), (0, "{\"id\":8,\"result\":{}}\n"),
      (0, "{\"id\":17}\n"), (0, "{\"id\":\"17\",\"result\":{}}\n"), (0, returned.compress)] do
    let reply ← (StrictProcess.decodeResult status output (toJson 17) 1).toBaseIO
    if reply.isOk then throw <| IO.userError s!"accepted broken child reply: {output}"
  for result in [Json.null, Json.arr #[], Json.str "checked", Json.bool true, toJson 1] do
    let line := (Json.mkObj [("id", toJson 17), ("result", result)]).compress
    let reply ← (StrictProcess.decodeResult 0 (line ++ "\n") (toJson 17) 1).toBaseIO
    if reply.isOk then throw <| IO.userError s!"accepted a non-object child reply: {line}"
  let source := "import Init\ntheorem a : True := trivial"
  let sysroot := System.FilePath.mk "/test Lean runtime"
  let viaProcess ← send "check" [("content", toJson source)] (some (StrictProcess.run base (some sysroot)))
  unless (viaProcess.getObjValAs? (List String) "argv").toOption ==
      some ["--strict-request", "10500", "--name", base.name] &&
      (viaProcess.getObjValAs? String "header").toOption == some base.headerText &&
      (viaProcess.getObjValAs? String "sysroot").toOption == some sysroot.toString do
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
  -- Exceed the pipe buffer so a peer that never reads must interrupt the write.
  let large := source ++ "\n/- " ++ String.join (List.replicate 131072 "proof comment. ") ++ "-/"
  let largeReply ← send "check" [("content", toJson large)] (some (StrictProcess.run base))
  let echoedArgs ← IO.ofExcept (largeReply.getObjVal? "args")
  unless (echoedArgs.getObjValAs? String "content").toOption == some large do
    throw <| IO.userError "the strict worker lost part of a large response"
  let checkLarge (name : String) :=
    send "check" [("content", toJson large)] (some (StrictProcess.run { base with name }))
  let deadline ← checkLarge "deadline-before-read"
  unless (deadline.getObjValAs? String "error_type").toOption == some "LeanTimeout" &&
      (deadline.getObjValAs? String "error").toOption ==
        some "lean worker timeout after 10.5s" do
    throw <| IO.userError s!"lost the deadline during request transfer: {deadline}"
  let failed ← checkLarge "failed-before-read"
  unless (failed.getObjValAs? String "internal_error").toOption ==
      some "strict-import worker exited with status 17" do
    throw <| IO.userError s!"an unexpected child exit was misreported: {failed}"
  for (label, content) in [("short", source), ("larger than the pipe", large)] do
    let absent ← send "check" [("content", toJson content)]
      (some (StrictProcess.run { base with name := "missing-reply" }))
    unless (absent.getObjValAs? String "internal_error").toOption ==
        some "strict-import worker exited without a reply" do
      throw <| IO.userError s!"an empty reply for the {label} request was misreported: {absent}"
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
  let incompatible := #["import Init\nimport Lean", "import Lean\nimport Init"]
  let rejected ← send "merge" [("documents", toJson incompatible)]
  unless (rejected.getObjValAs? String "user_error").toOption ==
      some "cannot merge documents with conflicting import order" do
    throw <| IO.userError s!"conflicting imports reached elaboration: {rejected}"
  let other := "import Lean.Environment\ndef mergedEnvironment := Lean.Environment"
  let combined ← send "merge" [("documents", toJson #[source, other]), ("reparse", toJson true)]
  let messages ← IO.ofExcept (combined.getObjValAs? Msgs "lean_messages")
  let tool ← IO.ofExcept (combined.getObjValAs? Msgs "tool_messages")
  let content ← IO.ofExcept (combined.getObjValAs? String "content")
  unless messages.errors.isEmpty && tool.errors.isEmpty &&
      content.startsWith "import Init\nimport Lean.Environment\n" do
    throw <| IO.userError s!"strict worker did not use both headers: {combined}"

def strictReplyIsolation (base : BaseEnv) : IO Unit := do
  let request (id : Nat) (ignoreImports : Bool) := (Json.mkObj [("id", toJson id), ("tool", "check"),
    ("args", Json.mkObj [("ignore_imports", toJson ignoreImports),
      ("content", "import Init\ntheorem nextProof : True := trivial")])]).compress
  let lines := request 17 false ++ "\n" ++ request 18 true ++ "\n"
  for (name, reason) in [("nonobject-reply", "strict-import worker returned a non-object result"),
      ("unterminated-reply", "strict-import worker exited with an incomplete reply")] do
    let input ← IO.mkRef ({ data := lines.toUTF8 } : IO.FS.Stream.Buffer)
    let output ← IO.mkRef ({} : IO.FS.Stream.Buffer)
    Worker.serve { base with name } 0 (.ofBuffer input) (.ofBuffer output)
    let some text := String.fromUTF8? (← output.get).data | throw <| IO.userError "invalid worker output"
    let [_, invalid, subsequent, ""] := text.splitOn "\n" | throw <| IO.userError text
    let broken ← IO.ofExcept (Json.parse invalid)
    let expected := Json.mkObj [("id", toJson 17), ("result", Json.mkObj [
      ("internal_error", toJson reason)])]
    unless broken == expected do throw <| IO.userError s!"malformed strict reply reached the client: {broken}"
    let resumed ← IO.ofExcept (Json.parse subsequent)
    let result ← IO.ofExcept (resumed.getObjVal? "result")
    unless (resumed.getObjValAs? Nat "id").toOption == some 18 &&
        (result.getObjValAs? Bool "okay").toOption == some true do
      throw <| IO.userError s!"worker did not recover after the malformed reply: {resumed}"

def workerStartup : IO Unit := do
  for (args, expected) in [([], none), (["--name", "--strict-request"], none),
      (["--strict-request", "0"], some 0), (["--strict-request", "4294967295"], some 4294967295)] do
    let actual ← IO.ofExcept (Worker.strictDeadline? args)
    unless actual == expected do throw <| IO.userError s!"wrong startup deadline: {args}"
  for (args, expected) in [
      (["--strict-request"], "missing strict-import deadline"),
      (["--strict-request", "text"], "missing strict-import deadline"),
      (["--strict-request", "-1"], "missing strict-import deadline"),
      (["--strict-request", "4294967296"], "strict-import deadline exceeds 4294967295 milliseconds")] do
    let .error error := Worker.strictDeadline? args | throw <| IO.userError s!"accepted deadline: {args}"
    unless error == expected do throw <| IO.userError error

  let request := "{\"id\":12,\"tool\":\"check\",\"args\":{\"content\":\"example : True := trivial\",\"timeout_seconds\":2}}"
  let input ← IO.mkRef ({ data := ("\n  \n" ++ request).toUTF8 } : IO.FS.Stream.Buffer)
  let output ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let err ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let unreadable := { IO.FS.Stream.ofBuffer input with getLine := throw (IO.userError "read before readiness") }
  for (header, expected, diagnostic) in [("import", "invalid worker import header", "expected identifier"),
      ("-- Ω\nimport Init\r\n  #check Nat", "<header>:3:2", ""),
      ("import EurekaMissingStartupModule", "could not load worker import header", "EurekaMissingStartupModule")] do
    err.set {}
    let result ← (Worker.serveWarm { headerText := header } unreadable (.ofBuffer output) (.ofBuffer err)).toBaseIO
    let .error failure := result | throw <| IO.userError s!"accepted incomplete deployment header: {header}"
    unless ((toString failure).splitOn expected).length > 1 do
      throw <| IO.userError s!"wrong startup diagnostic: {failure}"
    let diagnostics := String.fromUTF8? (← err.get).data
    unless (← output.get).data.isEmpty &&
        (diagnostic.isEmpty || diagnostics.any (fun s => (s.splitOn diagnostic).length > 1)) do
      throw <| IO.userError s!"unexpected output from failed startup: {diagnostics}"
  for headerText in ["-- Ω\nimport Init -- core\n/- trailing comment -/\n", "module"] do
    let incomplete := request.replace "\"id\":12" "\"id\":13"
    input.set { data := ("\n  \n" ++ request ++ "\r\n" ++ incomplete).toUTF8 }
    output.set {}
    err.set {}
    Worker.serveWarm { name := "reader", headerText } (.ofBuffer input) (.ofBuffer output) (.ofBuffer err)
    let some text := String.fromUTF8? (← output.get).data | throw <| IO.userError "non-UTF-8 worker output"
    let [first, second, ""] := text.splitOn "\n" | throw <| IO.userError s!"expected one ready event and one proof: {text}"
    let ready ← IO.ofExcept (Json.parse first)
    let reply ← IO.ofExcept (Json.parse second)
    let imports ← IO.ofExcept (ready.getObjValAs? (Array String) "imports")
    let result ← IO.ofExcept (reply.getObjVal? "result")
    let content ← IO.ofExcept (result.getObjValAs? String "content")
    discard <| IO.ofExcept (ready.getObjValAs? Nat "import_ms")
    unless (← IO.ofExcept (ready.getObjValAs? String "event")) == "ready" &&
        (← IO.ofExcept (ready.getObjValAs? String "environment")) == "reader" &&
        imports.contains "Init" && (← err.get).data.isEmpty && content.startsWith headerText &&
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
  let invalidDeadline := Json.mkObj [("id", toJson 32), ("tool", "check"),
    ("args", Json.mkObj [("timeout_seconds", toJson 0)])]
  expectClosed (Worker.handle base invalidDeadline.compress closed)
  -- A failed ready write or flush must stop before the first request is consumed.
  for stream in [{ writer with putStr := fun _ => throw broken }, { writer with flush := throw broken }] do
    let reader ← input request
    expectClosed (Worker.serve base 0 reader stream)
    unless (← reader.getLine) == request do throw <| IO.userError "a request was consumed before readiness"
  let reader ← input ""
  expectClosed (Worker.serve base 0 { reader with getLine := throw broken } writer)
  expectClosed (Worker.serveWarm { headerText := "import" } reader writer
    { writer with putStr := fun _ => throw broken })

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
