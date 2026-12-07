import EurekaEngine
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

def respond (out : IO.FS.Stream) (id : Json) (result : Json) : IO Unit := do
  out.putStrLn (Json.mkObj [("id", id), ("result", result)]).compress
  out.flush

/-- A line submitted to an isolated frontend returns one tool result. -/
abbrev StrictRunner := String → Json → Float → IO Json

private def loadRequestHeaders (base : BaseEnv) (opts : Options) (tool : String) (args : Json) : IO BaseEnv := do
  if tool == "merge" then
    let docs := (args.getObjValAs? (Array String) "documents").toOption.getD #[]
    let reparse := (args.getObjValAs? Bool "reparse").toOption.getD true
    return ← loadStrictHeaders base opts docs reparse
  let content := (args.getObjValAs? String "content").toOption.toList
  let formal := if tool == "verify_proof" then (args.getObjValAs? String "formal_statement").toOption.toList else []
  loadStrictHeaders base opts (formal ++ content).toArray

/-- Handle one request line. Only a disposable worker passes `none` to load strict imports here. -/
def handle (base : BaseEnv) (line : String) (out : IO.FS.Stream) (runStrict? : Option StrictRunner := some (StrictProcess.run base)) : IO Unit := do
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
  let strict := (args.getObjValAs? Bool "ignore_imports").toOption == some false
  if strict then
    if let some run := runStrict? then
      let result ← try run line id timeout
                   catch e => pure (Fatal.toJson (.internal (toString e)))
      respond out id result
      return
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
      let base ← if strict then do
        match ← (CommonArgs.parse args).run with
        | .ok common => loadRequestHeaders base (buildOptions (common.toConfig (some tk))) tool args
        | .error _ => pure base
      else pure base
      match ← (run base args (some tk)).run.toBaseIO with
      | .ok (.ok j) => pure j
      | .ok (.error f) => pure (Fatal.toJson f)
      | .error e => pure (Fatal.toJson (.internal (toString e)))
  respond out id result

/-- Accept only a complete Lean module header before importing the environment. -/
def configuredImports (text : String) (err : IO.FS.Stream) : IO (Array Import) := do
  let ictx := Parser.mkInputContext (text ++ "\n") "<header>"
  let (header, ps, msgs) ← Parser.parseHeader ictx
  for m in allMessages msgs do
    err.putStrLn (← m.toString)
  if msgs.hasErrors then
    throw <| IO.userError "invalid worker import header"
  unless ps.pos.idx == ictx.fileMap.source.utf8ByteSize do
    let pos := ictx.fileMap.toPosition ps.pos
    throw <| IO.userError s!"<header>:{pos.line}:{pos.column}: expected only import declarations in the worker header"
  return Elab.headerToImports header

/-- Announce the loaded environment, then handle requests until EOF. -/
def serve (base : BaseEnv) (importMs : Nat) (stdin out : IO.FS.Stream) : IO Unit := do
  out.putStrLn (Json.mkObj [("event", "ready"), ("environment", base.name),
    ("imports", toJson (base.imports.map (toString ·.module))), ("import_ms", importMs)]).compress
  out.flush
  repeat
    let line ← stdin.getLine
    if line.isEmpty then return
    let line := rtrim line
    if line.isEmpty then continue
    try
      handle base line out
    catch e =>
      respond out .null (Fatal.toJson (.internal s!"worker failure: {e}"))

end EurekaEngine.Worker
