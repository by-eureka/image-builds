import Std.Sync.Mutex

namespace EurekaEngine.Deadline

private inductive State where
  | idle
  | armed (atMs : Nat) (token : IO.CancelToken)
  | stopped

/-- A deadline watcher shared by the sequential requests of one worker. -/
structure Watchdog where private mk ::
  private state : Std.Mutex State
  private changed : Std.Condvar

private def Watchdog.watch (watchdog : Watchdog) : BaseIO Unit := do
  repeat
    let delay? ← watchdog.state.atomically do
      match ← get with
      | .stopped => return none
      | .idle =>
        watchdog.changed.wait watchdog.state.mutex
        return some 0
      | .armed atMs token =>
        let remaining := atMs - (← IO.monoMsNow)
        if remaining == 0 then
          token.set
          set State.idle
        -- Older Lean toolchains have no timed condition-variable wait.
        -- Poll only while armed, bounding the delay before noticing a replacement.
        return some (min remaining 10).toUInt32
    let some delay := delay? | return
    if delay > 0 then IO.sleep delay

/-- Start and join a watcher around one worker's request loop. -/
def withWatchdog (run : Watchdog → IO α) : IO α := do
  let watchdog := Watchdog.mk (← Std.Mutex.new .idle) (← Std.Condvar.new)
  let watcher ← watchdog.watch.asTask (prio := .dedicated)
  try run watchdog finally
    watchdog.state.atomically do set State.stopped
    watchdog.changed.notifyOne
    IO.wait watcher

/-- Arm a fresh token for the current request and disarm it when the action returns or fails. -/
def Watchdog.withTimeout (watchdog : Watchdog) (milliseconds : UInt32)
    (run : IO.CancelToken → IO α) : IO α := do
  let token ← IO.CancelToken.new
  if milliseconds == 0 then
    token.set
    return ← run token
  let atMs := (← IO.monoMsNow) + milliseconds.toNat
  watchdog.state.atomically do set (State.armed atMs token)
  watchdog.changed.notifyOne
  try run token finally watchdog.state.atomically do
    -- The action can finish after the deadline, before the next watcher poll.
    if (← IO.monoMsNow) ≥ atMs then token.set
    set State.idle

end EurekaEngine.Deadline
