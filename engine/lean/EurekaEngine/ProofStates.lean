import EurekaEngine.Check

open Lean Elab

namespace EurekaEngine

/-! ## extract_proof_states -/

/-- Byte offsets of the end of each line (1-based line index in the result's position). -/
def lineEnds (src : String) : Array Nat := Id.run do
  let bytes := src.toUTF8
  let mut out := #[]
  for i in [:bytes.size] do
    if bytes[i]! == 10 then
      let endPos := if i > 0 && bytes[i - 1]! == 13 then i - 1 else i
      out := out.push endPos
  -- The editor has a final empty line when the source ends with a newline.
  return out.push bytes.size

private structure RenderedGoals where
  before? : Option String := none
  after? : Option String := none

private structure IndexedGoal where
  goal : GoalsAtResult
  hangingBy : Bool
  rendering? : Option (IO.Ref RenderedGoals)

private structure LineGoals where
  rows : Std.HashMap Nat (List IndexedGoal) := {}
  hangingLines : Std.HashSet Nat := {}

-- Lean 4.34.1 and later can resolve a `by` block's indentation at its enclosing tactic.
private def editorUsesEnclosingIndentation : Bool := by
  run_tac
    if (← getEnv).contains `Lean.Elab.GoalsAtResult.hangingBy then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact true))
    else
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact false))


private def firstLineAt (ends : Array Nat) (offset : Nat) : Nat := Id.run do
  let mut low := 0
  let mut high := ends.size
  while low < high do
    let middle := (low + high) / 2
    if ends[middle]! < offset then low := middle + 1
    else high := middle
  return low

-- Results within each line are kept in reverse tree order while joining siblings.
private def LineGoals.append (earlier later : LineGoals) : LineGoals :=
  if earlier.rows.isEmpty then later else {
    rows := later.rows.fold (fun rows index goals => rows.insert index (goals ++ rows.getD index []))
      earlier.rows
    hangingLines := later.hangingLines.fold (fun lines index => lines.insert index) earlier.hangingLines }

private def LineGoals.resolveIndentation (goals : LineGoals) (lineColumns : Array Nat)
    (column : Nat) (cancelTk? : Option IO.CancelToken) : IO LineGoals := do
  let mut rows := goals.rows
  for index in goals.hangingLines do
    checkCancellation cancelTk?
    rows := rows.modify index fun line => line.map fun row =>
      if row.hangingBy then
        let goal := { row.goal with indented := lineColumns[index]! ≤ column }
        { row with goal, hangingBy := false }
      else row
  return { rows }

private partial def lastNestedTacticTail (start stop : RawPos) (tree : InfoTree) : Nat :=
  match tree with
  | .node info@(.ofTacticInfo tactic) children =>
    if let `(by $_) := tactic.stx then 0 else
      let tail := match info.pos?, info.tailPos? with
        | some pos, some tail => if pos != start || tail != stop then tail.idx else 0
        | _, _ => 0
      children.foldl (fun latest child => max latest (lastNestedTacticTail start stop child)) tail
  | .node (.ofMacroExpansionInfo _) children =>
    children.foldl (fun latest child => max latest (lastNestedTacticTail start stop child)) 0
  | _ => 0

-- Batch the bottom-up choice made by `InfoTree.goalsAt?` across the line ends.
private def goalsByLine (fm : FileMap) (ends lineColumns : Array Nat) (cmd : CmdInfo)
    (cancelTk? : Option IO.CancelToken) : IO (Array LineGoals) := do
  let sourceEnd := fm.source.utf8ByteSize
  let mut trees : Array LineGoals := #[]
  for tree in cmd.trees do
    let found? ← tree.visitM (postNode := fun ctx info children subtrees => do
      checkCancellation cancelTk?
      let mut found : LineGoals := {}
      for subtree in subtrees do
        if let some goals := subtree then found := found.append goals
      let .ofTacticInfo tactic := info | return found
      let (some start, some stop) := (info.pos?, info.tailPos?) | return found
      let stx := tactic.stx
      let byBlock := stx.getNumArgs == 2 && stx[0].isToken "by"
      let hangingBy := editorUsesEnclosingIndentation && (stx.isToken "by" || byBlock)
      -- Through Lean 4.30 the editor treats the trailing space of an empty `by` as unindented.
      let unindentedBy := Lean.version.major == 4 && Lean.version.minor ≤ 30 &&
        byBlock && stx[1].getNumArgs == 1 && stx[1][0].isMissing
      let trailing := stop.idx + stx.getTrailingSize
      let begin := firstLineAt ends start.idx
      let endLine :=
        if trailing == sourceEnd then ends.size else firstLineAt ends (max (stop.idx + 1) trailing)
      -- Only rows from this info node share the cache, with separate before and after states.
      let rendering? : Option (IO.Ref RenderedGoals) ←
        if begin + 1 < endLine then some <$> IO.mkRef {} else pure none
      let column := (fm.toPosition start).column
      found ← found.resolveIndentation lineColumns column cancelTk?
      let mut lastNested := none
      for index in [begin:endLine] do
        checkCancellation cancelTk?
        let hover := RawPos.ofIdx ends[index]!
        let nested := found.rows.getD index []
        if !nested.isEmpty && (hover < stop || !nested.all (·.goal.indented)) then continue
        if lastNested.isNone then
          lastNested := some <| children.foldl (fun latest child =>
            max latest (lastNestedTacticTail start stop child)) 0
        let goal : GoalsAtResult := {
          ctxInfo := ctx
          tacticInfo := tactic
          useAfter := hover > start && hover.idx ≥ lastNested.getD 0
          indented := !unindentedBy && column > lineColumns[index]!
          priority := if hover.idx == trailing then 0 else 1
        }
        found := {
          rows := found.rows.insert index [{ goal, hangingBy, rendering? }]
          hangingLines := if hangingBy then found.hangingLines.insert index else found.hangingLines }
      return found)
    if let some rows := found? then trees := trees.push rows
  return trees

private def indexedLineGoals (trees : Array LineGoals) (index : Nat) : List IndexedGoal :=
  -- Lean resolves priority separately inside each info tree.
  trees.toList.flatMap fun found =>
    let goals := found.rows.getD index []
    let priority := goals.foldl (fun maxPriority row => max maxPriority row.goal.priority) 0
    (goals.filter (·.goal.priority == priority)).reverse

private def renderLineGoals (results : List IndexedGoal) (opts : Options)
    (cancelTk? : Option IO.CancelToken) : IO String := do
  let mut blocks := []
  for row in results do
    checkCancellation cancelTk?
    let result := row.goal
    let goals := if result.useAfter then result.tacticInfo.goalsAfter else result.tacticInfo.goalsBefore
    if goals.isEmpty then continue
    if let some cache := row.rendering? then
      let saved ← cache.get
      if let some text := (if result.useAfter then saved.after? else saved.before?) then
        blocks := text :: blocks
        continue
    let mctx := if result.useAfter then result.tacticInfo.mctxAfter else result.tacticInfo.mctxBefore
    let text ← ppGoals { result.ctxInfo with mctx } goals opts
    if let some cache := row.rendering? then
      cache.modify fun saved =>
        if result.useAfter then { saved with after? := some text }
        else { saved with before? := some text }
    blocks := text :: blocks
  return if blocks.isEmpty then "no goals" else "\n".intercalate blocks.reverse

def extractProofStates : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let content ← Args.str args "content"
  let common ← CommonArgs.parse args
  let cfg := { common.toConfig cancelTk? with captureTacticSnapshots := true }
  let p ← runProcess base cfg content common.timeoutSeconds
  tryLeanIO common.timeoutSeconds do
    let fm := p.inputCtx.fileMap
    let ends := lineEnds p.content
    let lineColumns ← ends.mapM fun pos => do
      checkCancellation cancelTk?
      return (fm.toPosition (RawPos.ofIdx pos)).column
    let cap := 10000000
    let printOptions := common.ppOptions
    let mut states : Array Json := #[]
    let mut total := 0
    let mut truncated := false
    let mut tool : Msgs := {}
    let mut cmdIndex := 0
    let mut indexed := false
    let mut commandGoals : Array LineGoals := #[]
    for i in [:ends.size] do
      checkCancellation cancelTk?
      let line := i + 1
      let hover : RawPos := RawPos.ofIdx ends[i]!
      while true do
        let some next := p.cmds[cmdIndex + 1]? | break
        if hover.idx < next.startPos.idx then break
        cmdIndex := cmdIndex + 1
        indexed := false
      let some cmd := p.cmds[cmdIndex]? | break
      -- The editor can show goals throughout whitespace and comments after the last tactic.
      let stop := (cmd.stx.getTrailingTailPos?.getD cmd.endPos).idx
      if hover.idx < cmd.startPos.idx || hover.idx > stop then continue
      if !indexed then
        commandGoals ← goalsByLine fm ends lineColumns cmd cancelTk?
        indexed := true
      let results := indexedLineGoals commandGoals i
      if results.isEmpty then continue
      let text ← renderLineGoals results printOptions cancelTk?
      if total + text.length > cap then
        truncated := true
        tool := tool.warning s!"proof_states truncated at line {line}: the 10,000,000-character cap was reached"
        break
      total := total + text.length
      states := states.push (Json.mkObj [("line", line), ("proof_state", text)])
    checkCancellation cancelTk?
    -- Return the same line boundaries used to look up the goals.
    let fields ← baseResponse p tool t0 #[("parse_ms", p.elabMs)] cancelTk? (content := p.content)
    return Json.mkObj <| fields.toList ++ [("proof_states", Json.arr states), ("truncated", truncated)]

end EurekaEngine
