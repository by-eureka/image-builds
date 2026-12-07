/-
Eureka Engine: `repair_proofs` and `simplify_theorems`.

Both tools propose textual edits from the elaborated file and keep an edit only
when re-elaboration shows it helped: no new errors, no new sorries.
-/
import Lean
import EurekaEngine.Compat
import EurekaEngine.Util
import EurekaEngine.Frontend
import EurekaEngine.Decls
import EurekaEngine.Check
import EurekaEngine.Transform

open Lean Elab Meta

namespace EurekaEngine

/-! ## Measuring a declaration -/

/-- Errors and explicit proof holes inside a declaration. -/
structure DeclHealth where
  errors : Nat
  firstError : Nat  -- byte offset of the first error, or the end of the file
  sorries : Nat     -- explicit holes in the declaration and its auxiliaries
deriving Repr, BEq

/-- Distinct explicit holes, including the label that distinguishes equal-typed goals.
An applied hole may appear in the type and the value of several elaboration auxiliaries. -/
def countProofHoles (exprs : Array Expr) : Nat := runST fun σ => do
  let holes : ST.Ref σ (Std.HashSet Expr) ← ST.mkRef ({} : Std.HashSet Expr)
  for e in exprs do
    if !e.hasNonSyntheticSorry then continue
    e.forEach' (m := ST σ) fun part => do
      if part.isNonSyntheticSorry then
        let arity := if (Meta.isLabeledSorry? part).isSome then 3 else 2
        -- In an application such as (sorry : P → Q) (sorry : P), visit both operands.
        if part.getAppNumArgs == arity then
          holes.modify (·.insert part)
          return false
      return true
  return (← holes.get).size

def declHealth (p : Processed) (d : Decl) : DeclHealth := Id.run do
  let fm := p.inputCtx.fileMap
  let mut errors := 0
  let mut first := p.content.utf8ByteSize
  let mut sorries := 0
  for m in d.cmd.messages do
    let pos := (fm.ofPosition m.pos).idx
    if !d.syn.containsPos (RawPos.ofIdx pos) then continue
    if m.severity == .error then
      errors := errors + 1
      -- Relative to the declaration, so inserted text before it does not shift the comparison.
      if pos - d.syn.startPos.idx < first then first := pos - d.syn.startPos.idx
    if m.severity == .warning && m.data.hasTag (· == `hasSorry) then sorries := sorries + 1
  if let some name := d.name? then
    let mut exprs := #[]
    let constants := if d.cmd.newConsts.contains name then d.cmd.newConsts else d.cmd.newConsts.push name
    for c in constants do
      if !name.isPrefixOf c then continue
      if let some info := d.env.find? c then
        exprs := exprs.push info.type
        if let some value := constValue? info then exprs := exprs.push value
    sorries := max sorries (countProofHoles exprs)
  return { errors, firstError := first, sorries }

/-- The declaration called `name` in a (re-)processed file. -/
def findDecl (decls : Array Decl) (name : Name) : Option Decl :=
  decls.find? (·.userName == name)

/-- Re-elaborate `content` and measure the declaration `name`. -/
def measure (base : BaseEnv) (cfg : ProcessConfig) (content : String) (name : Name) :
    IO (Processed × Array Decl × Option DeclHealth) := do
  let p ← process base cfg content
  let decls ← collectDecls p
  return (p, decls, (findDecl decls name).map (declHealth p))

/-- Is the declaration healthy: no errors and no sorries? -/
def DeclHealth.clean (h : DeclHealth) : Bool := h.errors == 0 && h.sorries == 0

/-! ## Syntax helpers -/

/-- All nodes in `stx` (pre-order) satisfying `pred`. -/
partial def findNodes (stx : Syntax) (pred : Syntax → Bool) (acc : Array Syntax := #[]) : Array Syntax :=
  match stx with
  | .node _ _ args =>
    let acc := if pred stx then acc.push stx else acc
    args.foldl (fun acc a => findNodes a pred acc) acc
  | _ => acc

/-- Innermost node satisfying `pred` whose range contains `pos`. -/
partial def innermostAt (stx : Syntax) (pos : RawPos) (pred : Syntax → Bool) : Option Syntax := Id.run do
  let candidates := findNodes stx fun n =>
    pred n && (match n.getPos?, n.getTailPos? with
      | some b, some e => b.idx ≤ pos.idx && pos.idx ≤ e.idx
      | _, _ => false)
  let mut best : Option Syntax := none
  for c in candidates do
    match best with
    | none => best := some c
    | some b =>
      let w (n : Syntax) := (n.getTailPos?.getD pos).idx - (n.getPos?.getD pos).idx
      if w c < w b then best := some c
  return best

/-- Is this a tactic sequence node? -/
def isTacticSeq (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Tactic.tacticSeq || stx.isOfKind ``Parser.Tactic.tacticSeq1Indented ||
  stx.isOfKind ``Parser.Tactic.tacticSeqBracketed

/-- The tactics of a tactic sequence, in order (skipping separators). -/
def seqTactics (seq : Syntax) : Array Syntax :=
  let inner := if seq.isOfKind ``Parser.Tactic.tacticSeq then seq[0] else seq
  let evens (args : Array Syntax) : Array Syntax := Id.run do
    let mut out := #[]
    for i in [:args.size] do
      if i % 2 == 0 then out := out.push args[i]!
    return out
  if inner.isOfKind ``Parser.Tactic.tacticSeq1Indented then evens inner[0].getArgs
  else if inner.isOfKind ``Parser.Tactic.tacticSeqBracketed then evens inner[1].getArgs
  else #[]

/-- Does the tactic sequence put its tactics on their own lines (after the `by`)? -/
def seqIsMultiline (src : String) (byPos : RawPos) (seq : Syntax) : Bool :=
  let fm := FileMap.ofString src
  match (seqTactics seq)[0]? with
  | some t => (fm.toPosition (t.getPos?.getD byPos)).line > (fm.toPosition byPos).line
  | none => false

/-- Edit appending tactic `tac` at the end of the block whose `by`/`·` node is `node`. -/
def appendTacticEdit (src : String) (node : Syntax) (tac : String) : Option Edit := do
  let seq ← node.getArgs.find? isTacticSeq
  let kw := node[0]
  let kwPos ← kw.getPos?
  let tactics := seqTactics seq
  if tactics.isEmpty then
    let kwEnd ← kw.getTailPos?
    return { start := kwEnd.idx, stop := kwEnd.idx, text := s!" {tac}" }
  let last := tactics.back!
  let lastEnd ← last.getTailPos?
  if seqIsMultiline src kwPos seq then
    let indent := lineIndent src (last.getPos?.getD lastEnd)
    return { start := lastEnd.idx, stop := lastEnd.idx, text := "\n" ++ String.mk (List.replicate indent ' ') ++ tac }
  else
    return { start := lastEnd.idx, stop := lastEnd.idx, text := s!"; {tac}" }

/-- Edit removing tactic `t` (and everything after it) from the sequence `seq`. -/
def truncateSeqEdit (src : String) (seq : Syntax) (t : Syntax) : Option Edit := do
  let tactics := seqTactics seq
  let i ← tactics.findIdx? (fun x => x.getPos? == t.getPos?)
  let b ← t.getPos?
  let e ← tactics.back!.getTailPos?
  if i == 0 then
    -- Removing every tactic: leave `skip` so the block still parses.
    return { start := b.idx, stop := e.idx, text := "skip" }
  let prevEnd ← tactics[i - 1]!.getTailPos?
  let _ := src
  return { start := prevEnd.idx, stop := e.idx, text := "" }

/-! ## repair_proofs -/

def repairs : Array String := #["remove_unknown_options", "enable_autoImplicit", "relax_defeq_transparency",
  "insert_sorries", "remove_extraneous_tactics", "apply_terminal_tactics", "replace_unsafe_tactics"]

structure RepairState where
  content : String
  p : Processed
  decls : Array Decl
  stats : Array (String × Nat) := repairs.map (·, 0)
  tool : Msgs := {}

def RepairState.bump (s : RepairState) (k : String) : RepairState :=
  match s.stats.findIdx? (·.1 == k) with
  | some i => { s with stats := s.stats.modify i fun (k, n) => (k, n + 1) }
  | none => { s with stats := s.stats.push (k, 1) }

/-- The selected declarations of the current state (by name, since positions move). -/
def selectedNow (s : RepairState) (names : Array Name) : Array Decl :=
  s.decls.filter fun d => names.contains d.userName

/-- Apply `edits` to the state's content and re-elaborate. -/
def RepairState.apply (s : RepairState) (base : BaseEnv) (cfg : ProcessConfig) (edits : Array Edit) : IO RepairState := do
  if edits.isEmpty then return s
  let content := applyEdits s.content edits
  let p ← process base cfg content
  let decls ← collectDecls p
  return { s with content, p, decls }

/-- Try an edit on a declaration; keep it when `better` says the new health improves on the old. -/
def tryEdit (s : RepairState) (base : BaseEnv) (cfg : ProcessConfig) (d : Decl) (edit : Edit)
    (better : DeclHealth → DeclHealth → Bool) : IO (Option RepairState) := do
  let before := declHealth s.p d
  let content := applyEdits s.content #[edit]
  let (p, decls, after?) ← measure base cfg content d.userName
  match after? with
  | some after => if better before after then return some { s with content, p, decls } else return none
  | none => return none

/-- The `set_option` construct around a position: a `set_option … in` wrapper (command, term or
tactic level), or a bare `set_option` command. -/
def setOptionNodeAt? (cmd : CmdInfo) (pos : RawPos) : Option Syntax :=
  let wrapper := innermostAt cmd.stx pos fun n =>
    (n.isOfKind ``Parser.Command.in && n[0].getKind.toString.endsWith "set_option") ||
    n.isOfKind ``Parser.Term.set_option || n.isOfKind ``Parser.Tactic.set_option
  match wrapper with
  | some w => some w
  | none => innermostAt cmd.stx pos (·.isOfKind ``Parser.Command.set_option)

/-- Tactic blocks that ended with goals open, and the number of goals at that block. -/
def openGoalBlocks (p : Processed) (d : Decl) : IO (Array (Syntax × Nat)) := do
  let mut blocks := #[]
  for m in d.cmd.messages do
    if m.severity != .error || !(← m.data.toString).startsWith "unsolved goals" then continue
    let pos := p.inputCtx.fileMap.ofPosition m.pos
    if !d.syn.containsPos pos then continue
    let some node := innermostAt d.syn.core pos (fun n =>
      n.isOfKind ``Parser.Term.byTactic || n.getKind.toString.endsWith "cdot") | continue
    let goals := (tacticAt? d.cmd pos).map (·.2.goalsAfter.length) |>.getD 1
    blocks := blocks.push (node, goals)
  return blocks

private def nextRepairSite? (stx : Syntax) (next : Nat) (matchesKind : Syntax → Bool) :
    Option (Syntax × RawPos × RawPos) :=
  (findNodes stx matchesKind).findSome? fun node => do
    let b ← node.getPos?
    let e ← node.getTailPos?
    guard (next ≤ b.idx && b.idx < e.idx)
    return (node, b, e)

private def firstTerminalEdit (s : RepairState) (base : BaseEnv) (cfg : ProcessConfig) (d : Decl)
    (tactics : Array String) (makeEdit : String → Option Edit) (better : DeclHealth → DeclHealth → Bool) : IO (Option (RepairState × Edit)) := do
  for tac in tactics do
    let some edit := makeEdit tac | continue
    if let some improved ← tryEdit s base cfg d edit better then
      return some (improved.bump "apply_terminal_tactics", edit)
  return none

private def terminalRepairs (base : BaseEnv) (cfg : ProcessConfig) (s0 : RepairState)
    (name : Name) (tactics : Array String) : IO RepairState := do
  let unclosed (s : RepairState) (pos : RawPos) : RepairState :=
    let line := (s.p.inputCtx.fileMap.toPosition pos).line
    { s with tool := s.tool.error s!"apply_terminal_tactics: no terminal tactic closed the goal at line {line} in '{name}'" }
  let mut s := s0
  let mut next := 0
  repeat
    let some d := findDecl s.decls name | break
    let some (site, b, e) := nextRepairSite? d.syn.core next (fun n =>
      n.isOfKind ``Parser.Tactic.tacticSorry || n.isOfKind ``Parser.Term.sorry) | break
    let makeEdit (tac : String) : Option Edit := some {
      start := b.idx, stop := e.idx, text := if site.isOfKind ``Parser.Term.sorry then s!"by {tac}" else tac }
    match ← firstTerminalEdit s base cfg d tactics makeEdit (fun old new => new.errors ≤ old.errors && new.sorries < old.sorries) with
    | some (improved, edit) =>
      s := improved
      next := b.idx + edit.text.utf8ByteSize
    | none =>
      s := unclosed s b
      next := e.idx
  -- Visit inner and later blocks first. Re-read their current syntax after each accepted edit.
  let mut before := s.content.utf8ByteSize + 1
  repeat
    let some d := findDecl s.decls name | break
    let blocks ← openGoalBlocks s.p d
    let eligible := blocks.filter fun (n, _) => n.getPos?.any (fun b => b.idx < before)
    let ordered := eligible.qsort fun a b => (a.1.getPos?.getD 0).idx > (b.1.getPos?.getD 0).idx
    let some (node, goals) := ordered[0]? | break
    let some b := node.getPos? | break
    before := b.idx
    let makeEdit := fun tac => appendTacticEdit s.content node (if goals > 1 then s!"all_goals {tac}" else tac)
    match ← firstTerminalEdit s base cfg d tactics makeEdit (fun old new => new.errors < old.errors && new.sorries ≤ old.sorries) with
    | some (improved, _) => s := improved
    | none => s := unclosed s b
  return s

def runRepairs (base : BaseEnv) (cfg : ProcessConfig) (s0 : RepairState) (names : Array Name)
    (passes : Array String) (terminalTactics : Array String) : IO RepairState := do
  let mut s := s0
  let fm (s : RepairState) := s.p.inputCtx.fileMap
  for pass in repairs do
    if !passes.contains pass then continue
    match pass with
    | "remove_unknown_options" =>
      let mut edits : Array Edit := #[]
      for cmd in s.p.cmds do
        for m in cmd.messages do
          if m.severity != .error then continue
          let text ← m.data.toString
          if !(text.startsWith "unknown option" || text.startsWith "Unknown option") then continue
          let pos := (fm s).ofPosition m.pos
          let some node := setOptionNodeAt? cmd pos | continue
          if node.isOfKind ``Parser.Command.set_option then
            if let some (b, e) := commandSpan s.content node then edits := edits.push { start := b, stop := e, text := "" }
          else
            -- `set_option … in <inner>`: drop the prefix, keep the inner part.
            let inner := node.getArgs.back!
            let (some b, some ib) := (node.getPos?, inner.getPos?) | continue
            edits := edits.push { start := b.idx, stop := ib.idx, text := "" }
      for _ in edits do s := s.bump pass
      s ← s.apply base cfg edits
    | "enable_autoImplicit" | "relax_defeq_transparency" =>
      let optionName := if pass == "enable_autoImplicit" then "autoImplicit true" else "backward.isDefEq.respectTransparency false"
      let available ← (do
        try
          let _ ← getOptionDecl (if pass == "enable_autoImplicit" then `autoImplicit else `backward.isDefEq.respectTransparency)
          pure true
        catch _ => pure false : IO Bool)
      if !available then continue
      for name in names do
        let some d := findDecl s.decls name | continue
        let h := declHealth s.p d
        if h.errors == 0 then continue
        if pass == "enable_autoImplicit" then
          -- Only worth trying when an identifier is unknown in the signature.
          let hasUnknown ← d.cmd.messages.anyM fun m => do
            let t ← m.data.toString
            return m.severity == .error && (t.startsWith "unknown identifier" || t.startsWith "Unknown identifier")
          if !hasUnknown then continue
        let edit : Edit := { start := d.cmd.startPos.idx, stop := d.cmd.startPos.idx, text := s!"set_option {optionName} in\n" }
        if let some s' ← tryEdit s base cfg d edit (fun before after => after.errors == 0 || after.firstError > before.firstError) then
          s := s'.bump pass
    | "insert_sorries" =>
      let mut edits : Array Edit := #[]
      for d in selectedNow s names do
        for (node, goals) in ← openGoalBlocks s.p d do
          let tac := if goals > 1 then "all_goals sorry" else "sorry"
          if let some e := appendTacticEdit s.content node tac then edits := edits.push e
      for _ in edits do s := s.bump pass
      s ← s.apply base cfg edits
    | "remove_extraneous_tactics" =>
      let mut edits : Array Edit := #[]
      for d in selectedNow s names do
        for m in d.cmd.messages do
          if m.severity != .error then continue
          let text ← m.data.toString
          if !(text.startsWith "No goals to be solved" || text.startsWith "no goals to be proved" || text.startsWith "no goals") then continue
          let pos := (fm s).ofPosition m.pos
          if !d.syn.containsPos pos then continue
          -- The sequence holding the tactic at the error.
          let some seq := innermostAt d.cmd.stx pos (fun n => isTacticSeq n && (seqTactics n).any (·.getPos? == some pos)) | continue
          let some t := (seqTactics seq).find? (·.getPos? == some pos) | continue
          if let some e := truncateSeqEdit s.content seq t then edits := edits.push e
      for _ in edits do s := s.bump pass
      s ← s.apply base cfg edits
    | "apply_terminal_tactics" =>
      for name in names do s ← terminalRepairs base cfg s name terminalTactics
    | "replace_unsafe_tactics" =>
      for name in names do
        let mut next := 0
        repeat
          let some d := findDecl s.decls name | break
          let some (_, b, e) := nextRepairSite? d.syn.core next (fun n => n.getKind.toString.endsWith "nativeDecide") | break
          let edit : Edit := { start := b.idx, stop := e.idx, text := "decide +kernel" }
          match ← tryEdit s base cfg d edit (fun before after => after.errors ≤ before.errors && after.sorries ≤ before.sorries) with
          | some s' =>
            s := s'.bump pass
            next := b.idx + edit.text.utf8ByteSize
          | none =>
            let line := ((fm s).toPosition b).line
            s := { s with tool := s.tool.error s!"replace_unsafe_tactics: native_decide at line {line} in '{name}' could not be replaced by decide +kernel" }
            next := e.idx
    | _ => pure ()
  return s

def repairProofs : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let content ← Args.str args "content"
  let common ← CommonArgs.parse args
  let sel ← Selection.parse args
  let passes := (← Args.strList? args "repairs").getD repairs
  for r in passes do
    if !repairs.contains r then userError s!"invalid args: repairs: unknown repair '{r}'"
  let terminal := (← Args.strList? args "terminal_tactics").getD #["grind"]
  let cfg := common.toConfig cancelTk?
  let p ← runProcess base cfg content common.timeoutSeconds
  let decls ← tryIO (collectDecls p)
  let chosen ← selectedDecls base cfg content sel p decls
  let names := chosen.map (·.userName)
  let s0 : RepairState := { content := p.content, p, decls }
  let s ← tryIO (runRepairs base cfg s0 names passes terminal)
  let lean ← tryIO s.p.leanMessages
  let mut tool := s.tool
  if p.headerSubstituted then
    tool := tool.info "The imports did not match the environment's default header; the default header was substituted (ignore_imports=true)"
  let okay := !s.p.hasErrors && tool.errors.isEmpty
  let t1 ← tryIO nowMs
  let out := if s.content.endsWith "\n" then s.content else s.content ++ "\n"
  return Json.mkObj [
    ("lean_messages", toJson lean), ("tool_messages", toJson tool), ("content", Json.str out),
    ("timings", Json.mkObj [("parse_ms", p.elabMs), ("total_ms", t1 - t0)]),
    ("repair_stats", Json.mkObj (s.stats.map fun (k, n) => (k, Json.num n)).toList),
    ("okay", Json.bool okay)]

/-! ## simplify_theorems -/

def simplifications : Array String := #["remove_unused_tactics", "rename_unused_vars", "remove_unused_haves",
  "apply_try_this", "apply_linter_hints"]

/-- Leaf tactics of a proof (tactic nodes without tactic children), innermost first, plus
`t <;> u` combinators as candidates for dropping the right-hand side. -/
partial def leafTactics (env : Environment) (stx : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  match stx with
  | .node _ k args =>
    let cat := (Parser.parserExtension.getState env).categories.find? `tactic
    let isTac := match cat with
      | some c => c.kinds.contains k && !isTacticSeq stx && k != ``Parser.Tactic.nestedTactic && k != ``Parser.Tactic.paren
      | none => false
    let acc := args.foldl (fun acc a => leafTactics env a acc) acc
    let hasTacticChild := args.any fun a => (leafTactics env a #[]).size > 0
    if isTac && (!hasTacticChild || k.toString.endsWith "«tactic_<;>_»") then acc.push stx else acc
  | _ => acc

/-- Edit deleting a tactic: its whole line when it stands alone, otherwise the tactic and the
separator before it. -/
def deleteTacticEdit (src : String) (t : Syntax) : Option Edit := do
  let b ← t.getPos?
  let e ← t.getTailPos?
  let lineStart := lineStartIdx src b
  let onlyOnLine := (trim (byteSlice src lineStart b.idx)).isEmpty &&
    (let rest := byteSlice src e.idx (src.utf8ByteSize); rest.isEmpty || rest.startsWith "\n" || rest.startsWith "\r")
  if onlyOnLine then
    let stop := if byteAt? src e.idx == some 10 then e.idx + 1 else e.idx
    return { start := lineStart, stop, text := "" }
  -- `a; b` or `a <;> b`: remove the separator too.
  let mut start := b.idx
  let mut i := b.idx
  while i > 0 && (byteAt? src (i - 1) == some 32) do i := i - 1
  if i ≥ 3 && byteSlice src (i - 3) i == "<;>" then start := i - 3
  else if i ≥ 1 && byteSlice src (i - 1) i == ";" then start := i - 1
  while start > 0 && byteAt? src (start - 1) == some 32 do start := start - 1
  return { start, stop := e.idx, text := "" }

/-- A binder unused in its own declaration can still be supplied by name later in the file. -/
private def renameUnusedBinders (s : RepairState) (base : BaseEnv) (cfg : ProcessConfig)
    (edits : Array Edit) : IO RepairState := do
  let accepts (p : Processed) : IO Bool := do
    if !p.hasErrors then return true
    if !s.p.hasErrors then return false
    return (← p.leanMessages).errors == (← s.p.leanMessages).errors
  let mut batch ← s.apply base cfg edits
  if ← accepts batch.p then
    for _ in edits do batch := batch.bump "rename_unused_vars"
    return batch
  if edits.size == 1 then return s
  -- Work right to left so the remaining byte offsets refer to the original binders.
  let mut kept := s
  for e in edits.qsort (fun a b => a.start > b.start) do
    let trial ← kept.apply base cfg #[e]
    if ← accepts trial.p then kept := trial.bump "rename_unused_vars"
  return kept

/-- Use the same text and range as Lean's editor action, including multiline replacements. -/
private def suggestedEdits (p : Processed) (d : Decl) (body : Syntax) : IO (Array Edit) := do
  let some bounds := body.getRange? | return #[]
  let fm := p.inputCtx.fileMap
  let mut suggestions := #[]
  for m in d.cmd.messages do
    if m.severity != .information then continue
    let message ← m.data.toString
    if !(message.startsWith "Try this:" || message.startsWith "Try these:") then continue
    let pos := fm.ofPosition m.pos
    if pos < bounds.start || pos >= bounds.stop then continue
    suggestions := suggestions.push (pos, message)
  if suggestions.isEmpty then return #[]
  let infos := allInfos d.cmd
  let mut edits := #[]
  for (pos, message) in suggestions do
    let mut hasAction := false
    for (_, info) in infos do
      let .ofCustomInfo ci := info | continue
      if ci.stx.getPos? != some pos then continue
      let some action := ci.value.get? Meta.Tactic.TryThis.TryThisInfo | continue
      hasAction := true
      for edit in tryThisEdits action do
        let first := fm.lspPosToUtf8Pos edit.range.start
        let last := fm.lspPosToUtf8Pos edit.range.end
        if bounds.start ≤ first && first ≤ last && last ≤ bounds.stop then
          edits := edits.push ⟨first.idx, last.idx, edit.newText⟩
    -- Some custom tactics only log a plain one-line suggestion.
    if !hasAction && message.startsWith "Try this:" then
      let suggestion := trim (byteSlice message 9 message.utf8ByteSize)
      if suggestion.isEmpty then continue
      let some node := innermostAt body pos (fun n => n.getPos? == some pos) | continue
      let (some first, some last) := (node.getPos?, node.getTailPos?) | continue
      edits := edits.push ⟨first.idx, last.idx, (suggestion.splitOn "\n")[0]!⟩
  return edits

def simplifyTheorems : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let content ← Args.str args "content"
  let common ← CommonArgs.parse args
  let sel ← Selection.parse args
  let passes := (← Args.strList? args "simplifications").getD #["remove_unused_tactics", "rename_unused_vars", "remove_unused_haves"]
  for r in passes do
    if !simplifications.contains r then userError s!"invalid args: simplifications: unknown simplification '{r}'"
  let cfg := common.toConfig cancelTk?
  let p ← runProcess base cfg content common.timeoutSeconds
  let decls ← tryIO (collectDecls p)
  let chosen ← selectedDecls base cfg content sel p decls
  let names := chosen.map (·.userName)
  let mut s : RepairState := { content := p.content, p, decls, stats := simplifications.map (·, 0) }
  let mut iterations := 0
  while iterations < 10 do
    let beforeRound := s.content
    iterations := iterations + 1
    for name in names do
      let some d := findDecl s.decls name | continue
      let some body := d.syn.body? | continue
      if (declHealth s.p d).errors > 0 then continue
      let beforeDecl := s.content
      let env := d.cmd.envAfter
      let better (before after : DeclHealth) := after.errors == 0 && after.sorries ≤ before.sorries
      if passes.contains "remove_unused_tactics" then
        -- Try deleting each leaf tactic, last first; stop at the first success (positions move).
        let leaves := (leafTactics env body).filter fun t => !t.isOfKind ``Parser.Tactic.tacticSorry
        let leaves := leaves.qsort fun a b => (a.getPos?.getD 0).idx > (b.getPos?.getD 0).idx
        let mut budget := 40
        for t in leaves do
          if budget == 0 then break
          budget := budget - 1
          let edit? :=
            if t.getKind.toString.endsWith "«tactic_<;>_»" then
              -- `a <;> b` → `a`
              do
                let b ← t[1].getPos?
                let e ← t.getTailPos?
                let ae ← t[0].getTailPos?
                let _ := b
                pure { start := ae.idx, stop := e.idx, text := "" }
            else deleteTacticEdit s.content t
          let some edit := edit? | continue
          if let some s' ← tryIO (tryEdit s base cfg d edit better) then
            s := s'.bump "remove_unused_tactics"
            break
        if s.content != beforeDecl then continue
      if passes.contains "remove_unused_haves" then
        let haves := (haveNodes body).qsort fun a b => (a.getPos?.getD 0).idx > (b.getPos?.getD 0).idx
        for h in haves do
          let some edit := deleteTacticEdit s.content h | continue
          if let some s' ← tryIO (tryEdit s base cfg d edit better) then
            s := s'.bump "remove_unused_haves"
            break
        if s.content != beforeDecl then continue
      if passes.contains "rename_unused_vars" then
        -- Linter warnings on binders of the signature.
        let some sig := d.syn.sig? | pure ()
        let mut edits : Array Edit := #[]
        for m in d.cmd.messages do
          if m.severity != .warning then continue
          let text ← tryIO m.data.toString
          if !(text.startsWith "unused variable" || text.startsWith "Variable name") then continue
          let pos := s.p.inputCtx.fileMap.ofPosition m.pos
          let (some sb, some se) := (sig.getPos?, sig.getTailPos?) | continue
          if !(sb.idx ≤ pos.idx && pos.idx < se.idx) then continue
          -- The identifier at the warning.
          let idents := findIdents sig
          let some (b, e) := idents.find? (fun (b, _) => b.idx == pos.idx) | continue
          if byteSlice s.content b.idx e.idx == "_" then continue
          edits := edits.push { start := b.idx, stop := e.idx, text := "_" }
        if !edits.isEmpty then
          let s' ← tryIO (renameUnusedBinders s base cfg edits)
          if s'.content != s.content then
            s := s'
            continue
      if passes.contains "apply_try_this" then
        for edit in ← tryIO (suggestedEdits s.p d body) do
          if byteSlice s.content edit.start edit.stop == edit.text then continue
          if let some s' ← tryIO (tryEdit s base cfg d edit better) then
            s := s'.bump "apply_try_this"
            break
        if s.content != beforeDecl then continue
      if passes.contains "apply_linter_hints" then
        for m in d.cmd.messages do
          if m.severity != .warning then continue
          let text ← tryIO m.data.toString
          if !(text.startsWith "This simp argument is unused" || (text.splitOn "unused simp arg").length > 1) then continue
          let pos := s.p.inputCtx.fileMap.ofPosition m.pos
          if !d.syn.containsPos pos then continue
          -- The argument node at the position, inside a `[...]` list: drop it with its comma.
          let some arg := innermostAt d.cmd.stx pos (fun n => n.getPos? == some pos && n.getKind.toString.endsWith "simpLemma") | continue
          let (some b, some e) := (arg.getPos?, arg.getTailPos?) | continue
          let mut start := b.idx
          let mut stop := e.idx
          -- Prefer removing a following comma, else a preceding one.
          let mut j := stop
          while byteAt? s.content j == some 32 do j := j + 1
          if byteAt? s.content j == some 44 then
            stop := j + 1
            while byteAt? s.content stop == some 32 do stop := stop + 1
          else
            let mut i := start
            while i > 0 && byteAt? s.content (i - 1) == some 32 do i := i - 1
            if i > 0 && byteAt? s.content (i - 1) == some 44 then start := i - 1
          let edit : Edit := { start, stop, text := "" }
          if let some s' ← tryIO (tryEdit s base cfg d edit better) then
            s := s'.bump "apply_linter_hints"
            break
    if s.content == beforeRound then break
  let lean ← tryIO s.p.leanMessages
  let mut tool : Msgs := {}
  tool := tool.info s!"simplify_theorems completed in {iterations} iterations"
  if p.headerSubstituted then
    tool := tool.info "The imports did not match the environment's default header; the default header was substituted (ignore_imports=true)"
  let t1 ← tryIO nowMs
  let out := if s.content.endsWith "\n" then s.content else s.content ++ "\n"
  return Json.mkObj [
    ("lean_messages", toJson lean), ("tool_messages", toJson tool), ("content", Json.str out),
    ("timings", Json.mkObj [("parse_ms", p.elabMs), ("total_ms", t1 - t0)]),
    ("simplification_stats", Json.mkObj (s.stats.map fun (k, n) => (k, Json.num n)).toList)]
where
  /-- Identifier ranges in a syntax tree. -/
  findIdents (stx : Syntax) : Array (RawPos × RawPos) :=
    (findNodesIdent stx #[])
  findNodesIdent : Syntax → Array (RawPos × RawPos) → Array (RawPos × RawPos)
    | .ident info _ _ _, acc =>
      match info.getPos?, info.getTailPos? with
      | some b, some e => acc.push (b, e)
      | _, _ => acc
    | .node _ _ args, acc => args.foldl (fun acc a => findNodesIdent a acc) acc
    | _, acc => acc

end EurekaEngine
