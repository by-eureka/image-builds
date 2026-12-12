/-
Eureka Engine: `repair_proofs` and `simplify_theorems`.

Both tools propose textual edits from the elaborated file and keep an edit only
when re-elaboration shows it helped: no new errors, no new sorries.
-/
import Lean
import Std.Data.TreeSet
import EurekaEngine.Compat
import EurekaEngine.Util
import EurekaEngine.Frontend
import EurekaEngine.Decls
import EurekaEngine.ElaboratedDecls
import EurekaEngine.Check
import EurekaEngine.Transform
import EurekaEngine.Verify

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

/-- Source sites that elaborated a hole even if the surrounding declaration failed. -/
private def elaboratedHoleSites (d : Decl) : Nat := Id.run do
  let mut sites : Std.HashSet Nat := {}
  for (_, info) in allInfos d.cmd do
    let some pos := info.stx.getPos? | continue
    if !d.syn.containsPos pos then continue
    let hasHole := match info with
      | .ofTermInfo ti => ti.stx.isOfKind ``Parser.Term.sorry && ti.expr.hasNonSyntheticSorry
      | .ofTacticInfo ti => ti.stx.isOfKind ``Parser.Tactic.tacticSorry &&
          ti.goalsBefore.any fun goal =>
            (ti.mctxAfter.eAssignment.find? goal).any Expr.hasNonSyntheticSorry
      | _ => false
    if hasHole then sites := sites.insert pos.idx
  return sites.size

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
    if !d.generated && m.severity == .warning && m.data.hasTag (· == `hasSorry) then sorries := sorries + 1
  if let some name := d.name? then
    let mut exprs := #[]
    for c in d.auxiliaryNames.push name do
      -- Older compilers add unlabeled placeholders to their intermediate definitions.
      let compilerStage := match c with
        | .str _ "_cstage1" | .str _ "_cstage2" => true
        | _ => false
      if c != name && compilerStage then continue
      if let some info := d.env.find? c then
        exprs := exprs.push info.type
        if let some value := constValue? info then exprs := exprs.push value
    sorries := max sorries (countProofHoles exprs)
  if errors > 0 && !d.generated then
    sorries := max sorries (elaboratedHoleSites d)
  return { errors, firstError := first, sorries }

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

/-- Find the narrowest matching node at each position, breaking ties in syntax order. -/
def innermostAtPositions (stx : Syntax) (positions : Array RawPos) (pred : Syntax → Bool)
    (cancelTk? : Option IO.CancelToken := none) : IO (Std.HashMap Nat Syntax) := do
  checkCancellation cancelTk?
  let ranges := (findNodes stx pred).zipIdx.filterMap fun (node, order) => do
    let start ← node.getPos?
    let stop ← node.getTailPos?
    return ({ start := start.idx, stop := stop.idx, order, info := node } : LocatedInfo Syntax)
  let ranked := ranges.qsort fun a b =>
    let wa := a.stop - a.start
    let wb := b.stop - b.start
    wa < wb || (wa == wb && a.order < b.order)
  let mut pending := positions.foldl (fun (acc : Std.TreeSet Nat) pos => acc.insert pos.idx) {}
  let mut found := {}
  for range in ranked do
    checkCancellation cancelTk?
    if pending.isEmpty then break
    -- The first containing range wins, so each byte position is assigned once.
    repeat
      let some pos := pending.getGE? range.start | break
      if range.stop < pos then break
      checkCancellation cancelTk?
      pending := pending.erase pos
      found := found.insert pos range.info
  return found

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
def seqIsMultiline (src : String) (byPos : RawPos) (seq : Syntax)
    (fm : FileMap := FileMap.ofString src) : Bool :=
  match (seqTactics seq)[0]? with
  | some t => (fm.toPosition (t.getPos?.getD byPos)).line > (fm.toPosition byPos).line
  | none => false

/-- End of the comments that start on the tactic's last line. The parser's trailing span
bounds the scan so that a following token, including a declaration docstring, stays outside it. -/
private def trailingTacticCommentEnd (src : String) (stx : Syntax) (tail : RawPos) : Nat := Id.run do
  let limit := (stx.getTrailingTailPos?.getD tail).idx
  let isByte (i : Nat) (c : Char) := byteAt? src i == some c.toNat.toUInt8
  let mut pos := tail.idx
  let mut kept := pos
  while pos < limit do
    while pos < limit && (isByte pos ' ' || isByte pos '\t') do
      pos := pos + 1
    if pos + 1 ≥ limit then break
    if isByte pos '-' && isByte (pos + 1) '-' then
      while pos < limit && !isByte pos '\n' && !isByte pos '\r' do
        pos := pos + 1
      return pos
    if !(isByte pos '/' && isByte (pos + 1) '-') then break
    pos := pos + 2
    let mut depth := 1
    while pos + 1 < limit && depth > 0 do
      if isByte pos '/' && isByte (pos + 1) '-' then
        depth := depth + 1
        pos := pos + 2
      else if isByte pos '-' && isByte (pos + 1) '/' then
        depth := depth - 1
        pos := pos + 2
      else pos := pos + 1
    if depth > 0 then break
    kept := pos
  return kept

private def blockTacticSeq? (node : Syntax) : Option Syntax :=
  -- An induction alternative wraps its arrow and tactic sequence in an optional RHS.
  let args := if node.isOfKind ``Parser.Tactic.inductionAlt then node[1].getArgs else node.getArgs
  args.find? isTacticSeq

/-- Append a tactic inside the given proof block, preserving its delimiters and comments. -/
def appendTacticEdit (src : String) (node : Syntax) (tac : String)
    (fm : FileMap := FileMap.ofString src) : Option Edit := do
  let seq ← blockTacticSeq? node
  let kw := if node.isOfKind ``Parser.Tactic.inductionAlt then node[1][0] else node[0]
  let kwPos ← kw.getPos?
  let tactics := seqTactics seq
  if tactics.isEmpty then
    let kwEnd ← kw.getTailPos?
    return { start := kwEnd.idx, stop := kwEnd.idx, text := s!" {tac}" }
  let last := tactics.back!
  let lastEnd ← last.getTailPos?
  let nestedTail := !(findNodes last (fun child =>
    child.isOfKind ``Parser.Tactic.tacticSeq1Indented && child.getTailPos? == some lastEnd)).isEmpty
  let afterComment := trailingTacticCommentEnd src last lastEnd
  -- A semicolon after an undelimited nested sequence belongs to that sequence.
  -- A new line keeps trailing comments with the original tactic.
  if nestedTail || afterComment > lastEnd.idx || seqIsMultiline src kwPos seq fm then
    let firstPos := tactics[0]!.getPos?.getD kwPos
    let indent := (fm.toPosition firstPos).column
    return { start := afterComment, stop := afterComment, text := "\n" ++ String.mk (List.replicate indent ' ') ++ tac }
  else
    return { start := lastEnd.idx, stop := lastEnd.idx, text := s!"; {tac}" }

private def truncateTactics (src : String) (tactics : Array Syntax) (i : Nat) : Option Edit := do
  let t ← tactics[i]?
  let b ← t.getPos?
  let last := tactics.back!
  let lastEnd ← last.getTailPos?
  let stop := trailingTacticCommentEnd src last lastEnd
  if i == 0 then
    -- Removing every tactic: leave `skip` so the block still parses.
    return { start := b.idx, stop, text := "skip" }
  let prev := tactics[i - 1]!
  let prevEnd ← prev.getTailPos?
  return { start := trailingTacticCommentEnd src prev prevEnd, stop, text := "" }

/-- Edit removing tactic `t` (and everything after it) from the sequence `seq`. -/
def truncateSeqEdit (src : String) (seq : Syntax) (t : Syntax) : Option Edit := do
  let tactics := seqTactics seq
  let i ← tactics.findIdx? (fun x => x.getPos? == t.getPos?)
  truncateTactics src tactics i

/-! ## repair_proofs -/

def repairs : Array String := #["remove_unknown_options", "enable_autoImplicit", "relax_defeq_transparency",
  "insert_sorries", "remove_extraneous_tactics", "apply_terminal_tactics", "replace_unsafe_tactics"]

/-- Generated siblings can share a byte position. Their public names distinguish them. -/
structure RepairLocation where
  start : Nat
  generatedName : Option Name := none
deriving BEq

private def repairLocation (d : Decl) : RepairLocation :=
  if d.generated then ⟨d.cmd.startPos.idx, some d.userName⟩
  else ⟨d.syn.startPos.idx, none⟩

structure RepairState where
  content : String
  p : Processed
  decls : Array Decl
  /-- The current location of each originally selected declaration, in source order. -/
  selectedLocations : Array (Option RepairLocation) := #[]
  includeGenerated : Bool := false
  stats : Array (String × Nat) := repairs.map (·, 0)
  tool : Msgs := {}

def RepairState.bump (s : RepairState) (k : String) : RepairState :=
  match s.stats.findIdx? (·.1 == k) with
  | some i => { s with stats := s.stats.modify i fun (k, n) => (k, n + 1) }
  | none => { s with stats := s.stats.push (k, 1) }

def RepairState.select (s : RepairState) (chosen : Array Decl) : RepairState :=
  { s with selectedLocations := chosen.map (some ∘ repairLocation) }

private def findDeclAt (decls : Array Decl) (location : RepairLocation) : Option Decl :=
  decls.find? (fun d => repairLocation d == location)

private def RepairState.selectedAt (s : RepairState) (slot : Nat) : Option Decl := do
  let some location ← s.selectedLocations[slot]? | none
  findDeclAt s.decls location

private def RepairState.selectedWritten (s : RepairState) : Array Decl :=
  s.selectedLocations.filterMap fun slot => do
    let location ← slot
    guard location.generatedName.isNone
    findDeclAt s.decls location

private def RepairState.isSelected (s : RepairState) (d : Decl) : Bool :=
  s.selectedLocations.contains (some (repairLocation d))

private def repairedLocation? (edits : Array Edit) (location : RepairLocation) : Option RepairLocation := do
  let start ← editedPosition? edits location.start
  return { location with start }

/-- Apply `edits` to the state's content and re-elaborate. -/
def RepairState.apply (s : RepairState) (base : BaseEnv) (cfg : ProcessConfig) (edits : Array Edit) : IO RepairState := do
  if edits.isEmpty then return s
  let content := applyEdits s.content edits
  let p ← process base cfg content
  let decls ← if s.includeGenerated then stableGeneratedNames <$> collectElaboratedDecls p else collectDecls p
  let applied := orderedEdits edits
  let selectedLocations := s.selectedLocations.map (·.bind (repairedLocation? applied))
  return { s with content, p, decls, selectedLocations }

private def editedDecl? (s : RepairState) (d : Decl) (edits : Array Edit) : Option Decl := do
  let location ← repairedLocation? (orderedEdits edits) (repairLocation d)
  findDeclAt s.decls location

/-- Try an edit on a declaration; keep it when `better` says the new health improves on the old. -/
def tryEdit (s : RepairState) (base : BaseEnv) (cfg : ProcessConfig) (d : Decl) (edit : Edit)
    (better : DeclHealth → DeclHealth → Bool) : IO (Option RepairState) := do
  let before := declHealth s.p d
  let trial ← s.apply base cfg #[edit]
  match editedDecl? trial d #[edit] with
  | some after => return if better before (declHealth trial.p after) then some trial else none
  | none => return none

private def optionAffectsSelection (s : RepairState) (cmd : CmdInfo) (node : Syntax)
    (pos : RawPos) : Bool := Id.run do
  let some range := node.getRange? | return true
  -- A proof-local option is inside its declaration. A command wrapper contains it.
  let affected := s.decls.filter fun d =>
    d.cmd.index == cmd.index &&
      (d.syn.containsPos pos || (range.start ≤ d.syn.startPos && d.syn.endPos ≤ range.stop))
  return affected.isEmpty || (affected.any s.isSelected && affected.all fun d => !d.generated || s.isSelected d)

/-- The `set_option` construct around a position: a `set_option … in` wrapper (command, term or
tactic level), or a bare `set_option` command. -/
def setOptionNodeAt? (cmd : CmdInfo) (pos : RawPos) : Option Syntax :=
  let wrapper := innermostAt cmd.stx pos fun n =>
    let isWrapper := (n.isOfKind ``Parser.Command.in && n[0].getKind.toString.endsWith "set_option") ||
      n.isOfKind ``Parser.Term.set_option || n.isOfKind ``Parser.Tactic.set_option
    -- A diagnostic in the wrapped term or tactic belongs to that code.
    isWrapper && (n.getArgs.back?.bind (·.getPos?)).any (fun first => pos.idx < first.idx)
  match wrapper with
  | some w => some w
  | none => innermostAt cmd.stx pos (·.isOfKind ``Parser.Command.set_option)

/-- Change the value in the innermost matching command wrapper, which takes precedence. -/
private def commandOptionEdit (cmd : CmdInfo) (name : Name) (value : String) : Edit := Id.run do
  let mut inner := cmd.stx
  let mut current := none
  while inner.isOfKind ``Parser.Command.in do
    let wrapper := inner[0]
    if wrapper.isOfKind ``Parser.Command.set_option && wrapper[1].getId == name then
      current := wrapper.getArgs.back?.bind (·.getRange?)
    inner := inner[2]
  if let some range := current then
    return { start := range.start.idx, stop := range.stop.idx, text := value }
  let start := cmd.startPos.idx
  return { start, stop := start, text := s!"set_option {name} {value} in\n" }

/-- Tactic blocks that ended with goals open, and the number of goals at that block. -/
def openGoalBlocks (p : Processed) (d : Decl) (cancelTk? : Option IO.CancelToken := none) :
    IO (Array (Syntax × Nat)) := do
  checkCancellation cancelTk?
  let positions ← d.cmd.messages.filterMapM fun m => do
    checkCancellation cancelTk?
    let pos := p.inputCtx.fileMap.ofPosition m.pos
    if m.severity != .error || !d.syn.containsPos pos then return none
    return if (← m.data.toString).startsWith "unsolved goals" then some pos else none
  if positions.isEmpty then return #[]
  let nodes ← innermostAtPositions d.syn.core positions (fun n =>
    n.isOfKind ``Parser.Term.byTactic || n.getKind.toString.endsWith "cdot" ||
    n.isOfKind ``Parser.Tactic.case || n.isOfKind ``Parser.Tactic.«tacticNext_=>_» ||
    ((n.isOfKind ``Parser.Tactic.inductionAlt || n.isOfKind ``Parser.Term.matchAlt) &&
      (blockTacticSeq? n).isSome)) cancelTk?
  let key (node : Syntax) := (node.getKind, node.getRange?.map fun r => (r.start.idx, r.stop.idx))
  let mut byRange : Std.HashMap (Name × Option (Nat × Nat)) Nat := {}
  let mut byStart : Std.HashMap Nat (Nat × Nat) := {}
  for (_, info) in tacticInfos d.cmd do
    checkCancellation cancelTk?
    let goals := info.goalsAfter.length
    byRange := byRange.alter (key info.stx) fun previous => some (max goals (previous.getD 0))
    if let some pos := info.stx.getPos? then
      let width := (info.stx.getTailPos?.getD pos).idx - pos.idx
      if (byStart[pos.idx]?).all (fun best => width < best.1) then
        byStart := byStart.insert pos.idx (width, goals)
  let mut seen : Std.HashSet Nat := {}
  let mut blocks := #[]
  for pos in positions do
    checkCancellation cancelTk?
    let some node := nodes[pos.idx]? | continue
    let start := (node.getPos?.getD pos).idx
    if seen.contains start then continue
    seen := seen.insert start
    let last := (blockTacticSeq? node).bind fun seq => (seqTactics seq).back?
    -- A bracketed sequence reports its error at the closing brace. A bullet's
    -- own info describes the outer goal list, so read the last tactic inside it.
    let remaining := (last.map (fun tactic => byRange.getD (key tactic) 0)).getD 0
    let goals := if remaining > 0 then remaining else
      (byStart[pos.idx]?.map (·.2)).getD 1
    blocks := blocks.push (node, goals)
  return blocks

private def nextRepairSite? (stx : Syntax) (next : Nat) (matchesKind : Syntax → Bool) :
    Option (Syntax × RawPos × RawPos) :=
  (findNodes stx matchesKind).findSome? fun node => do
    let b ← node.getPos?
    let e ← node.getTailPos?
    guard (next ≤ b.idx && b.idx < e.idx)
    return (node, b, e)

private partial def delimitsTermHole (stx hole : Syntax) : Bool :=
  ((stx.isOfKind ``Parser.Command.declValSimple || stx.isOfKind ``Parser.Term.paren ||
    stx.isOfKind ``Parser.Term.typeAscription) && stx[1] == hole) ||
  (stx.isOfKind ``Parser.Term.anonymousCtor && stx[1].getArgs.contains hole) ||
  stx.getArgs.any (delimitsTermHole · hole)

private def preservesRepair (s improved : RepairState) (d : Decl) (edits : Array Edit)
    (allowTargetSorries := false) : IO Bool := do
  unless ← preservesErrors s.p improved.p #[edits] do return false
  if !d.generated then return true
  let some changed := editedDecl? improved d edits | return false
  let commands := Std.HashSet.ofArray #[d.cmd.index]
  let updated := Std.HashSet.ofArray #[changed.cmd.index]
  if (← generatedDeclarationChange s.p improved.p s.decls commands false updated).isSome then return false
  for peer in s.decls do
    if peer.cmd.index != d.cmd.index || (allowTargetSorries && peer.name? == d.name?) then continue
    let some after := editedDecl? improved peer edits | return false
    if (declHealth improved.p after).sorries > (declHealth s.p peer).sorries then return false
  return true

private def firstTerminalEdit (s : RepairState) (base : BaseEnv) (cfg : ProcessConfig) (d : Decl)
    (tactics : Array String) (makeEdit : String → Option Edit)
    (better : DeclHealth → DeclHealth → Bool) : IO (Option (RepairState × Edit)) := do
  let attempt (tac : String) : IO (Option (RepairState × Edit)) := do
    let some edit := makeEdit tac | return none
    let some improved ← tryEdit s base cfg d edit better | return none
    unless ← preservesRepair s improved d #[edit] do return none
    return some (improved.bump "apply_terminal_tactics", edit)
  if let some result ← tactics.findSomeM? attempt then return some result
  if tactics.size < 2 then return none
  -- A site can run once per goal. Backtrack if a script succeeds without closing its goal.
  let combine (scripts : Array String) :=
    "first" ++ String.join
      (scripts.toList.map fun tac => s!"\n| {parenthesizeTacticScript tac} <;> done")
  if let some result ← attempt (combine tactics) then return some result
  -- An unavailable tactic can prevent the whole fallback from parsing. Parse
  -- each edit in the original command so nested syntax scopes stay active.
  let parserContext : Parser.ParserModuleContext := {
    env := d.cmd.envBefore, options := s.p.opts, currNamespace := d.cmd.currNamespace,
    openDecls := d.cmd.openDecls }
  let parsed := tactics.filter fun tac => Id.run do
    let some edit := makeEdit tac | return false
    let input := Parser.mkInputContext (applyEdits s.content #[edit]) s.p.inputCtx.fileName
    let (_, _, messages) := Parser.parseCommand input parserContext { pos := d.cmd.startPos } {}
    return !messages.hasErrors
  if parsed.size < 2 || parsed.size == tactics.size then return none
  attempt (combine parsed)

private def generatedRepairSite (s : RepairState) (d : Decl) (site : Syntax) : Bool := Id.run do
  let some (start, stop) := invocationRange d.cmd site | return false
  let range : Edit := ⟨start, stop, ""⟩
  return !s.decls.any fun peer =>
    peer.cmd.index == d.cmd.index && usesWrittenRange range peer.syn.decl &&
      (!s.isSelected peer || peer.syn.sig?.any (usesWrittenRange range))

private def terminalRepairs (base : BaseEnv) (cfg : ProcessConfig) (s0 : RepairState)
    (slot : Nat) (tactics : Array String) : IO RepairState := do
  let unclosed (s : RepairState) (d : Decl) (pos : RawPos) : RepairState :=
    let line := (s.p.inputCtx.fileMap.toPosition pos).line
    { s with tool := s.tool.error s!"apply_terminal_tactics: no terminal tactic closed the goal at line {line} in '{d.userName}'" }
  let mut s := s0
  let mut next := 0
  repeat
    let some d := s.selectedAt slot | break
    let some (site, b, e) := nextRepairSite? d.syn.core next (fun n =>
      n.isOfKind ``Parser.Tactic.tacticSorry || n.isOfKind ``Parser.Term.sorry) | break
    if d.generated && !generatedRepairSite s d site then
      s := { s with tool := s.tool.warning s!"A proof hole in '{d.userName}' was kept because its macro argument cannot be edited for this selection" }
      next := e.idx
      continue
    let termHole := site.isOfKind ``Parser.Term.sorry
    let delimited := termHole && delimitsTermHole d.syn.core site
    let makeEdit (tac : String) : Option Edit := do
      let script := terminalScript tac
      let text := if !termHole then script else if delimited then s!"by {script}" else s!"(by {script})"
      return { start := b.idx, stop := e.idx, text }
    match ← firstTerminalEdit s base cfg d tactics makeEdit (fun old new =>
        new.errors ≤ old.errors && new.sorries < old.sorries) with
    | some (improved, edit) =>
      s := improved
      next := b.idx + edit.text.utf8ByteSize
    | none =>
      s := unclosed s d b
      next := e.idx
  -- Visit inner and later blocks first. Re-read their current syntax after each accepted edit.
  let mut before := s.content.utf8ByteSize + 1
  repeat
    let some d := s.selectedAt slot | break
    let blocks ← openGoalBlocks s.p d cfg.cancelTk?
    let eligible := blocks.filter fun (n, _) =>
      n.getPos?.any (fun b => b.idx < before) && (!d.generated || generatedRepairSite s d n)
    let ordered := eligible.qsort fun a b => (a.1.getPos?.getD 0).idx > (b.1.getPos?.getD 0).idx
    let some (node, goals) := ordered[0]? | break
    let some b := node.getPos? | break
    before := b.idx
    let makeEdit := fun tac =>
      let script := terminalScript tac
      appendTacticEdit s.content node (if goals > 1 then s!"all_goals {script}" else script)
        s.p.inputCtx.fileMap
    match ← firstTerminalEdit s base cfg d tactics makeEdit (fun old new =>
        new.errors < old.errors && new.sorries ≤ old.sorries) with
    | some (improved, _) => s := improved
    | none => s := unclosed s d b
  return s

private def extraneousTacticEdits (s : RepairState) (d : Decl)
    (cancelTk? : Option IO.CancelToken) : IO (Array Edit) := do
  checkCancellation cancelTk?
  let mut positions : Std.HashSet Nat := {}
  for m in d.cmd.messages do
    checkCancellation cancelTk?
    if m.severity != .error then continue
    let pos := s.p.inputCtx.fileMap.ofPosition m.pos
    if !d.syn.containsPos pos then continue
    let text ← m.data.toString
    if text.startsWith "No goals to be solved" || text.startsWith "no goals" then
      positions := positions.insert pos.idx
  if positions.isEmpty then return #[]
  let span (node : Syntax) := node.getRange?.map fun r => (r.start.idx, r.stop.idx)
  let mut live : Std.HashSet (Nat × Nat) := {}
  for (_, info) in tacticInfos d.cmd do
    checkCancellation cancelTk?
    if !info.goalsBefore.isEmpty then
      if let some range := span info.stx then live := live.insert range
  let stx := if d.generated then d.syn.core else d.cmd.stx
  let mut indexed : Std.HashMap Nat (Nat × Option Edit) := {}
  for seq in findNodes stx isTacticSeq do
    checkCancellation cancelTk?
    let some (start, stop) := span seq | continue
    let width := stop - start
    let tactics := seqTactics seq
    let mut firstUnused := 0
    for i in [:tactics.size] do
      checkCancellation cancelTk?
      if (span tactics[i]!).any live.contains then firstUnused := i + 1
    for i in [:tactics.size] do
      checkCancellation cancelTk?
      let some pos := tactics[i]!.getPos? | continue
      if pos.idx < start || stop < pos.idx || !positions.contains pos.idx then continue
      if (indexed[pos.idx]?).any (fun previous => previous.1 ≤ width) then continue
      -- The same block can run on several goals. Only trim past every live tactic.
      let edit := if i < firstUnused then none else truncateTactics s.content tactics i
      indexed := indexed.insert pos.idx (width, edit)
  let mut edits := #[]
  for (_, _, edit?) in indexed.toArray do
    checkCancellation cancelTk?
    let some edit := edit? | continue
    if d.generated && !d.syn.body?.any (fun body =>
      unsharedWrittenProofRange s.decls d body edit.start edit.stop) then continue
    edits := edits.push edit
  return edits

private def sorryInsertions (s : RepairState) (decls : Array Decl)
    (cancelTk? : Option IO.CancelToken) : IO (Array Edit × Nat) := do
  let mut insertions : Std.HashMap Nat String := {}
  let mut count := 0
  for d in decls do
    let blocks := (← openGoalBlocks s.p d cancelTk?).qsort fun a b =>
      (a.1.getPos?.getD 0).idx > (b.1.getPos?.getD 0).idx
    for (node, goals) in blocks do
      checkCancellation cancelTk?
      let tac := if goals > 1 then "all_goals sorry" else "sorry"
      let some edit := appendTacticEdit s.content node tac s.p.inputCtx.fileMap | continue
      if d.generated then
        let some (start, stop) := invocationRange d.cmd node | continue
        unless start ≤ edit.start && edit.stop ≤ stop && d.syn.body?.any (fun body =>
          unsharedWrittenProofRange s.decls d body start stop) do continue
      -- Co-located insertions run from the innermost block outwards.
      let text := insertions.getD edit.start "" ++ edit.text
      insertions := insertions.insert edit.start text
      count := count + 1
  return (insertions.toArray.map fun (pos, text) => ⟨pos, pos, text⟩, count)

private def applyGeneratedProofRepair (s : RepairState) (base : BaseEnv) (cfg : ProcessConfig)
    (d : Decl) (edits : Array Edit) (pass : String) (count : Nat)
    (allowTargetSorries := false) : IO RepairState := do
  if edits.isEmpty then return s
  let trial ← s.apply base cfg edits
  let some changed := editedDecl? trial d edits | return s
  unless (declHealth trial.p changed).errors < (declHealth s.p d).errors &&
    (← preservesRepair s trial d edits allowTargetSorries) do return s
  return (List.range count).foldl (fun state _ => state.bump pass) trial

def runRepairs (base : BaseEnv) (cfg : ProcessConfig) (s0 : RepairState)
    (passes : Array String) (terminalTactics : Array String)
    (selectedOptionsOnly : Bool := false) : IO RepairState := do
  let mut s := s0
  let fm (s : RepairState) := s.p.inputCtx.fileMap
  for pass in repairs do
    if !passes.contains pass then continue
    match pass with
    | "remove_unknown_options" =>
      -- In a term or tactic, an unknown outer option can prevent the inner
      -- code from elaborating. Re-read the diagnostics after each batch.
      repeat
        let mut edits : Array Edit := #[]
        for cmd in s.p.cmds do
          for m in cmd.messages do
            if m.severity != .error then continue
            let text ← m.data.toString
            if !(text.startsWith "unknown option" || text.startsWith "Unknown option") then continue
            let pos := (fm s).ofPosition m.pos
            let some node := setOptionNodeAt? cmd pos | continue
            if selectedOptionsOnly && !optionAffectsSelection s cmd node pos then continue
            let span := if node.isOfKind ``Parser.Command.set_option then commandSpan s.content node
              else do
                let b ← node.getPos?
                let inner ← node.getArgs.back?
                let first ← inner.getPos?
                return (b.idx, first.idx)
            let some (begin, stop) := span | continue
            if begin < stop && !edits.any (fun e => e.start == begin && e.stop == stop) then
              edits := edits.push { start := begin, stop, text := "" }
        if edits.isEmpty then break
        s ← s.apply base cfg edits
        for _ in edits do s := s.bump pass
    | "enable_autoImplicit" | "relax_defeq_transparency" =>
      let (optionName, optionValue) := if pass == "enable_autoImplicit" then
        (`autoImplicit, "true")
      else
        (`backward.isDefEq.respectTransparency, "false")
      let available ← (do
        try
          let _ ← getOptionDecl optionName
          pure true
        catch _ => pure false : IO Bool)
      if !available then continue
      for slot in [:s.selectedLocations.size] do
        let some d := s.selectedAt slot | continue
        if d.generated then continue
        let h := declHealth s.p d
        if h.errors == 0 then continue
        if pass == "enable_autoImplicit" then
          -- Only worth trying when an identifier is unknown in the signature.
          let hasUnknown ← d.cmd.messages.anyM fun m => do
            let t ← m.data.toString
            return m.severity == .error && (t.startsWith "unknown identifier" || t.startsWith "Unknown identifier")
          if !hasUnknown then continue
        let edit := commandOptionEdit d.cmd optionName optionValue
        if let some s' ← tryEdit s base cfg d edit (fun before after => after.errors == 0 || after.firstError > before.firstError) then
          s := s'.bump pass
    | "insert_sorries" =>
      let (edits, count) ← sorryInsertions s s.selectedWritten cfg.cancelTk?
      for _ in [:count] do s := s.bump pass
      s ← s.apply base cfg edits
      for slot in [:s.selectedLocations.size] do
        let some d := s.selectedAt slot | continue
        if !d.generated then continue
        let (edits, count) ← sorryInsertions s #[d] cfg.cancelTk?
        s ← applyGeneratedProofRepair s base cfg d edits pass count (allowTargetSorries := true)
    | "remove_extraneous_tactics" =>
      let mut edits : Array Edit := #[]
      for d in s.selectedWritten do edits := edits ++ (← extraneousTacticEdits s d cfg.cancelTk?)
      let applied := orderedEdits edits
      for _ in applied do s := s.bump pass
      s ← s.apply base cfg applied
      for slot in [:s.selectedLocations.size] do
        let some d := s.selectedAt slot | continue
        if !d.generated then continue
        let generatedEdits := orderedEdits (← extraneousTacticEdits s d cfg.cancelTk?)
        s ← applyGeneratedProofRepair s base cfg d generatedEdits pass generatedEdits.size
    | "apply_terminal_tactics" =>
      -- The parser measures offsets in LF-normalized source, including newly inserted tactic text.
      let tactics := terminalTactics.map String.crlfToLf
      for slot in [:s.selectedLocations.size] do s ← terminalRepairs base cfg s slot tactics
    | "replace_unsafe_tactics" =>
      for slot in [:s.selectedLocations.size] do
        let mut next := 0
        repeat
          let some d := s.selectedAt slot | break
          let some (site, b, e) := nextRepairSite? d.syn.core next
            (fun n => n.getKind.toString.endsWith "nativeDecide") | break
          let edit : Edit := { start := b.idx, stop := e.idx, text := "decide +kernel" }
          let trial ← if d.generated && !generatedRepairSite s d site then pure none
            else tryEdit s base cfg d edit (fun before after => after.errors ≤ before.errors && after.sorries ≤ before.sorries)
          if let some improved := trial then
            if !d.generated || (← preservesRepair s improved d #[edit]) then
              s := improved.bump pass
              next := b.idx + edit.text.utf8ByteSize
              continue
          let line := ((fm s).toPosition b).line
          s := { s with tool := s.tool.error s!"replace_unsafe_tactics: native_decide at line {line} in '{d.userName}' could not be replaced by decide +kernel" }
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
  let decls ← stableGeneratedNames <$> tryIO (collectElaboratedDecls p)
  let chosen ← selectedDecls p sel decls
  let s0 := ({ content := p.content, p, decls, includeGenerated := true } : RepairState).select chosen
  let s ← tryLeanIO common.timeoutSeconds (runRepairs base cfg s0 passes terminal sel.isActive)
  let lean ← tryLeanIO common.timeoutSeconds (s.p.leanMessages cancelTk?)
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
    let before := acc.size
    let acc := args.foldl (fun acc a => leafTactics env a acc) acc
    if isTac && (acc.size == before || k.toString.endsWith "«tactic_<;>_»") then acc.push stx else acc
  | _ => acc

/-- Edit deleting a tactic: its whole line when it stands alone, otherwise the tactic and the
adjacent separator. Preserve comments before a following separator. -/
def deleteTacticEdit (src : String) (t : Syntax) : Option Edit := do
  let b ← t.getPos?
  let e ← t.getTailPos?
  let bytes := src.toUTF8
  guard (b ≤ e && e.idx ≤ bytes.size)
  let horizontalSpace (pos : Nat) := bytes[pos]? == some 32 || bytes[pos]? == some 9
  let mut before := b.idx
  while before > 0 && horizontalSpace (before - 1) do before := before - 1
  let mut after := e.idx
  while horizontalSpace after do after := after + 1
  let firstOnLine := before == 0 || bytes[before - 1]? == some 10
  let lineEnd? := match bytes[after]? with
    | none => some after
    | some 10 => some (after + 1)
    | some 13 => if bytes[after + 1]? == some 10 then some (after + 2) else none
    | _ => none
  if firstOnLine then
    if let some stop := lineEnd? then return { start := before, stop, text := "" }
  let separatorWidth :=
    if before ≥ 3 && bytes[before - 3]? == some 60 &&
        bytes[before - 2]? == some 59 && bytes[before - 1]? == some 62 then 3
    else if before ≥ 1 && bytes[before - 1]? == some 59 then 1
    else 0
  if separatorWidth == 0 then
    -- The first tactic in an inline sequence has its separator on the right.
    let separator := (t.getTrailingTailPos?.getD e).idx
    if bytes[separator]? == some 59 then
      let mut stop := separator + 1
      if after == separator then
        while horizontalSpace stop do stop := stop + 1
      return { start := b.idx, stop, text := byteSlice src after separator }
    -- If the tactic leaves a standalone comment, keep its original indentation.
    if firstOnLine && ((bytes[after]? == some 45 && bytes[after + 1]? == some 45) ||
        (bytes[after]? == some 47 && bytes[after + 1]? == some 45)) then
      return { start := b.idx, stop := after, text := "" }
  let mut start := before - separatorWidth
  while start > 0 && horizontalSpace (start - 1) do start := start - 1
  let stop := if lineEnd?.isSome then after else e.idx
  return { start, stop, text := "" }

/-- Drop a simp argument and its separator, keeping the comments between the tokens. -/
def deleteSimpArgEdit (src : String) (stx : Syntax) (pos : RawPos) : Option Edit := do
  let target := fun arg : Syntax =>
    arg.isOfKind ``Parser.Tactic.simpLemma && arg.getPos? == some pos
  -- The parser places each argument next to its comma in one separator array.
  let list ← innermostAt stx pos fun node => node.isOfKind nullKind && node.getArgs.any target
  let items := list.getArgs
  let index ← items.findIdx? target
  let arg ← items[index]!.getRange?
  let commaAt := fun i => do
    let tok ← items[i]?
    guard (tok.getAtomVal == ",")
    tok.getRange?
  let spacesOnly := fun s : String => s.toList.all (· == ' ')
  if let some comma := commaAt (index + 1) then
    let gap := byteSlice src arg.stop.idx comma.start.idx
    if spacesOnly gap then
      let mut stop := comma.stop.idx
      while byteAt? src stop == some 32 do stop := stop + 1
      return ⟨arg.start.idx, stop, ""⟩
    return ⟨arg.start.idx, comma.stop.idx, gap⟩
  if let some comma := commaAt (index - 1) then
    let gap := byteSlice src comma.stop.idx arg.start.idx
    return ⟨comma.start.idx, arg.stop.idx, if spacesOnly gap then "" else gap⟩
  return ⟨arg.start.idx, arg.stop.idx, ""⟩

/-- Re-elaboration can close a goal with a different fallback tactic. Check the selected
declaration and its consumers with the same kernel comparison used by verify_proof. -/
private def trySimplification (s : RepairState) (base : BaseEnv) (cfg : ProcessConfig)
    (d : Decl) (edits : Array Edit) : IO (Option RepairState) := do
  if d.generated then
    let some body := d.syn.body? | return none
    unless edits.all (fun e => unsharedWrittenProofRange s.decls d body e.start e.stop) do return none
  let trial ← s.apply base cfg edits
  let some changed := editedDecl? trial d edits | return none
  let health := declHealth trial.p changed
  if health.errors > 0 || health.sorries > (declHealth s.p d).sorries then return none
  if !(← preservesErrors s.p trial.p #[edits]) then return none
  if d.generated then
    let before := Std.HashSet.ofArray #[d.cmd.index]
    let after := Std.HashSet.ofArray #[changed.cmd.index]
    if (← generatedDeclarationChange s.p trial.p s.decls before false after).isSome then return none
  let affected := s.decls.filter (fun old => old.cmd.index ≥ d.cmd.index)
  let edited := trial.decls.filter (fun newDecl => newDecl.cmd.index ≥ changed.cmd.index)
  let candidates ← requiredDecls trial.p edited
  let key (decl : Decl) := if decl.generated then decl.userName else decl.name?.getD decl.userName
  let mut byName : Std.HashMap Name Required := {}
  for cand in candidates do byName := byName.insert (key cand.decl) cand
  for req in ← requiredDecls s.p affected do
    checkCancellation cfg.cancelTk?
    let some cand := byName.get? (key req.decl) | return none
    -- Even an incomplete definition must retain the value it currently computes.
    let errors ← compareDecl cand.decl.env trial.p.opts true #[] { req with sorriedDef := false } (some cand) false
    if !errors.isEmpty then return none
  -- A different fallback can close the same goal with a stronger assumption.
  let reports ← reportDecls trial.p edited (cancelTk? := cfg.cancelTk?)
  let withDependencies := reports.filter (fun r => r.usesSorry || !r.badAxioms.isEmpty)
  unless withDependencies.isEmpty do
    let original ← reportDecls s.p affected (cancelTk? := cfg.cancelTk?)
    let beforeByName := original.foldl
      (fun (found : Std.HashMap Name DeclReport) r => found.insert (key r.decl) r) {}
    for r in withDependencies do
      checkCancellation cfg.cancelTk?
      let some before := beforeByName[key r.decl]? | return none
      if (r.usesSorry && !before.usesSorry) || !r.badAxioms.all before.badAxioms.contains then
        return none
  return some trial

/-- A binder unused in its own declaration can still be supplied by name later in the file. -/
private def renameUnusedBinders (s : RepairState) (base : BaseEnv) (cfg : ProcessConfig)
    (d : Decl) (edits : Array Edit) : IO RepairState := do
  if let some batch ← trySimplification s base cfg d edits then
    return edits.foldl (fun kept _ => kept.bump "rename_unused_vars") batch
  if edits.size == 1 then return s
  -- Work right to left so the remaining byte offsets refer to the original binders.
  let mut kept := s
  for e in edits.qsort (fun a b => a.start > b.start) do
    let some current := findDeclAt kept.decls (repairLocation d) | break
    if let some trial ← trySimplification kept base cfg current #[e] then
      kept := trial.bump "rename_unused_vars"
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
  let decls ← stableGeneratedNames <$> tryIO (collectElaboratedDecls p)
  let chosen ← selectedDecls p sel decls
  let state : RepairState := {
    content := p.content
    p := p
    decls := decls
    includeGenerated := true
    stats := simplifications.map (·, 0) }
  let mut s := state.select chosen
  let mut iterations := 0
  while iterations < 10 do
    let beforeRound := s.content
    iterations := iterations + 1
    for slot in [:s.selectedLocations.size] do
      let some d := s.selectedAt slot | continue
      let some body := d.syn.body? | continue
      if (declHealth s.p d).errors > 0 then continue
      let beforeDecl := s.content
      let env := d.cmd.envAfter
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
          if let some s' ← tryLeanIO common.timeoutSeconds
              (trySimplification s base cfg d #[edit]) then
            s := s'.bump "remove_unused_tactics"
            break
        if s.content != beforeDecl then continue
      if passes.contains "remove_unused_haves" then
        let haves := (haveNodes body).qsort fun a b => (a.getPos?.getD 0).idx > (b.getPos?.getD 0).idx
        for h in haves do
          let some edit := deleteTacticEdit s.content h | continue
          if let some s' ← tryLeanIO common.timeoutSeconds
              (trySimplification s base cfg d #[edit]) then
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
          let s' ← tryLeanIO common.timeoutSeconds (renameUnusedBinders s base cfg d edits)
          if s'.content != s.content then
            s := s'
            continue
      if passes.contains "apply_try_this" then
        for edit in ← tryIO (suggestedEdits s.p d body) do
          if byteSlice s.content edit.start edit.stop == edit.text then continue
          if let some s' ← tryLeanIO common.timeoutSeconds
              (trySimplification s base cfg d #[edit]) then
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
          let some edit := deleteSimpArgEdit s.content d.cmd.stx pos | continue
          if let some s' ← tryLeanIO common.timeoutSeconds
              (trySimplification s base cfg d #[edit]) then
            s := s'.bump "apply_linter_hints"
            break
    if s.content == beforeRound then break
  let lean ← tryLeanIO common.timeoutSeconds (s.p.leanMessages cancelTk?)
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
