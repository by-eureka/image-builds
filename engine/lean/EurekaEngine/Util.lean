/-
Eureka Engine: shared utilities.

Messages in the three buckets the API uses, the fatal-error envelope, JSON
argument readers that produce `user_error`s, and small string/position helpers.
-/
import Lean
import Lean.Util.Diff
import EurekaEngine.Compat

open Lean

namespace EurekaEngine

/-- Debug tracing to stderr, on when `ENGINE_TRACE` is set (for narrowing down crashes). -/
def trace (msg : String) : IO Unit := do
  if (← IO.getEnv "ENGINE_TRACE").isSome then IO.eprintln s!"[engine] {msg}"

/-- Messages in the three buckets of the API (`errors`, `warnings`, `infos`). -/
structure Msgs where
  errors : Array String := #[]
  warnings : Array String := #[]
  infos : Array String := #[]
deriving ToJson, FromJson, Inhabited, Repr

namespace Msgs
def append (a b : Msgs) : Msgs := ⟨a.errors ++ b.errors, a.warnings ++ b.warnings, a.infos ++ b.infos⟩
instance : Append Msgs := ⟨append⟩
def isEmpty (m : Msgs) : Bool := m.errors.isEmpty && m.warnings.isEmpty && m.infos.isEmpty
def error (m : Msgs) (s : String) : Msgs := { m with errors := m.errors.push s }
def warning (m : Msgs) (s : String) : Msgs := { m with warnings := m.warnings.push s }
def info (m : Msgs) (s : String) : Msgs := { m with infos := m.infos.push s }
end Msgs

/-- A request-level failure, serialized as the API's envelope. -/
inductive Fatal where
  /-- `{"user_error": ...}`: the request is invalid. -/
  | user (msg : String)
  /-- `{"internal_error": ...}`: a bug in the engine. -/
  | internal (msg : String)
  /-- `{"error": ..., "error_type": ...}`: a runtime failure (timeout, resources). -/
  | runtime (msg : String) (errorType : Option String := none)
deriving Repr

def Fatal.toJson : Fatal → Json
  | .user m => Json.mkObj [("user_error", m)]
  | .internal m => Json.mkObj [("internal_error", m)]
  | .runtime m none => Json.mkObj [("error", m)]
  | .runtime m (some t) => Json.mkObj [("error", m), ("error_type", t)]

/-- The engine monad: `IO` plus request-level failures. -/
abbrev EngineM := ExceptT Fatal IO

def userError (msg : String) : EngineM α := throw (.user msg)
def internalError (msg : String) : EngineM α := throw (.internal msg)

/-- The IO error marker used when a Lean request's cancel token fires. -/
def timeoutMarker := "__eureka_timeout__"

def checkCancellation (cancelTk? : Option IO.CancelToken) : IO Unit := do
  if let some token := cancelTk? then
    if ← token.isSet then
      throw (IO.userError timeoutMarker)

/-- Run an `IO` action, turning `IO` errors into internal errors. -/
def tryIO (x : IO α) : EngineM α := do
  match ← (x.toBaseIO : BaseIO (Except IO.Error α)) with
  | .ok a => return a
  | .error e => internalError (toString e)

/-! ## Argument readers -/

namespace Args

def invalid (field : String) (expected : String) : EngineM α :=
  userError s!"invalid args: {field}: {expected} expected"

def field? (args : Json) (k : String) : Option Json :=
  match args.getObjVal? k with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

def str? (args : Json) (k : String) : EngineM (Option String) := do
  match field? args k with
  | none => return none
  | some (.str s) => return some s
  | some _ => invalid k "String"

def str (args : Json) (k : String) : EngineM String := do
  match ← str? args k with
  | some s => return s
  | none => invalid k "String"

def strD (args : Json) (k : String) (d : String) : EngineM String :=
  return (← str? args k).getD d

def bool (args : Json) (k : String) (d : Bool) : EngineM Bool := do
  match field? args k with
  | none => return d
  | some (.bool b) => return b
  | some _ => invalid k "Bool"

/-- A JSON number is a signed mantissa divided by a power of ten.
Discard decimal places only when every discarded digit is zero. -/
private def exactInt? (n : JsonNumber) : Option Int := Id.run do
  let mut value := n.mantissa
  if value == 0 then return some 0
  for _ in [:n.exponent] do
    if value % 10 != 0 then return none
    value := value / 10
  return some value

def nat (args : Json) (k : String) (d : Nat) : EngineM Nat := do
  match field? args k with
  | none => return d
  | some (.num n) =>
    match exactInt? n with
    | some (.ofNat v) => return v
    | _ => invalid k "Nat"
  | some _ => invalid k "Nat"

def readFloat (args : Json) (k : String) (d : Float) : Except Fatal Float :=
  match field? args k with
  | none => .ok d
  | some (.num n) => .ok n.toFloat
  | some _ => .error (.user s!"invalid args: {k}: Float expected")

def float (args : Json) (k : String) (d : Float) : EngineM Float :=
  liftExcept (readFloat args k d)

def strList? (args : Json) (k : String) : EngineM (Option (Array String)) := do
  match field? args k with
  | none => return none
  | some (.arr xs) =>
    let ys ← xs.mapM fun
      | .str s => pure s
      | _ => invalid k "List[String]"
    return some ys
  | some _ => invalid k "List[String]"

def intList? (args : Json) (k : String) : EngineM (Option (Array Int)) := do
  match field? args k with
  | none => return none
  | some (.arr xs) =>
    let ys ← xs.mapM fun
      | .num n =>
        match exactInt? n with
        | some v => pure v
        | none => invalid k "List[Int]"
      | _ => invalid k "List[Int]"
    return some ys
  | some _ => invalid k "List[Int]"

def strMap? (args : Json) (k : String) : EngineM (Option (Array (String × String))) := do
  match field? args k with
  | none => return none
  | some (.obj m) =>
    let mut out := #[]
    for (key, v) in objEntries m do
      match v with
      | .str s => out := out.push (key, s)
      | _ => invalid k "Dict[String, String]"
    return some out
  | some _ => invalid k "Dict[String, String]"

/-- A JSON object of Lean options, validated against the registered option declarations.
`onlyPP` restricts to `pp.*` options (for `delab_options`). -/
def options (args : Json) (k : String) (onlyPP : Bool := false) : EngineM Options := do
  match field? args k with
  | none => return Options.empty
  | some (.obj m) =>
    let decls ← tryIO getOptionDecls
    let mut opts : Options := Options.empty
    for (key, v) in objEntries m do
      let name := key.toName
      if onlyPP && !(`pp).isPrefixOf name then
        userError s!"invalid args: {k}: only pp.* options are accepted, got '{key}'"
      let some decl := decls.find? name
        | userError s!"invalid args: {k}: unknown option '{key}'"
      match decl.defValue, v with
      | .ofBool _, .bool b => opts := setOption opts name (.ofBool b)
      | .ofNat _, .num n =>
        let some (.ofNat v) := exactInt? n
          | userError s!"invalid args: {k}: option '{key}' expects a natural number"
        opts := setOption opts name (.ofNat v)
      | .ofInt _, .num n =>
        let some v := exactInt? n
          | userError s!"invalid args: {k}: option '{key}' expects an integer"
        opts := setOption opts name (.ofInt v)
      | .ofString _, .str s => opts := setOption opts name (.ofString s)
      | .ofName _, .str s => opts := setOption opts name (.ofName s.toName)
      | .ofSyntax _, _ => userError s!"invalid args: {k}: option '{key}' cannot be set here"
      | _, _ => userError s!"invalid args: {k}: option '{key}' has the wrong type"
    return opts
  | some _ => invalid k "Dict"

end Args

/-! ## Strings and positions -/

/-- The substring between two raw positions. -/
def sliceStr (s : String) (b e : RawPos) : String :=
  byteSlice s b.idx e.idx

/-- Hash syntax without positions, as in Lean's structural equality.
The map still compares the complete syntax, including raw and pre-resolved identifiers. -/
partial def syntaxStructureHash : Syntax → UInt64
  | .missing => 0
  | .atom _ value => mixHash 1 (hash value)
  | .ident _ _ name _ => mixHash 2 (hash name)
  | .node _ kind args =>
    args.foldl (fun acc arg => mixHash acc (syntaxStructureHash arg)) (mixHash 3 (hash kind))

/-- The source text covered by a syntax node (without leading/trailing whitespace). -/
def stxText (src : String) (stx : Syntax) : String :=
  match stx.getPos?, stx.getTailPos? with
  | some b, some e => sliceStr src b e
  | _, _ => ""

/-- Line/column (1-based line, 0-based codepoint column) of a raw position. -/
def toPosition (fm : FileMap) (p : RawPos) : Position := fm.toPosition p

/-- `fileName:line:col[-line:col]: kind: msg\n`, the format of the API's `lean_messages`. -/
def formatMessageString (fm : FileMap) (pos : RawPos) (endPos? : Option RawPos)
    (kind : String) (msg : String) : String :=
  let s := formatPosMessage "-" (fm.toPosition pos) (endPos?.map fm.toPosition) kind msg
  if s.endsWith "\n" then s else s ++ "\n"

def severityKind : MessageSeverity → String
  | .error => "error"
  | .warning => "warning"
  | .information => "info"

/-- Format a Lean message the way the API does. -/
def formatMessage (m : Message) : IO String := do
  let str ← m.data.toString
  let s := formatPosMessage "-" m.pos m.endPos (severityKind m.severity) str
  return if s.endsWith "\n" then s else s ++ "\n"

/-- Format messages in order, checking cancellation between lazy diagnostics. -/
def bucketMessages (msgs : Array Message) (cancelTk? : Option IO.CancelToken := none) : IO Msgs := do
  let mut out : Msgs := {}
  for m in msgs do
    checkCancellation cancelTk?
    let s ← formatMessage m
    out := match m.severity with
      | .error => out.error s
      | .warning => out.warning s
      | .information => out.info s
  checkCancellation cancelTk?
  return out

/-- Current wall-clock milliseconds. -/
def nowMs : IO Nat := IO.monoMsNow

/-- Strip a `_private.<module>.0.` prefix. -/
def userFacingName (n : Name) : Name :=
  (privateToUserName? n).getD n

/-- Qualify a written declaration name in its command scope. -/
def qualifyDeclName (ns written : Name) : Name :=
  if `_root_ |>.isPrefixOf written then written.replacePrefix `_root_ .anonymous
  else ns ++ written

/-- Does `n` end with the components of `suffix`? (`Foo.bar` ends with `bar`.) -/
partial def nameEndsWith (n suffix : Name) : Bool :=
  if n == suffix then true
  else match n, suffix with
    | .str p s, .str q t => s == t && (q.isAnonymous || nameEndsWith p q)
    | .num p i, .num q j => i == j && (q.isAnonymous || nameEndsWith p q)
    | _, _ => false

/-- Return the edited top-level document in the caller's line-ending convention. -/
def sourceLineEndings (original output : String) : String := Id.run do
  if !original.contains '\r' then return output
  let canonical := original.crlfToLf
  if canonical == original then return output
  if canonical == output then return original
  let mixed := (original.replace "\r\n" "").contains '\n'
  if !mixed then return output.replace "\n" "\r\n"
  -- In a mixed file, align surviving lines and give inserted lines the surrounding convention.
  let rawLines := (original.splitOn "\n").toArray
  let edited := (output.splitOn "\n").toArray
  let mut sourceLine := 0
  let mut crlf := rawLines[0]!.endsWith "\r"
  let mut lines := #[]
  for (action, line) in Diff.diff (canonical.splitOn "\n").toArray edited do
    if action != .insert then
      if sourceLine + 1 < rawLines.size then crlf := rawLines[sourceLine]!.endsWith "\r"
      sourceLine := sourceLine + 1
    if action != .delete then
      lines := lines.push (if crlf && lines.size + 1 < edited.size then line ++ "\r" else line)
  return String.intercalate "\n" lines.toList

/-- Group a tactic script without changing its layout, comments, or literals. -/
def parenthesizeTacticScript (script : String) : String :=
  s!"(\n{script}\n)"

/-- Render a terminal candidate in a position that expects one tactic. -/
def terminalScript (tac : String) : String :=
  if tac.contains '\n' || tac.contains ';' || (tac.splitOn "--").length > 1 then
    parenthesizeTacticScript tac
  else tac

/-- Indentation (number of leading spaces) of the line containing byte position `p`. -/
def lineIndent (src : String) (p : RawPos) : Nat := Id.run do
  let fm := FileMap.ofString src
  let pos := fm.toPosition p
  let lineStart := fm.ofPosition { line := pos.line, column := 0 }
  let mut i := lineStart.idx
  let mut n := 0
  while byteAt? src i == some 32 do
    i := i + 1
    n := n + 1
  return n

/-- Byte offset of the start of the line containing `p`. -/
def lineStartIdx (src : String) (p : RawPos) : Nat :=
  let fm := FileMap.ofString src
  (fm.ofPosition { line := (fm.toPosition p).line, column := 0 }).idx

/-- Replace `[b, e)` in `src` with `repl`. -/
def splice (src : String) (b e : RawPos) (repl : String) : String :=
  byteSlice src 0 b.idx ++ repl ++ byteSlice src e.idx src.utf8ByteSize

/-- A textual edit on the source, by byte range. -/
structure Edit where
  start : Nat
  stop : Nat
  text : String
deriving Repr, Inhabited

/-- Edits in source order, keeping the earliest edit when ranges overlap. -/
def orderedEdits (edits : Array Edit) : Array Edit := Id.run do
  let mut kept := #[]
  let mut stop := 0
  for edit in edits.qsort (fun a b => a.start < b.start || (a.start == b.start && a.stop < b.stop)) do
    if edit.start < stop then continue
    kept := kept.push edit
    stop := edit.stop
  return kept

/-- Map a surviving source position through edits in the order returned by `orderedEdits`. -/
def editedPosition? (edits : Array Edit) (pos : Nat) : Option Nat := Id.run do
  let mut shifted := pos
  for edit in edits do
    if pos < edit.start then break
    if pos < edit.stop then return none
    shifted := shifted + edit.text.utf8ByteSize - (edit.stop - edit.start)
  return some shifted

/-- A value indexed by its source range, with its original elaboration order. -/
structure LocatedInfo (α : Type) where
  start : Nat
  stop : Nat
  order : Nat
  info : α

namespace LocatedInfo

def index (infos : Array α) (rangeOf : α → Option (RawPos × RawPos)) : Array (LocatedInfo α) :=
  (infos.zipIdx.filterMap fun (info, order) => do
    let (start, stop) ← rangeOf info
    return { start := start.idx, stop := stop.idx, order, info }).qsort (fun a b => a.start < b.start)

def ofSyntax (infos : Array α) (syntaxOf : α → Syntax) : Array (LocatedInfo α) :=
  index infos fun info => do
    let stx := syntaxOf info
    return (← stx.getPos?, ← stx.getTailPos?)

/-- Find snapshots in a written range, retaining their original elaboration order. -/
def within (infos : Array (LocatedInfo α)) (begin stop : Nat) (containEnd := true) :
    Array (LocatedInfo α) := Id.run do
  let mut low := 0
  let mut high := infos.size
  while low < high do
    let middle := low + (high - low) / 2
    let some info := infos[middle]? | break
    if info.start < begin then low := middle + 1 else high := middle
  let mut contained := #[]
  for i in [low:infos.size] do
    let some info := infos[i]? | break
    if stop < info.start then break
    if !containEnd || info.stop ≤ stop then contained := contained.push info
  return contained.qsort (fun a b => a.order < b.order)

end LocatedInfo

/-- The union of inclusive source ranges, stored as sorted disjoint spans. -/
structure SourceRangeIndex where
  private mk ::
  spans : Array (RawPos × RawPos)

def SourceRangeIndex.ofRanges (ranges : Array (RawPos × RawPos)) : SourceRangeIndex := Id.run do
  let mut disjoint := #[]
  for (start, stop) in ranges.qsort (fun a b => a.1.idx < b.1.idx) do
    if stop.idx < start.idx then continue
    if let some (previousStart, previousStop) := disjoint.back? then
      if start.idx ≤ previousStop.idx then
        let endPos := if previousStop.idx < stop.idx then stop else previousStop
        disjoint := disjoint.set! (disjoint.size - 1) (previousStart, endPos)
        continue
    disjoint := disjoint.push (start, stop)
  return ⟨disjoint⟩

def SourceRangeIndex.contains (index : SourceRangeIndex) (pos : RawPos) : Bool :=
  index.spans.binSearchContains (pos, pos) (fun before after => before.2.idx < after.1.idx)

/-- Apply non-overlapping edits (any order) to `src`. Overlapping edits keep the earliest. -/
def applyEdits (src : String) (edits : Array Edit) : String := Id.run do
  let mut out := ""
  let mut cur := 0
  for e in orderedEdits edits do
    out := out ++ byteSlice src cur e.start ++ e.text
    cur := e.stop
  out := out ++ byteSlice src cur src.utf8ByteSize
  return out

/-! ## Persistent maps -/

universe u v w

private unsafe def foldMapNodeChanges {α : Type u} {β : Type v} {σ : Type w}
    [BEq α] [Hashable α] (before : PHashMap α β)
    (visit : σ → α → Option β → β → σ) (oldNode newNode : PersistentHashMap.Node α β)
    (result : σ) : σ := Id.run do
  if ptrEq oldNode newNode then return result
  let add acc key value := visit acc key (before.find? key) value
  let scan node acc := ({ root := node } : PHashMap α β).foldl add acc
  let .entries oldEntries := oldNode | return scan newNode result
  let .entries newEntries := newNode | return scan newNode result
  let mut result := result
  for i in [:newEntries.size] do
    let entry := newEntries[i]!
    let previous := oldEntries[i]?.getD .null
    if ptrEq previous entry then continue
    match entry, previous with
    | .entry key value, _ => result := add result key value
    | .ref current, .ref old => result := foldMapNodeChanges before visit old current result
    -- A collision can turn one entry into a subtree with old and new keys.
    | .ref current, _ => result := scan current result
    | .null, _ => continue
  return result

private unsafe def foldMapEntryChangesFast {α : Type u} {β : Type v} {σ : Type w}
    [BEq α] [Hashable α] (before after : PHashMap α β) (initial : σ)
    (visit : σ → α → Option β → β → σ) : σ :=
  foldMapNodeChanges before visit before.root after.root initial

/-- Fold over entries in the new map with their previous values. The visitor must leave
the accumulator unchanged for equal old and new values, so shared nodes can be skipped. -/
@[implemented_by foldMapEntryChangesFast]
def foldMapEntryChanges {α : Type u} {β : Type v} {σ : Type w} [BEq α] [Hashable α]
    (before after : PHashMap α β) (initial : σ)
    (visit : σ → α → Option β → β → σ) : σ :=
  after.foldl (fun acc key value => visit acc key (before.find? key) value) initial

/-- Keys added to a persistent map, in the traversal order of the new map.
The compiled implementation skips identical immutable nodes shared by the maps. -/
def addedMapKeys {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (before after : PHashMap α β) : Array α :=
  foldMapEntryChanges before after #[] fun keys name previous _ =>
    if previous.isSome then keys else keys.push name

end EurekaEngine
