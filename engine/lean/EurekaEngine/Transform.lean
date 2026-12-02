/-
Eureka Engine: source transformations.

`theorem2lemma`, `theorem2sorry`, `have2sorry`, `rename` and `normalize`. All of them
compute textual edits from the parsed (and, where needed, elaborated) source, apply
them, and optionally re-elaborate the result for fresh `lean_messages`.
-/
import Lean
import EurekaEngine.Compat
import EurekaEngine.Util
import EurekaEngine.Frontend
import EurekaEngine.Decls
import EurekaEngine.Check

open Lean Elab Meta

namespace EurekaEngine

/-- Arguments shared by the transformation tools. -/
structure TransformArgs where
  content : String
  common : CommonArgs
  reparse : Bool
  sel : Selection

def TransformArgs.parse (args : Json) (theoremsOnlyDefault := true) : EngineM TransformArgs := do
  return {
    content := ← Args.str args "content"
    common := ← CommonArgs.parse args
    reparse := ← Args.bool args "reparse" true
    sel := ← Selection.parse args theoremsOnlyDefault }

/-- The selected declarations of a parsed file: all theorems (or all declarations) unless
`names`/`indices` restrict them. -/
def selectedDecls (base : BaseEnv) (cfg : ProcessConfig) (content : String) (sel : Selection)
    (p : Processed) (decls : Array Decl) : EngineM (Array Decl) := do
  if !sel.isActive then
    return decls.filter fun d => (!sel.theoremsOnly || d.syn.isTheorem) && d.syn.kind != "unknown"
  let scanned ← tryIO (scanDecls base cfg content)
  match resolveSelection sel scanned with
  | .error e => userError e
  | .ok (cmds, _) =>
    let _ := p
    return decls.filter fun d => cmds.contains d.cmd.index && (!sel.theoremsOnly || d.syn.isTheorem)

/-- Build the response of a transformation: the new content, re-elaborated when `reparse`. -/
def transformResponse (base : BaseEnv) (ta : TransformArgs) (cancelTk? : Option IO.CancelToken)
    (original : Processed) (newContent : String) (tool : Msgs) (t0 : Nat)
    (extra : Array (String × Json) := #[]) : EngineM Json := do
  let newContent := if newContent.endsWith "\n" then newContent else newContent ++ "\n"
  let lean ← tryIO <|
    if ta.reparse then do
      -- Re-elaborate the transformed output for fresh messages.
      let p' ← process base (ta.common.toConfig cancelTk?) newContent
      p'.leanMessages
    else pure ({} : Msgs)
  let mut tool := tool
  if original.headerSubstituted then
    tool := tool.info "The imports did not match the environment's default header; the default header was substituted (ignore_imports=true)"
  let t1 ← tryIO nowMs
  return Json.mkObj <| [
    ("lean_messages", toJson lean), ("tool_messages", toJson tool), ("content", Json.str newContent),
    ("timings", Json.mkObj [("parse_ms", original.elabMs), ("total_ms", t1 - t0)])] ++ extra.toList

/-! ## theorem2lemma -/

def theorem2lemma : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let ta ← TransformArgs.parse args
  let target ← Args.strD args "target" "lemma"
  if target != "lemma" && target != "theorem" then
    userError s!"invalid args: target: 'lemma' or 'theorem' expected, got '{target}'"
  let cfg := { (ta.common.toConfig cancelTk?) with elaborate := false }
  let p ← runProcess base cfg ta.content ta.common.timeoutSeconds
  let decls ← tryIO (collectDecls p)
  let chosen ← selectedDecls base cfg ta.content ta.sel p decls
  let mut edits : Array Edit := #[]
  for d in chosen do
    if !d.syn.isTheorem then continue
    let kw := d.syn.core[0]
    let (some b, some e) := (kw.getPos?, kw.getTailPos?) | continue
    let current := sliceStr p.content b e
    if current != target then edits := edits.push { start := b.idx, stop := e.idx, text := target }
  transformResponse base ta cancelTk? p (applyEdits p.content edits) {} t0

/-! ## theorem2sorry -/

/-- Edit replacing the body of a declaration by `:= sorry`. -/
def sorryBodyEdit (src : String) (d : Decl) : Option Edit := do
  let body ← d.syn.body?
  let b ← body.getPos?
  let e ← body.getTailPos?
  let _ := src
  return { start := b.idx, stop := e.idx, text := ":= sorry" }

def theorem2sorry : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let ta ← TransformArgs.parse args
  let cfg := { (ta.common.toConfig cancelTk?) with elaborate := false }
  let p ← runProcess base cfg ta.content ta.common.timeoutSeconds
  let decls ← tryIO (collectDecls p)
  let chosen ← selectedDecls base cfg ta.content ta.sel p decls
  let mut edits : Array Edit := #[]
  for d in chosen do
    if d.syn.kind == "axiom" || d.syn.kind == "inductive" || d.syn.kind == "structure" ||
       d.syn.kind == "class" || d.syn.kind == "class inductive" then continue
    if let some e := sorryBodyEdit p.content d then edits := edits.push e
  transformResponse base ta cancelTk? p (applyEdits p.content edits) {} t0

/-! ## have2sorry -/

/-- All `have` nodes (tactic and term) inside a syntax tree, outermost first. -/
partial def haveNodes (stx : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  match stx with
  | .node _ k args =>
    let ks := k.toString
    let isHave := k == ``Parser.Term.have || ks.endsWith "tacticHave_" || ks.endsWith "tacticHave__" ||
      ks.endsWith "Tactic.tacticHave" || ks == "Lean.Parser.Tactic.have"
    let acc := if isHave then acc.push stx else acc
    args.foldl (fun acc a => haveNodes a acc) acc
  | _ => acc

/-- Inside a `have`, the declaration node (`letIdDecl`, `letPatDecl`, `haveIdDecl`, …): the first
descendant whose arguments contain a `:=` atom or a `matchAlts` node. -/
partial def haveDeclNode? (stx : Syntax) : Option Syntax :=
  match stx with
  | .node _ _ args =>
    if args.any (fun a => a.isAtom && a.getAtomVal == ":=") || args.any (·.isOfKind ``Parser.Term.matchAlts) then
      some stx
    else
      args.findSome? haveDeclNode?
  | _ => none

/-- Does the have declaration node state a type (`optType` / `typeSpec` present)? -/
def haveHasType (declNode : Syntax) : Bool :=
  declNode.getArgs.any fun a =>
    a.isOfKind ``Parser.Term.typeSpec || (a.isOfKind ``Parser.Term.optType && a.getNumArgs > 0 && a[0].getNumArgs > 0) ||
    (a.getKind == nullKind && a.getNumArgs > 0 && a[0].isOfKind ``Parser.Term.typeSpec)

/-- Replace the body of one `have` by `sorry`: the edit from after `:=` to the end of the
declaration node, or over the match alternatives. When the have has no type ascription, the type is
read from the info trees and inserted. -/
def haveSorryEdit (src : String) (cmd : CmdInfo) (haveStx : Syntax) (ppOpts : Options) : IO (Option Edit × Option String) := do
  let some declNode := haveDeclNode? haveStx | return (none, some "have without a body")
  let args := declNode.getArgs
  let some declEnd := declNode.getTailPos? | return (none, none)
  -- `have h : T := body` or `have h := body`
  if let some i := args.findIdx? (fun a => a.isAtom && a.getAtomVal == ":=") then
    let assign := args[i]!
    let some assignEnd := assign.getTailPos? | return (none, none)
    let some assignStart := assign.getPos? | return (none, none)
    if haveHasType declNode then
      return (some { start := assignEnd.idx, stop := declEnd.idx, text := " sorry" }, none)
    -- No type written: recover it from the elaborated body.
    let body := args[i + 1]!
    let bodyInfo? := (termInfos cmd).find? fun (_, ti) => ti.stx.getPos? == body.getPos? && ti.stx.getTailPos? == body.getTailPos?
    match bodyInfo? with
    | some (ctx, ti) =>
      let ty ← ctx.runMetaM ti.lctx do
        let ty ← inferType ti.expr
        let ty ← instantiateMVars ty
        return (← withOptions (fun o => mergeOptions o ppOpts) (ppExpr ty)).pretty
      return (some { start := assignStart.idx, stop := declEnd.idx, text := s!": {ty} := sorry" }, none)
    | none =>
      let pos := (FileMap.ofString src).toPosition (haveStx.getPos?.getD 0)
      return (none, some s!"have at line {pos.line} has no type ascription and its type could not be recovered; left unchanged")
  -- `have h : T | pat => …`
  if let some alts := args.find? (·.isOfKind ``Parser.Term.matchAlts) then
    let some b := alts.getPos? | return (none, none)
    return (some { start := b.idx, stop := declEnd.idx, text := ":= sorry" }, none)
  return (none, none)

def have2sorry : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let ta ← TransformArgs.parse args
  let cfg := ta.common.toConfig cancelTk?
  let p ← runProcess base cfg ta.content ta.common.timeoutSeconds
  let decls ← tryIO (collectDecls p)
  let chosen ← selectedDecls base cfg ta.content ta.sel p decls
  let mut edits : Array Edit := #[]
  let mut tool : Msgs := {}
  for d in chosen do
    let some body := d.syn.body? | continue
    for h in haveNodes body do
      let (edit?, warn?) ← tryIO (haveSorryEdit p.content d.cmd h ta.common.ppOptions)
      if let some e := edit? then edits := edits.push e
      if let some w := warn? then tool := tool.warning w
  transformResponse base ta cancelTk? p (applyEdits p.content edits) tool t0

/-! ## rename -/

/-- Identifier occurrences that refer to global constants: `(start, stop, written name, constant)`,
from the info trees (term infos on identifiers) and the `declId`s of the declarations. -/
def constantReferences (p : Processed) (decls : Array Decl) : Array (RawPos × RawPos × Name × Name) := Id.run do
  let mut out : Array (RawPos × RawPos × Name × Name) := #[]
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for cmd in p.cmds do
    for (_, ti) in termInfos cmd do
      if ti.stx.isIdent && !ti.isBinder then
        if let .const c _ := ti.expr.getAppFn then
          if c == ``sorryAx then continue
          let (some b, some e) := (ti.stx.getPos?, ti.stx.getTailPos?) | continue
          let written := ti.stx.getId.eraseMacroScopes
          -- `foo.symm` elaborates through `Eq.symm`; only keep infos where the written name
          -- actually refers to the constant (its suffix matches the constant's components).
          if !(nameEndsWith (userFacingName c) written || nameEndsWith written (userFacingName c) ||
               written.components.take 1 == (userFacingName c).components.drop ((userFacingName c).getNumParts - 1)) then
            continue
          if seen.contains (b.idx, e.idx) then continue
          seen := seen.insert (b.idx, e.idx)
          out := out.push (b, e, written, c)
  for d in decls do
    let some n := d.name? | continue
    let some declId := d.syn.declId? | continue
    let id := declId[0]
    let (some b, some e) := (id.getPos?, id.getTailPos?) | continue
    if seen.contains (b.idx, e.idx) then continue
    seen := seen.insert (b.idx, e.idx)
    out := out.push (b, e, id.getId.eraseMacroScopes, userFacingName n)
  return out

/-- How an identifier written as `written` (referring to constant `c`) should read once the
constant is called `c'`: the visible suffix is swapped, the field components are kept. -/
def rewrittenIdent (written c c' : Name) : String := Id.run do
  let w := written.components
  let cs := c.components
  let cs' := c'.components
  -- Largest k such that the first k components of `written` are the last k of `c`.
  let mut k := 0
  for i in [1 : min w.length cs.length + 1] do
    if (w.take i) == (cs.drop (cs.length - i)) then k := i
  if k == 0 then return c'.toString
  let fields := w.drop k
  let prefixSame := (cs.take (cs.length - k)) == (cs'.take (cs'.length - k)) && cs'.length ≥ k
  let head := if prefixSame then cs'.drop (cs'.length - k) else cs'
  let name := (head ++ fields).foldl (fun (acc : Name) comp => acc ++ comp) Name.anonymous
  return name.toString

/-- The identifier `written` (referring to constant `c`) spelled with the constant's full name,
keeping any field components. -/
def expandedIdent (written c : Name) : String := Id.run do
  let w := written.components
  let cs := c.components
  let mut k := 0
  for i in [1 : min w.length cs.length + 1] do
    if (w.take i) == (cs.drop (cs.length - i)) then k := i
  if k == 0 then return written.toString
  let fields := w.drop k
  return ((cs ++ fields).foldl (fun (acc : Name) comp => acc ++ comp) Name.anonymous).toString

/-- The new name of a constant under a renaming map (prefix-aware: renaming `enum` also renames
`enum.caseA`). -/
def renamedConst (mapping : Array (Name × Name)) (c : Name) : Option Name := Id.run do
  -- Longest matching prefix wins.
  let mut best : Option (Name × Name) := none
  for (old, new) in mapping do
    if old == c || old.isPrefixOf c then
      match best with
      | some (b, _) => if b.getNumParts < old.getNumParts then best := some (old, new)
      | none => best := some (old, new)
  match best with
  | some (old, new) => some (c.replacePrefix old new)
  | none => none

/-- If `c` ends with the components of `old` (`Foo.bar` for `bar`), the name with that suffix
replaced by `new`. -/
def renameSuffix (c old new : Name) : Option Name :=
  if old.isPrefixOf c || !nameEndsWith c old then none
  else
    let keep := c.components.take (c.getNumParts - old.getNumParts)
    let prefix_ := keep.foldl (fun (acc : Name) comp => acc ++ comp) Name.anonymous
    some (prefix_ ++ new)

def rename : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let ta ← TransformArgs.parse args
  let some pairs ← Args.strMap? args "declarations" | Args.invalid "declarations" "Dict[String, String]"
  let mapping := pairs.map fun (o, n) => (o.toName, n.toName)
  let cfg := ta.common.toConfig cancelTk?
  let p ← runProcess base cfg ta.content ta.common.timeoutSeconds
  let decls ← tryIO (collectDecls p)
  let mut tool : Msgs := {}
  -- Every old name must name a declaration of the file.
  let declared := decls.filterMap (·.name?) |>.map userFacingName
  for (old, _) in mapping do
    if !declared.any (fun d => d == old || old.isPrefixOf d || nameEndsWith d old) then
      tool := tool.error s!"Declaration '{old}' not found"
  let mut edits : Array Edit := #[]
  for (b, e, written, c) in constantReferences p decls do
    let c := userFacingName c
    -- Unqualified old names (`bar` for `Foo.bar`) are resolved against the file's declarations.
    let c? := match renamedConst mapping c with
      | some c' => some c'
      | none => mapping.findSome? fun (old, new) => renameSuffix c old new
    let some c' := c? | continue
    let text := rewrittenIdent written c c'
    edits := edits.push { start := b.idx, stop := e.idx, text }
  transformResponse base ta cancelTk? p (applyEdits p.content edits) tool t0

/-! ## normalize -/

/-- The scoped syntax kinds (`scoped notation` / `scoped infix` …) declared in namespaces the file
can `open`. -/
def scopedSyntaxKinds (env : Environment) : Std.HashSet Name := Id.run do
  let st := Parser.parserExtension.ext.getState env
  let mut out : Std.HashSet Name := {}
  for (_, entries) in st.scopedEntries.map.toList do
    for entry in entries do
      match entry with
      | .parser _ declName .. => out := out.insert declName
      | _ => pure ()
  return out

/-- Term nodes of a scoped notation kind inside `stx`, outermost first. -/
partial def scopedNotationNodes (kinds : Std.HashSet Name) (stx : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  match stx with
  | .node _ k args =>
    if kinds.contains k then acc.push stx
    else args.foldl (fun acc a => scopedNotationNodes kinds a acc) acc
  | _ => acc

structure NormalizeStats where
  counts : Array (String × Nat) := #[]

def NormalizeStats.bump (s : NormalizeStats) (k : String) (n : Nat := 1) : NormalizeStats :=
  if n == 0 then s else
  match s.counts.findIdx? (·.1 == k) with
  | some i => { counts := s.counts.modify i fun (k, m) => (k, m + n) }
  | none => { counts := s.counts.push (k, n) }

/-- Text of a command plus the newline that follows it, for deletions. -/
def commandSpan (src : String) (cmd : Syntax) : Option (Nat × Nat) := do
  let b ← cmd.getPos?
  let e ← cmd.getTailPos?
  let mut stop := e.idx
  if byteAt? src stop == some 10 then stop := stop + 1
  return (b.idx, stop)

/-- One normalization pass over a processed file. Returns the edits and how many changes were made. -/
def normalizePass (p : Processed) (decls : Array Decl) (pass : String) (ppOpts : Options) :
    IO (Array Edit × Nat × Array String) := do
  let src := p.content
  let mut edits : Array Edit := #[]
  let mut warnings : Array String := #[]
  let mut count := 0
  match pass with
  | "remove_sections" =>
    let mut sawNoncomputable := false
    for cmd in p.cmds do
      let k := cmd.stx.getKind
      if k == ``Parser.Command.namespace || k == ``Parser.Command.section || k == ``Parser.Command.end ||
         k.toString.endsWith "noncomputableSection" then
        if k.toString.endsWith "noncomputableSection" then sawNoncomputable := true
        if let some (b, e) := commandSpan src cmd.stx then
          edits := edits.push { start := b, stop := e, text := "" }
          count := count + 1
    -- Fully qualify declaration names so they keep meaning the same constants.
    for d in decls do
      let some declId := d.syn.declId? | continue
      let some n := d.name? | continue
      if d.cmd.currNamespace.isAnonymous then continue
      let id := declId[0]
      let (some b, some e) := (id.getPos?, id.getTailPos?) | continue
      let full := userFacingName n
      if id.getId != full then
        edits := edits.push { start := b.idx, stop := e.idx, text := full.toString }
    if sawNoncomputable then
      edits := edits.push { start := p.bodyPos.idx, stop := p.bodyPos.idx, text := "\nnoncomputable section\n" }
  | "remove_opens" =>
    for cmd in p.cmds do
      if cmd.stx.getKind == ``Parser.Command.open then
        if let some (b, e) := commandSpan src cmd.stx then
          edits := edits.push { start := b, stop := e, text := "" }
          count := count + 1
      else if cmd.stx.isOfKind ``Parser.Command.in then
        -- `open A in open B in cmd` → `cmd`
        let mut node := cmd.stx
        let mut inner := node
        let mut changed := false
        while inner.isOfKind ``Parser.Command.in do
          if inner[0].getKind == ``Parser.Command.open then
            inner := inner[2]
            changed := true
          else
            if changed then break
            inner := inner[2]
        if changed then
          let (some b, some ie) := (node.getPos?, inner.getPos?) | continue
          edits := edits.push { start := b.idx, stop := ie.idx, text := "" }
          count := count + 1
        else if (innerCommand cmd.stx).getKind == ``Parser.Command.open then
          warnings := warnings.push s!"an `open` behind another `in` command was left unchanged (line {(p.inputCtx.fileMap.toPosition cmd.startPos).line})"
  | "expand_decl_names" =>
    for (b, e, written, c) in constantReferences p #[] do
      let full := userFacingName c
      if c.isInternal || full.toString.startsWith "_" then continue
      let text := expandedIdent written full
      if text != written.toString && sliceStr src b e == written.toString then
        edits := edits.push { start := b.idx, stop := e.idx, text }
        count := count + 1
  | "expand_scoped_notations" =>
    let kinds := scopedSyntaxKinds p.state.env
    for cmd in p.cmds do
      let infos := termInfos cmd
      for node in scopedNotationNodes kinds cmd.stx do
        let (some b, some e) := (node.getPos?, node.getTailPos?) | continue
        let some (ctx, ti) := infos.find? (fun (_, ti) => ti.stx.getPos? == some b && ti.stx.getTailPos? == some e) | continue
        let text ← ctx.runMetaM ti.lctx do
          let opts := (mergeOptions ctx.options ppOpts).setBool `pp.notation false |>.setBool `pp.fullNames true
          return (← withOptions (fun _ => opts) (ppExpr ti.expr)).pretty
        -- Already parenthesized in the source? Then no extra parentheses.
        let mut i := b.idx
        while i > 0 && byteAt? src (i - 1) == some 32 do i := i - 1
        let mut j := e.idx
        while byteAt? src j == some 32 do j := j + 1
        let wrapped := i > 0 && byteAt? src (i - 1) == some 40 && byteAt? src j == some 41
        edits := edits.push { start := b.idx, stop := e.idx, text := if wrapped then text else s!"({text})" }
        count := count + 1
  | "remove_duplicates" =>
    let mut seen : Std.HashSet String := {}
    for cmd in p.cmds do
      if cmd.stx.getKind == ``Parser.Command.declaration || !isScopingCommand cmd.stx then continue
      let text := trim (stxText src cmd.stx)
      if seen.contains text then
        if let some (b, e) := commandSpan src cmd.stx then
          edits := edits.push { start := b, stop := e, text := "" }
          count := count + 1
      else seen := seen.insert text
  | "split_open_in_commands" =>
    for cmd in p.cmds do
      if cmd.stx.isOfKind ``Parser.Command.in && cmd.stx[0].getKind == ``Parser.Command.open then
        -- `open X in` → `open X\n`: replace ` in` and the following whitespace by a newline.
        let (some b, some ie) := (cmd.stx[0].getTailPos?, cmd.stx[2].getPos?) | continue
        edits := edits.push { start := b.idx, stop := ie.idx, text := "\n" }
        count := count + 1
  | "normalize_module_comments" =>
    for cmd in p.cmds do
      if cmd.stx.getKind == ``Parser.Command.moduleDoc then
        let some b := cmd.stx.getPos? | continue
        if byteSlice src b.idx (b.idx + 3) == "/-!" then
          edits := edits.push { start := b.idx, stop := b.idx + 3, text := "/-" }
          count := count + 1
  | "normalize_doc_comments" =>
    let rec docComments (stx : Syntax) (acc : Array Syntax) : Array Syntax :=
      match stx with
      | .node _ k args =>
        if k == ``Parser.Command.docComment then acc.push stx
        else args.foldl (fun acc a => docComments a acc) acc
      | _ => acc
    for cmd in p.cmds do
      for dc in docComments cmd.stx #[] do
        let some b := dc.getPos? | continue
        if byteSlice src b.idx (b.idx + 3) == "/--" then
          edits := edits.push { start := b.idx, stop := b.idx + 3, text := "/-" }
          count := count + 1
  | other => warnings := warnings.push s!"unknown normalization '{other}'"
  return (edits, count, warnings)

/-- All normalizations, in the order they are applied: names and notations are expanded while the
`open`s and namespaces they rely on are still present. -/
def normalizations : Array String := #[
  "expand_decl_names", "expand_scoped_notations", "remove_sections", "remove_opens",
  "remove_duplicates", "split_open_in_commands", "normalize_module_comments", "normalize_doc_comments"]

/-- Collapse runs of blank lines left by deleted commands. -/
partial def collapseBlankLines (s : String) : String :=
  let s' := s.replace "\n\n\n" "\n\n"
  if s' == s then s else collapseBlankLines s'

def normalize : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let content ← Args.str args "content"
  let common ← CommonArgs.parse args
  let passes := (← Args.strList? args "normalizations").getD #["remove_sections", "remove_duplicates", "split_open_in_commands"]
  let failsafe ← Args.bool args "failsafe" true
  for pass in passes do
    if !normalizations.contains pass then
      userError s!"invalid args: normalizations: unknown normalization '{pass}'"
  let cfg := common.toConfig cancelTk?
  let mut tool : Msgs := {}
  if passes.contains "remove_opens" && !(passes.contains "expand_decl_names" && passes.contains "expand_scoped_notations") then
    tool := tool.warning "remove_opens changes how names and notations resolve; combine it with expand_decl_names and expand_scoped_notations"
  let p0 ← runProcess base cfg content common.timeoutSeconds
  let originalErrors := (p0.allMessages.filter (·.severity == .error)).size
  let mut stats : NormalizeStats := {}
  let mut current := p0
  -- Passes run in a fixed order, each on a fresh elaboration of the previous output.
  for pass in normalizations do
    if !passes.contains pass then continue
    let decls ← tryIO (collectDecls current)
    let (edits, count, warnings) ← tryIO (normalizePass current decls pass common.ppOptions)
    for w in warnings do tool := tool.warning w
    if edits.isEmpty then continue
    stats := stats.bump pass count
    let next := applyEdits current.content edits
    current ← runProcess base cfg next common.timeoutSeconds
  let mut result := current
  if failsafe then
    let errorsNow := (current.allMessages.filter (·.severity == .error)).size
    if errorsNow > originalErrors then
      tool := tool.warning "normalization introduced errors; the original content is returned (failsafe=true)"
      result := p0
      stats := {}
  let lean ← tryIO result.leanMessages
  if p0.headerSubstituted then
    tool := tool.info "The imports did not match the environment's default header; the default header was substituted (ignore_imports=true)"
  let t1 ← tryIO nowMs
  let content := collapseBlankLines result.content
  let content := if content.endsWith "\n" then content else content ++ "\n"
  return Json.mkObj [
    ("lean_messages", toJson lean), ("tool_messages", toJson tool), ("content", Json.str content),
    ("timings", Json.mkObj [("parse_ms", p0.elabMs), ("total_ms", t1 - t0)]),
    ("normalize_stats", Json.mkObj (stats.counts.map fun (k, n) => (k, Json.num n)).toList)]

end EurekaEngine
