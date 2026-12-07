/-
Eureka Engine: `merge`.

Combines Lean files, preserving the source scopes of selected declarations and
ordering their command groups by dependency.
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

/-- A declaration as seen during the merge. -/
structure MergeDecl where
  doc : Nat
  name : Name
  kind : String
  isTheorem : Bool
  type : Expr
  value? : Option Expr
  env : Environment
  /-- Source text of the whole command. -/
  text : String
  /-- Complete: no errors, no sorry. -/
  clean : Bool
  /-- Local constants (of its own document) the declaration depends on. -/
  deps : Array Name
  /-- Alternative texts that were merged into this one. -/
  alts : Array String := #[]
  /-- Position in its document, for stable ordering. -/
  pos : Nat
  /-- A mutual block is emitted as one command, including all its members. -/
  mutualBlock : Bool := false

/-- Are the two statements the same? Compared in `envA` when every constant exists there. -/
def sameType (useDefEq : Bool) (a b : MergeDecl) : Bool :=
  if a.type == b.type then true
  else if !useDefEq then false
  else
    let consts := b.type.getUsedConstants
    if consts.all (a.env.contains ·) && !a.type.hasLooseBVars && !b.type.hasLooseBVars then
      kernelIsDefEq a.env {} a.type b.type
    else false

/-- Same value too (definitions are implementation-specific). -/
def sameValue (useDefEq : Bool) (a b : MergeDecl) : Bool :=
  match a.value?, b.value? with
  | some va, some vb =>
    if va == vb then true
    else if !useDefEq then false
    else
      let consts := vb.getUsedConstants
      if consts.all (a.env.contains ·) && !va.hasLooseBVars && !vb.hasLooseBVars then
        kernelIsDefEq a.env {} va vb
      else false
  | none, none => true
  | _, _ => false

/-- Compare the meanings that names will have in the merged document. -/
private def renamedExpr (mapping : Array (Name × Name)) (e : Expr) : Expr :=
  if mapping.isEmpty then e else e.replace fun part => do
    let .const n levels := part | none
    let target ← renamedConst mapping (userFacingName n)
    return mkConst target levels

private def compatibleDecls (useDefEq : Bool) (a b : MergeDecl) : Bool :=
  a.kind == b.kind && sameType useDefEq a b && (b.isTheorem || sameValue useDefEq a b)

/-- Declarations of a processed document with the data the merge needs. -/
def mergeDecls (doc : Nat) (p : Processed) : IO (Array MergeDecl) := do
  let decls ← collectDecls p
  let fm := p.inputCtx.fileMap
  let mut out := #[]
  for d in decls do
    let some n := d.name? | continue
    if d.syn.kind == "example" || d.syn.kind == "unknown" then continue
    let some ci := d.env.find? n | continue
    -- Complete on its own: no error inside it and no sorry in its own proof.
    let hasError := d.cmd.messages.any fun m => m.severity == .error && d.syn.containsPos (fm.ofPosition m.pos)
    let clean := !hasError && !constUsesSorry d.env n d.cmd.newConsts
    let locals (e : Expr) := e.getUsedConstants.filter fun c => isLocalConstant d.env c && c != n
    let deps := (locals ci.type ++ ((constValue? ci).map locals).getD #[]).map userFacingName
    out := out.push {
      doc, name := d.userName, kind := d.syn.kind, isTheorem := d.syn.isTheorem
      type := ci.type, value? := constValue? ci, env := d.env
      text := stxText p.content d.cmd.stx, clean, deps, pos := d.cmd.startPos.idx
      mutualBlock := (innerCommand d.cmd.stx).isOfKind ``Parser.Command.mutual }
  return out

/-- Source edits to constant references and declaration names in the original environment. -/
private def renameEdits (p : Processed) (mapping : Array (Name × Name)) : IO (Array Edit) := do
  if mapping.isEmpty then return #[]
  constantRenameEdits p (← collectDecls p) mapping

/-- Apply a renaming map to a document (constant references and declaration names). -/
def renameDocument (p : Processed) (mapping : Array (Name × Name)) : IO String := do
  return applyEdits p.content (← renameEdits p mapping)

private def renamedText (text : String) (start : Nat) (edits : Array Edit) : String := Id.run do
  if edits.isEmpty then return text
  let stop := start + text.utf8ByteSize
  let localEdits := edits.filterMap fun edit =>
    if start ≤ edit.start && edit.stop ≤ stop then
      some {edit with start := edit.start - start, stop := edit.stop - start}
    else none
  return applyEdits text localEdits

/-- Source scope and the replayable settings in force at a particular command. -/
private structure MergeScope where
  doc : Nat
  pos : Nat
  depth : Nat
  opening : String
  closing : String
  setup : Array String := #[]
  needs : Array Name := #[]
deriving Inhabited, BEq

private structure MergeUnit where
  scopes : Array MergeScope := #[]
  text : String := ""
  provides : Array Name := #[]
  needs : Array Name := #[]
  cycle : Bool := false
deriving Inhabited

/-- Prefer source order. When a command needs a later winner, emit only that
winner and its dependencies before resuming the source stream. -/
private structure MergeOrder where
  visiting : Std.HashSet Nat := {}
  emitted : Std.HashSet Nat := {}
  ordered : Array MergeUnit := #[]
  cycle : Bool := false
deriving Inhabited

private partial def emitMergeUnit (units : Array MergeUnit) (providers : Std.HashMap Name Nat)
    (index : Nat) : StateM MergeOrder Unit := do
  if (← get).emitted.contains index then return
  if (← get).visiting.contains index then
    modify fun s => {s with cycle := true}
    return
  let u := units[index]!
  modify fun s => {s with visiting := s.visiting.insert index}
  for n in u.needs do
    if let some parent := providers[n]? then
      if parent != index then emitMergeUnit units providers parent
  modify fun s => {s with
    visiting := s.visiting.erase index, emitted := s.emitted.insert index
    ordered := s.ordered.push u, cycle := s.cycle || u.cycle}

private def orderMergeUnits (units : Array MergeUnit) : MergeOrder := Id.run do
  let mut providers : Std.HashMap Name Nat := {}
  for i in [:units.size] do
    for n in units[i]!.provides do providers := providers.insert n i
  return ((List.range units.size).forM (emitMergeUnit units providers)).run {} |>.2

private def combineMergeUnits (scopes : Array MergeScope) (pieces : Array MergeUnit) : MergeUnit :=
  let result := orderMergeUnits pieces
  { scopes, text := "\n\n".intercalate (result.ordered.map (·.text)).toList
    provides := pieces.flatMap (·.provides), needs := pieces.flatMap (·.needs), cycle := result.cycle }

private def isScopeSetting (cmd : Syntax) : Bool :=
  [``Parser.Command.open, ``Parser.Command.variable, ``Parser.Command.universe, ``Parser.Command.set_option,
   ``Parser.Command.include, ``Parser.Command.omit].contains cmd.getKind

/-- A new source scope can be reopened if dependency ordering moves a command.
Lean expands a dotted namespace or section into one frame per name component. -/
private def pushMergeScopes (scopes : Array MergeScope) (doc : Nat) (cmd : CmdInfo) (text : String) : Array MergeScope := Id.run do
  let mut out := scopes
  let headers := cmd.openedScopeHeaders
  for i in [:headers.size] do
    let h := headers[i]!
    let label := (Name.mkSimple h).toString
    let opening := if headers.size == 1 then text else
      -- The name is the final token of a section or namespace command.
      let start := (cmd.stx.getArgs.reverse.findSome? fun arg =>
        if let some ident := arg.find? (·.isIdent) then ident.getPos? else none)
      let prefixText := (start.map fun pos => byteSlice text 0 (pos.idx - cmd.startPos.idx)).getD "namespace "
      prefixText ++ label
    let depth := cmd.scopeDepthAfter - headers.size + i + 1
    out := out.push { doc, pos := cmd.startPos.idx, depth, opening, closing := if h.isEmpty then "end" else "end " ++ label }
  return out

private def mergeUnits (doc : Nat) (p : Processed) (originals winners : Array MergeDecl)
    (mapping : Array (Name × Name)) (edits : Array Edit) (includeAlts : Bool) : Array MergeUnit := Id.run do
  let mapped := fun n => (renamedConst mapping n).getD n
  let positions := originals.foldl (fun (s : Std.HashSet Nat) d => s.insert d.pos) {}
  let mut chosenAt : Std.HashMap Nat (Array MergeDecl) := {}
  for d in winners do
    if d.doc == doc then chosenAt := chosenAt.insert d.pos ((chosenAt.getD d.pos #[]).push d)
  let mut units := #[]
  let mut scopes : Array MergeScope := #[]
  let root : MergeScope := { doc, pos := 0, depth := 0, opening := "section", closing := "end" }
  let mut depth := 0
  -- Commands such as local notation and attributes have effects that cannot
  -- safely be replayed. Keep their remaining source scope together.
  let mut opaqueDepth : Option Nat := none
  let mut pieces : Array MergeUnit := #[]
  let mut group : MergeUnit := {}
  for cmd in p.cmds do
    if Parser.isTerminalCommand cmd.stx then continue
    let before := depth
    depth := cmd.scopeDepthAfter
    if opaqueDepth.any (depth < ·) then
      units := units.push (combineMergeUnits scopes pieces)
      pieces := #[]
      opaqueDepth := none
    let pos := cmd.startPos.idx
    let chosen := chosenAt.getD pos #[]
    if positions.contains pos && chosen.isEmpty then continue
    let mut text := renamedText (stxText p.content cmd.stx) pos edits
    if text.isEmpty then continue
    let mut needs := chosen.flatMap (·.deps)
    if chosen.isEmpty then
      needs := (termInfos cmd).flatMap fun (_, ti) => ti.expr.getUsedConstants.map fun n => mapped (userFacingName n)
    if opaqueDepth.isNone then
      if !cmd.openedScopeHeaders.isEmpty then
        scopes := pushMergeScopes scopes doc cmd text
        -- Even an empty namespace can be opened by a later document.
        units := units.push {scopes}
        continue
      if depth < before then
        scopes := scopes.filter (·.depth ≤ depth)
        continue
      if isScopeSetting cmd.stx then
        if scopes.isEmpty then scopes := #[root]
        scopes := scopes.modify (scopes.size - 1) fun f => {f with setup := f.setup.push text, needs := f.needs ++ needs}
        units := units.push {scopes, needs := scopes.flatMap (·.needs)}
        continue
      if isScopingCommand cmd.stx || chosen.any (·.kind == "instance") then
        if scopes.isEmpty then scopes := #[root]
        opaqueDepth := some depth
    for d in chosen do
      if includeAlts || !d.clean then
        for alt in d.alts do
          let label := if d.clean then "alternative" else "unsuccessful attempt"
          text := text ++ s!"\n\n/-\n-- {label}\n{alt}\n-/"
    let provided := chosen.map (·.name)
    let scopedNeeds := scopes.flatMap (·.needs)
    if opaqueDepth.isSome then
      group := {
        provides := group.provides ++ provided, needs := group.needs ++ needs ++ scopedNeeds
        text := if group.text.isEmpty then text else group.text ++ "\n\n" ++ text}
      if opaqueDepth == some depth then
        pieces := pieces.push group
        group := {}
    else
      units := units.push {scopes, text, provides := provided, needs := needs ++ scopedNeeds}
  if !group.text.isEmpty then pieces := pieces.push group
  if !pieces.isEmpty then units := units.push (combineMergeUnits scopes pieces)
  return units

/-- Keep common scope frames open. When execution returns to a source frame,
restore its original options, variables and open declarations. -/
private def renderMergeUnits (units : Array MergeUnit) (header : String) : String := Id.run do
  let mut parts := #[header]
  let mut active : Array MergeScope := #[]
  for u in units.push {} do
    let mut keep := 0
    while keep < min active.size u.scopes.size && active[keep]! == u.scopes[keep]! do keep := keep + 1
    let old := active[keep]?
    let next := u.scopes[keep]?
    let extendsSetup := match old, next with
      | some a, some b => a.doc == b.doc && a.pos == b.pos && a.depth == b.depth &&
        a.setup == b.setup.extract 0 a.setup.size
      | _, _ => false
    let shared := if extendsSetup then keep + 1 else keep
    for f in (active.extract shared active.size).reverse do parts := parts.push f.closing
    if extendsSetup then
      let a := active[keep]!
      let b := u.scopes[keep]!
      parts := parts ++ b.setup.extract a.setup.size b.setup.size
    for f in u.scopes.extract shared u.scopes.size do
      parts := (parts.push f.opening) ++ f.setup
    if !u.text.isEmpty then parts := parts.push u.text
    active := u.scopes
  return "\n\n".intercalate parts.toList ++ "\n"

def merge : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let some documents ← Args.strList? args "documents" | Args.invalid "documents" "List[String]"
  if documents.isEmpty then userError "invalid args: documents: at least one document is required"
  let common ← CommonArgs.parse args
  let useDefEq ← Args.bool args "use_def_eq" true
  let includeAlts ← Args.bool args "include_alts_as_comments" false
  let reparse ← Args.bool args "reparse" true
  let cfg := common.toConfig cancelTk?
  let mut tool : Msgs := {}
  -- Reserve the original public names before assigning names to conflicts.
  let mut processed : Array Processed := #[]
  let mut originals : Array (Array MergeDecl) := #[]
  let mut usedNames : Std.HashSet Name := {}
  for doc in documents do
    let p ← runProcess base cfg doc common.timeoutSeconds
    let ds ← tryIO (mergeDecls processed.size p)
    for d in ds do usedNames := usedNames.insert d.name
    originals := originals.push ds
    processed := processed.push p
  let mut seen : Array MergeDecl := #[]
  let mut docMaps : Array (Array (Name × Name)) := #[]
  let mut repeatedBlocks : Std.HashSet (Nat × Nat) := {}
  for i in [:originals.size] do
    let some ds := originals[i]? | continue
    let mut mapping : Array (Name × Name) := #[]
    for d in ds do
      if repeatedBlocks.contains (i, d.pos) then continue
      let d := { d with type := renamedExpr mapping d.type, value? := d.value?.map (renamedExpr mapping) }
      let sameName := seen.filter (·.name == d.name)
      if d.mutualBlock then
        if let some prev := sameName.find? (fun s => s.mutualBlock && s.doc != i && s.text == d.text) then
          let members := ds.filter (·.pos == d.pos)
          let previous := seen.filter fun s => s.doc == prev.doc && s.pos == prev.pos
          if members.size == previous.size && members.all (fun member =>
              previous.any fun s => s.name == member.name && (s.clean || !member.clean) &&
                compatibleDecls useDefEq s {member with type := renamedExpr mapping member.type, value? := member.value?.map (renamedExpr mapping)}) then
            repeatedBlocks := repeatedBlocks.insert (i, d.pos)
            continue
      if !sameName.isEmpty then
        let compatible := sameName.any fun s =>
          (if d.mutualBlock then !s.mutualBlock && (!s.clean || d.clean) else !s.mutualBlock || s.clean) &&
          compatibleDecls useDefEq s d
        if !compatible then
          -- Conflict: give this document's declaration a fresh name.
          let mut k := 1
          let mut fresh := d.name.appendAfter s!"_{k}"
          while usedNames.contains fresh do
            k := k + 1
            fresh := d.name.appendAfter s!"_{k}"
          usedNames := usedNames.insert fresh
          mapping := mapping.push (d.name, fresh)
          tool := tool.info s!"renaming `{d.name}` -> `{fresh}` (document {i + 1})"
          seen := seen.push { d with name := fresh }
        else
          seen := seen.push d
      else
        -- Same statement under another name: alias to the first name.
        match seen.find? fun s => !d.mutualBlock && !s.mutualBlock && s.isTheorem && d.isTheorem && sameType useDefEq s d with
        | some s =>
          mapping := mapping.push (d.name, s.name)
          tool := tool.info s!"merging `{d.name}` into `{s.name}` (document {i + 1})"
          seen := seen.push { d with name := s.name }
        | none =>
          seen := seen.push d
    docMaps := docMaps.push mapping
  -- Read proof quality and dependencies from the originals. Aliases may give two
  -- declarations the same name before their alternatives have been combined.
  let mut merged : Array MergeDecl := #[]
  let mut docEdits : Array (Array Edit) := #[]
  for i in [:processed.size] do
    let some p := processed[i]? | continue
    let mapping := docMaps[i]?.getD #[]
    let mapped := fun n => (renamedConst mapping n).getD n
    let edits ← tryIO (renameEdits p mapping)
    docEdits := docEdits.push edits
    for d in originals[i]?.getD #[] do
      if repeatedBlocks.contains (i, d.pos) then continue
      let name := mapped d.name
      let deps := d.deps.map mapped
      let d := {d with
        name, deps, text := renamedText d.text d.pos edits
        clean := d.clean && !deps.contains name}
      match merged.findIdx? (·.name == d.name) with
      | some j =>
        match merged[j]? with
        | some m =>
          -- Prefer the complete proof; keep the other as an alternative.
          if d.mutualBlock || (!m.clean && d.clean) then
            merged := merged.set! j { d with alts := m.alts.push m.text ++ d.alts }
          else
            merged := merged.set! j { m with alts := m.alts.push d.text }
        | none => pure ()
      | none => merged := merged.push d
  let mut units := #[]
  for i in [:processed.size] do
    let some p := processed[i]? | continue
    units := units ++ mergeUnits i p (originals[i]?.getD #[]) merged (docMaps[i]?.getD #[])
      (docEdits[i]?.getD #[]) includeAlts
  let header := match processed[0]? with
    | some p0 => trim (byteSlice p0.content 0 p0.bodyPos.idx)
    | none => ""
  let header := if header.isEmpty then base.headerText else header
  let order := orderMergeUnits units
  if order.cycle then
    tool := tool.warning "Some command groups depend on one another. Check the merged file's Lean diagnostics."
  let out := renderMergeUnits order.ordered header
  let lean ← tryIO <|
    if reparse then do
      let p' ← process base cfg out
      p'.leanMessages
    else pure ({} : Msgs)
  let t1 ← tryIO nowMs
  let elabMs : Nat := processed.foldl (fun (n : Nat) p => n + p.elabMs) 0
  return Json.mkObj [
    ("lean_messages", toJson lean), ("tool_messages", toJson tool), ("content", Json.str out),
    ("timings", Json.mkObj [("parse_ms", elabMs), ("total_ms", t1 - t0)])]

end EurekaEngine
