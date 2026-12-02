/-
Eureka Engine: `merge`.

Combines several Lean files: non-declaration commands are gathered first (grouped per
file under a dashed separator), declarations are deduplicated by name and type
(preferring complete proofs), conflicting names are renamed to unique ones, and the
result is ordered by dependencies.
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
      text := stxText p.content d.cmd.stx, clean, deps, pos := d.cmd.startPos.idx }
  return out

/-- Apply a renaming map to a document (constant references and declaration names). -/
def renameDocument (p : Processed) (mapping : Array (Name × Name)) : IO String := do
  if mapping.isEmpty then return p.content
  let decls ← collectDecls p
  let mut edits : Array Edit := #[]
  for (b, e, written, c) in constantReferences p decls do
    let c := userFacingName c
    let some c' := renamedConst mapping c | continue
    edits := edits.push { start := b.idx, stop := e.idx, text := rewrittenIdent written c c' }
  return applyEdits p.content edits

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
  -- Phase 1: elaborate every document and decide renames and aliases, document by document.
  let mut processed : Array Processed := #[]
  for doc in documents do
    processed := processed.push (← runProcess base cfg doc common.timeoutSeconds)
  let mut seen : Array MergeDecl := #[]
  let mut docMaps : Array (Array (Name × Name)) := #[]
  let mut usedNames : Std.HashSet Name := {}
  for i in [:processed.size] do
    let some p := processed[i]? | continue
    let ds ← tryIO (mergeDecls i p)
    let mut mapping : Array (Name × Name) := #[]
    for d in ds do
      let sameName := seen.filter (·.name == d.name)
      if !sameName.isEmpty then
        let compatible := sameName.any fun s => sameType useDefEq s d && (d.isTheorem || sameValue useDefEq s d)
        if !compatible then
          -- Conflict: give this document's declaration a fresh name.
          let mut k := 1
          let mut fresh := Name.mkSimple s!"{d.name}_{k}"
          while usedNames.contains fresh do
            k := k + 1
            fresh := Name.mkSimple s!"{d.name}_{k}"
          usedNames := usedNames.insert fresh
          mapping := mapping.push (d.name, fresh)
          tool := tool.info s!"renaming `{d.name}` -> `{fresh}` (document {i + 1})"
          seen := seen.push { d with name := fresh }
        else
          seen := seen.push d
      else
        -- Same statement under another name: alias to the first name.
        match seen.find? fun s => s.isTheorem && d.isTheorem && sameType useDefEq s d with
        | some s =>
          mapping := mapping.push (d.name, s.name)
          tool := tool.info s!"merging `{d.name}` into `{s.name}` (document {i + 1})"
          seen := seen.push { d with name := s.name }
        | none =>
          usedNames := usedNames.insert d.name
          seen := seen.push d
    docMaps := docMaps.push mapping
  -- Phase 2: apply the renames and re-elaborate the renamed documents.
  let mut renamed : Array Processed := #[]
  for i in [:processed.size] do
    let some p := processed[i]? | continue
    let text ← tryIO (renameDocument p (docMaps[i]?.getD #[]))
    if text == p.content then renamed := renamed.push p
    else renamed := renamed.push (← runProcess base cfg text common.timeoutSeconds)
  -- Phase 3: collect declarations, merge same-name entries, gather other commands.
  let mut merged : Array MergeDecl := #[]
  let mut groups : Array (Array String) := #[]
  for i in [:renamed.size] do
    let some p := renamed[i]? | continue
    let mut group : Array String := #[]
    for cmd in p.cmds do
      if (declsInCommand cmd.index cmd.stx).isEmpty && !Parser.isTerminalCommand cmd.stx then
        let text := trim (stxText p.content cmd.stx)
        if !text.isEmpty then group := group.push text
    groups := groups.push group
    for d in ← tryIO (mergeDecls i p) do
      match merged.findIdx? (·.name == d.name) with
      | some j =>
        match merged[j]? with
        | some m =>
          -- Prefer the complete proof; keep the other as an alternative.
          if (!m.clean && d.clean) then
            merged := merged.set! j { d with alts := m.alts.push m.text ++ d.alts }
          else
            merged := merged.set! j { m with alts := m.alts.push d.text }
        | none => pure ()
      | none => merged := merged.push d
  -- Phase 4: dependency order (declarations referring to others come after them).
  let names := merged.map (·.name)
  let mut order : Array Nat := #[]
  let mut placed : Std.HashSet Name := {}
  let mut remaining := (List.range merged.size).toArray
  let mut guard := 0
  while !remaining.isEmpty && guard ≤ merged.size + 1 do
    guard := guard + 1
    let mut progressed := false
    let mut next : Array Nat := #[]
    for j in remaining do
      let some d := merged[j]? | continue
      let ready := d.deps.all fun dep => placed.contains dep || !names.contains dep
      if ready then
        order := order.push j
        placed := placed.insert d.name
        progressed := true
      else next := next.push j
    remaining := next
    if !progressed then
      -- A cycle (mutual recursion across files): emit the rest in document order.
      for j in remaining do order := order.push j
      remaining := #[]
  -- Assemble.
  let header := match renamed[0]? with
    | some p0 => trim (byteSlice p0.content 0 p0.bodyPos.idx)
    | none => ""
  let header := if header.isEmpty then base.headerText else header
  let mut parts : Array String := #[header]
  for group in groups do
    if !group.isEmpty then
      parts := parts.push ("----------------------\n" ++ "\n".intercalate group.toList)
  for j in order do
    let some d := merged[j]? | continue
    parts := parts.push d.text
    let showAlts := includeAlts || !d.clean
    if showAlts then
      for alt in d.alts do
        let label := if d.clean then "alternative" else "unsuccessful attempt"
        parts := parts.push s!"/-\n-- {label}\n{alt}\n-/"
  let out := "\n\n".intercalate parts.toList ++ "\n"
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
