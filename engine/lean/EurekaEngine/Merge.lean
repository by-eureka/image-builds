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
import EurekaEngine.ElaboratedDecls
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
  levelParams : List Name := []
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
  generated : Bool := false
  syntax? : Option SynDecl := none
  privateDecl : Bool := false
  protectedDecl : Bool := false

/-- Compare expressions after aligning the declaration's universe binders by position. -/
private def sameExpr (useDefEq : Bool) (a b : MergeDecl) (lhs rhs : Expr) : Bool :=
  if a.levelParams.length != b.levelParams.length then false
  else
    let rhs := if a.levelParams == b.levelParams then rhs
      else rhs.instantiateLevelParams b.levelParams (a.levelParams.map Level.param)
    lhs == rhs || (useDefEq && rhs.getUsedConstants.all (a.env.contains ·) &&
      !lhs.hasLooseBVars && !rhs.hasLooseBVars && kernelIsDefEq a.env {} lhs rhs)

/-- Are the two statements the same? Compared in `envA` when every constant exists there. -/
def sameType (useDefEq : Bool) (a b : MergeDecl) : Bool :=
  sameExpr useDefEq a b a.type b.type

/-- Same value too (definitions are implementation-specific). -/
def sameValue (useDefEq : Bool) (a b : MergeDecl) : Bool :=
  match a.value?, b.value? with
  | some va, some vb => sameExpr useDefEq a b va vb
  | none, none => a.levelParams.length == b.levelParams.length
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
  let decls ← collectElaboratedDecls p
  let fm := p.inputCtx.fileMap
  let mut out := #[]
  for d in decls do
    let some n := d.name? | continue
    -- Hygienic names are fresh in each replayed invocation.
    if d.generated && d.userName.hasMacroScopes then continue
    if d.syn.kind == "example" || d.syn.kind == "unknown" then continue
    let some ci := d.env.find? n | continue
    -- Complete on its own: no error inside it and no sorry in its own proof.
    let hasError := d.cmd.messages.any fun m => m.severity == .error && d.syn.containsPos (fm.ofPosition m.pos)
    let clean := !hasError && !constUsesSorry d.env n d.cmd.newConsts
    let locals (e : Expr) := e.getUsedConstants.filter fun c => isLocalConstant d.env c && c != n
    let deps := (locals ci.type ++ ((constValue? ci).map locals).getD #[]).map userFacingName
    out := out.push {
      doc, name := d.userName, kind := d.syn.kind, isTheorem := d.syn.isTheorem
      type := ci.type, value? := constValue? ci, levelParams := ci.levelParams, env := d.env
      text := stxText p.content d.cmd.stx, clean, deps, pos := d.cmd.startPos.idx
      mutualBlock := (innerCommand d.cmd.stx).isOfKind ``Parser.Command.mutual
      generated := d.generated, syntax? := some d.syn, privateDecl := isPrivateName n
      protectedDecl := isProtected p.state.env n }
  return out

/-- Source edits to declaration names, references and quotation captures in the original environment. -/
private def renameEdits (p : Processed) (mapping : Array (Name × Name))
    (added : Std.HashSet Name := {}) : IO (Array Edit) := do
  if mapping.isEmpty && added.isEmpty then return #[]
  let all ← collectElaboratedDecls p
  let editable := all.filter fun d => !d.generated || (generatedNameSpan p d).isSome
  constantRenameEdits p editable mapping added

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

structure StrictMergeHeader where
  text : String
  combinesImports : Bool := false

/-- Keep the first occurrence of each import directive, including its modifiers,
and preserve the ordering constraints of every submitted header. -/
def strictMergeHeader (documents : Array String) : ExceptT String IO StrictMergeHeader := do
  let mut style? : Option (Bool × Bool) := none
  let mut firstHeader := ""
  let mut headerPrefix := ""
  let mut imports : Array MergeUnit := #[]
  let mut indices : Std.HashMap String Nat := {}
  let mut sequences : Array (Array Name) := #[]
  for i in [:documents.size] do
    let input := Parser.mkInputContext documents[i]! s!"document {i + 1}"
    let (header, state, messages) ← Parser.parseHeader input
    if let some error := (allMessages messages).find? (·.severity == .error) then
      throw (← error.toString)
    let `(Parser.Module.header| $[module%$moduleTk]? $[prelude%$preludeTk]? $directives*) := header
      | throw s!"invalid import header in document {i + 1}"
    let style := (moduleTk.isSome, preludeTk.isSome)
    if let some firstStyle := style? then
      unless style == firstStyle do
        throw s!"cannot merge document {i + 1}: all strict inputs must agree on the module and prelude directives"
    else
      style? := some style
      firstHeader := trim (byteSlice input.fileMap.source 0 state.pos.idx)
      let first := directives[0]?.bind (·.raw.getPos?)
      headerPrefix := trim (byteSlice input.fileMap.source 0 (first.getD state.pos).idx)
    let allImports := headerToImports header
    let explicit := allImports.extract (allImports.size - directives.size) allImports.size
    let mut sequence := #[]
    for j in [:explicit.size] do
      let key := (toJson explicit[j]!).compress
      let index := (indices[key]?).getD imports.size
      let id := Name.num .anonymous index
      if sequence.contains id then continue
      let needs := sequence.back?.toArray
      if index == imports.size then
        let start := directives[j]!.raw.getPos?.getD state.pos
        let stop := directives[j + 1]?.bind (·.raw.getPos?)
        let text := trim (byteSlice input.fileMap.source start.idx (stop.getD state.pos).idx)
        imports := imports.push { text, provides := #[id], needs }
        indices := indices.insert key index
      else
        imports := imports.modify index fun entry => { entry with needs := entry.needs ++ needs }
      sequence := sequence.push id
    sequences := sequences.push sequence
  let order := orderMergeUnits imports
  if order.cycle then throw "cannot merge documents with conflicting import order"
  let combined := order.ordered.flatMap (·.provides)
  let text := if sequences[0]? == some combined then firstHeader
    else "\n".intercalate ((#[headerPrefix] ++ order.ordered.map (·.text)).filter (!·.isEmpty)).toList
  return { text, combinesImports := sequences.any (· != combined) }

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
  let tokens := Parser.getTokenTable cmd.envAfter
  for i in [:headers.size] do
    let h := headers[i]!
    let label := nameInSource (Name.mkSimple h) tokens
    let opening := if headers.size == 1 then text else
      -- The name is the final token of a section or namespace command.
      let start := (cmd.stx.getArgs.reverse.findSome? fun arg =>
        if let some ident := arg.find? (·.isIdent) then ident.getPos? else none)
      let prefixText := (start.map fun pos => byteSlice text 0 (pos.idx - cmd.startPos.idx)).getD "namespace "
      prefixText ++ label
    let depth := cmd.scopeDepthAfter - headers.size + i + 1
    out := out.push { doc, pos := cmd.startPos.idx, depth, opening, closing := if h.isEmpty then "end" else "end " ++ label }
  return out

private def simpAttrs (d : MergeDecl) : Array Syntax :=
  match d.syntax? with
  | none => #[]
  | some syn =>
    -- declModifiers holds optional @[…] with the comma-separated attributes.
    syn.modifiers[1][0][1].getArgs.getEvenElems.filter (·[1].isOfKind ``Parser.Attr.simp)

private partial def simpReferenceRanges (stx : Syntax) (ranges : Array (RawPos × RawPos) := #[]) :
    Array (RawPos × RawPos) :=
  -- `attribute [simp] name` and `attribute [-simp] name` select the rule by name.
  if stx.isOfKind ``Parser.Command.«attribute» &&
      stx[2].getArgs.getEvenElems.any (fun attr =>
        attr[1].isOfKind ``Parser.Attr.simp ||
        (attr.isOfKind ``Parser.Command.eraseAttr && attr[1].getId == `simp)) then
    match stx[4].getPos?, stx[4].getTailPos? with
    | some start, some stop => ranges.push (start, stop)
    | _, _ => ranges
  else if stx.isOfKind ``Parser.Tactic.simpLemma || stx.isOfKind ``Parser.Tactic.simpErase then
    match stx.getPos?, stx.getTailPos? with
    | some start, some stop => ranges.push (start, stop)
    | _, _ => ranges
  else stx.getArgs.foldl (fun ranges child => simpReferenceRanges child ranges) ranges

/-- A duplicate's simplification registration still matters in its source scope. -/
private def simpRegistration (p : Processed) (cmd : CmdInfo) (d : MergeDecl)
    (target : Name) : Option String := do
  let attrs := simpAttrs d
  guard (!attrs.isEmpty)
  let opens := (innerCommand cmd.stx).getPos?.map fun start =>
    sliceStr p.content cmd.startPos start
  let targetText := nameInSource (`_root_ ++ target) (Parser.getTokenTable cmd.envAfter)
  let registrations := ", ".intercalate ((attrs.map (stxText p.content)).toList)
  return opens.getD "" ++ "attribute [" ++ registrations ++ "] " ++ targetText

private def commentAlternate (label source : String) : String :=
  -- Block comments read delimiters even inside quoted Lean strings.
  if (source.splitOn "/-").length > 1 || (source.splitOn "-/").length > 1 then
    "\n\n-- " ++ label ++ "\n" ++ "\n".intercalate ((source.splitOn "\n").map ("-- " ++ ·))
  else
    "\n\n/-\n-- " ++ label ++ "\n" ++ source ++ "\n-/"

private def mergeUnits (doc : Nat) (p : Processed) (originals winners : Array MergeDecl)
    (mapping : Array (Name × Name)) (forwarders : Std.HashMap Name (Name × MergeUnit))
    (edits : Array Edit) (includeAlts : Bool) : Array MergeUnit := Id.run do
  let mapped := fun n => (renamedConst mapping n).getD n
  let originalsAt := originals.foldl (init := ({} : Std.HashMap Nat (Array MergeDecl))) fun atPos d =>
    atPos.insert d.pos ((atPos.getD d.pos #[]).push d)
  let mut chosenAt : Std.HashMap Nat (Array MergeDecl) := {}
  let mut chosenPositions : Std.HashMap Name Nat := {}
  for d in winners do
    if d.doc == doc then
      chosenAt := chosenAt.insert d.pos ((chosenAt.getD d.pos #[]).push d)
      chosenPositions := chosenPositions.insert d.name d.pos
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
    let removed := if chosen.isEmpty then originalsAt.getD pos #[] else #[]
    let helpers := removed.filterMap (fun d => (forwarders[d.name]?).map Prod.snd)
    let registrations := removed.filterMap fun d =>
      let target := ((forwarders[d.name]?).map Prod.fst).getD (mapped d.name)
      (simpRegistration p cmd d target).map (target, ·)
    let mut text := if removed.isEmpty then renamedText (stxText p.content cmd.stx) pos edits
      else "\n\n".intercalate (registrations.map Prod.snd).toList
    if text.isEmpty && helpers.isEmpty then continue
    let mut needs := chosen.flatMap (·.deps)
    if !registrations.isEmpty then
      needs := registrations.map Prod.fst
    else if chosen.isEmpty then
      needs := (termInfos cmd).flatMap fun (_, ti) => ti.expr.getUsedConstants.map fun n => mapped (userFacingName n)
    else if !forwarders.isEmpty then
      needs := needs ++ (termInfos cmd).flatMap fun (_, ti) =>
        ti.expr.getUsedConstants.filterMap fun n => (forwarders[userFacingName n]?).map Prod.fst
    if opaqueDepth.isNone then
      if !cmd.openedScopeHeaders.isEmpty then
        scopes := pushMergeScopes scopes doc cmd text
        -- Even an empty namespace can be opened by a later document.
        units := units.push {scopes}
        continue
      if depth < before then
        scopes := scopes.filter (·.depth ≤ depth)
        continue
      -- A later proof can be inside the scope opened by an attribute that uses
      -- the forwarding lemma. Order both declarations inside that same group.
      let usesLaterProof := text.isEmpty && helpers.any fun u =>
        u.needs.any fun n => chosenPositions[n]?.any (pos < ·)
      if usesLaterProof then
        if scopes.isEmpty then scopes := #[root]
        opaqueDepth := some depth
      else
        if !helpers.isEmpty then
          let scopedNeeds := scopes.flatMap (·.needs)
          units := units ++ helpers.map (fun u => {u with scopes, needs := u.needs ++ scopedNeeds})
        if text.isEmpty then continue
        if isScopeSetting cmd.stx || !registrations.isEmpty then
          if scopes.isEmpty then scopes := #[root]
          scopes := scopes.modify (scopes.size - 1) fun f =>
            {f with setup := f.setup.push text, needs := f.needs ++ needs}
          units := units.push {scopes, needs := scopes.flatMap (·.needs)}
          continue
        if isScopingCommand cmd.stx || chosen.any (·.kind == "instance") then
          if scopes.isEmpty then scopes := #[root]
          opaqueDepth := some depth
    for d in chosen do
      if includeAlts || !d.clean then
        for alt in d.alts do
          let label := if d.clean then "alternative" else "unsuccessful attempt"
          text := text ++ commentAlternate label alt
    let provided := chosen.map (·.name)
    let scopedNeeds := scopes.flatMap (·.needs)
    if opaqueDepth.isSome then
      let groupedText := "\n\n".intercalate (((helpers.map (·.text)).push text).filter (!·.isEmpty)).toList
      group := {
        provides := group.provides ++ provided ++ helpers.flatMap (·.provides)
        needs := group.needs ++ needs ++ scopedNeeds ++ helpers.flatMap (·.needs)
        text := if group.text.isEmpty then groupedText else group.text ++ "\n\n" ++ groupedText}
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
  let mut parts := if header.isEmpty then #[] else #[header]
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

private def makeProofPrivate (decl : SynDecl) : Option Edit := do
  let visibility := decl.modifiers[2]
  if let (some start, some stop) := (visibility.getPos?, visibility.getTailPos?) then
    return { start := start.idx, stop := stop.idx, text := "private" }
  let start ← ((decl.modifiers.getArgs.toList.drop 3).findSome? (·.getPos?)) <|> decl.core.getPos?
  return { start := start.idx, stop := start.idx, text := "private " }

/-- State the original theorem with its elaborated binders and an explicit proof reference. -/
private def theoremForwarder (signature : MergeDecl) (proofName : Name)
    (qualifyName : Bool := false) : IO MergeUnit := do
  let opts := ({} : Options).setBool `pp.universes true |>.setBool `pp.explicit true
    |>.setBool `pp.fullNames true |>.setBool `pp.piBinderNames true |>.setBool `pp.notation false
    |>.setBool `pp.proofs true |>.setBool `pp.deepTerms true
  let type ← runMetaIn signature.env opts do
    return (← ppExpr (annotateNumeralTypes signature.type)).pretty
  let tokens := Parser.getTokenTable signature.env
  let levels := if signature.levelParams.isEmpty then ""
    else ".{" ++ String.intercalate ", " (signature.levelParams.map (nameInSource · tokens)) ++ "}"
  let name := nameInSource (if qualifyName then `_root_ ++ signature.name else signature.name) tokens
  let helper := nameInSource (`_root_ ++ proofName) tokens
  let publicDecl := !signature.privateDecl && signature.env.header.isModule &&
    (Parser.runParserCategory signature.env `command "public section").isOk
  let visibility := if signature.privateDecl then "private "
    else if signature.protectedDecl then "protected "
    else if publicDecl then "public " else ""
  let text := s!"{visibility}theorem {name}{levels} : {type} :=\n  @{helper}{levels}"
  let text := if signature.protectedDecl && publicDecl then
    "public section\n" ++ text ++ "\nend"
    else text
  return { text, provides := #[signature.name], needs := #[proofName] ++ signature.deps }

private def freshHelperName (stem : Name) (used : Std.HashSet Name) (processed : Array Processed) :
    Name := Id.run do
  let mut helper := stem
  let mut index := 1
  while used.contains helper || processed.any (·.state.env.contains helper) do
    helper := stem.appendAfter s!"_{index}"
    index := index + 1
  return helper

private def signatureDeps (decl : MergeDecl) (mapping : Array (Name × Name)) : Array Name :=
  (decl.type.getUsedConstants.filter (isLocalConstant decl.env ·)).map fun name =>
    let name := userFacingName name
    (renamedConst mapping name).getD name

private def generatedGroups (decls : Array MergeDecl) : Std.HashMap Nat (Array MergeDecl) :=
  decls.foldl (init := {}) fun groups d =>
    if d.generated then groups.insert d.pos ((groups.getD d.pos #[]).push d) else groups

private def exactGeneratedGroup (before after : Array MergeDecl)
    (mapping : Array (Name × Name)) : Bool :=
  before.size == after.size && after.all fun d =>
    let adjusted := { d with type := renamedExpr mapping d.type, value? := d.value?.map (renamedExpr mapping) }
    before.any fun e =>
      e.name == d.name && e.levelParams == d.levelParams &&
        compatibleDecls false e adjusted

private def keepsGeneratedProofs (candidate original : Array MergeDecl) : Bool :=
  original.all fun d => !d.clean || candidate.any (fun proof => proof.name == d.name && proof.clean)

def merge : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let some documents ← Args.strList? args "documents" | Args.invalid "documents" "List[String]"
  if documents.isEmpty then userError "invalid args: documents: at least one document is required"
  let common ← CommonArgs.parse args
  let useDefEq ← Args.bool args "use_def_eq" true
  let includeAlts ← Args.bool args "include_alts_as_comments" false
  let reparse ← Args.bool args "reparse" true
  let cfg := common.toConfig cancelTk?
  let mut header : StrictMergeHeader := { text := "" }
  if !common.ignoreImports then
    match ← tryIO (strictMergeHeader documents).run with
    | .ok result => header := result
    | .error error => userError error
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
  let groupsByDoc := originals.map generatedGroups
  let mut seen : Array MergeDecl := #[]
  let mut docMaps : Array (Array (Name × Name)) := #[]
  let mut repeatedBlocks : Std.HashSet (Nat × Nat) := {}
  let mut groupAlternates : Std.HashMap (Nat × Nat) (Array String) := {}
  for i in [:originals.size] do
    let some ds := originals[i]? | continue
    let mut mapping : Array (Name × Name) := #[]
    for d in ds do
      if repeatedBlocks.contains (i, d.pos) then continue
      let generatedGroup := groupsByDoc[i]!.getD d.pos #[]
      if generatedGroup.size > 1 then
        let contenders := seen.filter fun previous => previous.doc != i && previous.name == d.name &&
          previous.generated && !repeatedBlocks.contains (previous.doc, previous.pos)
        for previous in contenders do
          let previousGroup := seen.filter fun e => e.doc == previous.doc && e.pos == previous.pos
          if !exactGeneratedGroup previousGroup generatedGroup mapping then continue
          let active := (i, d.pos)
          let old := (previous.doc, previous.pos)
          if keepsGeneratedProofs previousGroup generatedGroup then
            repeatedBlocks := repeatedBlocks.insert active
            groupAlternates := groupAlternates.insert old
              (groupAlternates.getD old #[] ++ (groupAlternates.getD active #[]).push d.text)
            break
          if keepsGeneratedProofs generatedGroup previousGroup then
            repeatedBlocks := repeatedBlocks.insert old
            seen := seen.filter fun e => e.doc != previous.doc || e.pos != previous.pos
            groupAlternates := groupAlternates.insert active
              (groupAlternates.getD active #[] ++ (groupAlternates.getD old #[]).push previous.text)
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
        match seen.find? fun s =>
            !d.generated && !s.generated && !d.mutualBlock && !s.mutualBlock &&
              s.isTheorem && d.isTheorem && sameType useDefEq s d with
        | some s =>
          mapping := mapping.push (d.name, s.name)
          tool := tool.info s!"merging `{d.name}` into `{s.name}` (document {i + 1})"
          seen := seen.push { d with name := s.name }
        | none =>
          seen := seen.push d
    docMaps := docMaps.push mapping
  let finalNames := seen.foldl (init := ({} : Std.HashSet Name)) fun names decl => names.insert decl.name
  -- Read proof quality and dependencies from the originals. Aliases may give two
  -- declarations the same name before their alternatives have been combined.
  let mut merged : Array MergeDecl := #[]
  let mut challenges : Std.HashMap Name MergeDecl := {}
  let mut docEdits : Array (Array Edit) := #[]
  for i in [:processed.size] do
    let some p := processed[i]? | continue
    let sourceDecls := originals[i]?.getD #[]
    let mapping := docMaps[i]?.getD #[]
    let mapped := fun n => (renamedConst mapping n).getD n
    let sourceNames := sourceDecls.foldl (init := ({} : Std.HashSet Name)) fun names decl =>
      names.insert decl.name
    let added := finalNames.fold (init := ({} : Std.HashSet Name)) fun added name =>
      if sourceNames.contains name || p.state.env.contains name then added else added.insert name
    unless mapping.isEmpty do
      let declarations ← tryIO (collectElaboratedDecls p)
      if let some (_, message) := (generatedRenameProblems p declarations (renamedConst mapping))[0]? then
        userError message
    let edits ← tryIO (renameEdits p mapping added)
    docEdits := docEdits.push edits
    for d in sourceDecls do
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
            if m.isTheorem && d.isTheorem then
              challenges := challenges.insertIfNew m.name m
            merged := merged.set! j { d with alts := m.alts.push m.text ++ d.alts }
          else
            merged := merged.set! j { m with alts := m.alts.push d.text }
        | none => pure ()
      | none => merged := merged.push d
  for (groups, doc) in groupsByDoc.zipIdx do
    for (pos, group) in groups.toArray do
      let some member := group[0]? | continue
      let kept := merged.filter (fun d => d.doc == doc && d.pos == pos)
      if !kept.isEmpty && kept.size != group.size then
        userError s!"Cannot merge part of the command macro invocation for '{member.name}'."
      if let some first := kept.find? (!·.clean) <|> kept[0]? then
        let alternatives := groupAlternates.getD (doc, pos) #[]
        unless alternatives.isEmpty do
          merged := merged.map fun d =>
            if d.doc == doc && d.pos == pos && d.name == first.name then {d with alts := d.alts ++ alternatives}
            else d
  let mut sourceMaps := docMaps
  let mut proofMaps := documents.map fun _ => (#[] : Array (Name × Name))
  let mut visibilityEdits := documents.map fun _ => (#[] : Array Edit)
  let mut wrappers := #[]
  let mut preserved := #[]
  -- Commands in the proof's document keep access to its private proof, including
  -- uses inside an opaque scope that must stay together. Other documents use the export.
  for j in [:merged.size] do
    let some proof := merged[j]? | continue
    let some first := challenges[proof.name]? | continue
    let type := renamedExpr docMaps[first.doc]! first.type
    if first.levelParams == proof.levelParams &&
        type == renamedExpr docMaps[proof.doc]! proof.type then continue
    let some visibility := if proof.generated then none else proof.syntax?.bind makeProofPrivate
      | userError s!"cannot preserve the challenge signature of '{first.name}'"
    let helper := freshHelperName (proof.name.appendAfter "_merge_proof") usedNames processed
    usedNames := usedNames.insert helper
    let mapping := docMaps[proof.doc]!
    let aliases := (originals[proof.doc]!).filterMap fun decl =>
      let alias := decl.name
      if (renamedConst mapping alias).getD alias == proof.name then some alias else none
    sourceMaps := sourceMaps.modify proof.doc fun names =>
      (names.filter fun (n, _) => !aliases.contains n) ++ aliases.map (·, helper)
    proofMaps := proofMaps.modify proof.doc (·.push (proof.name, helper))
    visibilityEdits := visibilityEdits.modify proof.doc (·.push visibility)
    let signature := { first with type, deps := signatureDeps first docMaps[first.doc]! }
    wrappers := wrappers.push (← tryIO <| theoremForwarder signature helper)
    preserved := preserved.push signature
    merged := merged.set! j { proof with name := helper }
  merged := merged.map fun entry =>
    { entry with deps := entry.deps.map fun n => (renamedConst proofMaps[entry.doc]! n).getD n }
  let retained := merged.foldl (init := ({} : Std.HashMap Name MergeDecl)) fun acc d =>
    acc.insert d.name {d with type := renamedExpr sourceMaps[d.doc]! d.type}
  let retained := preserved.foldl (fun acc d => acc.insert d.name d) retained
  let retainedPositions := merged.foldl (init := ({} : Std.HashSet (Nat × Nat)))
    fun acc d => acc.insert (d.doc, d.pos)
  let mut units := #[]
  for i in [:processed.size] do
    let some p := processed[i]? | continue
    let mapping := sourceMaps[i]!
    let declarations := originals[i]!
    let mut convertible := #[]
    let mut unregistered : Std.HashSet Name := {}
    for d in declarations do
      if !d.isTheorem || retainedPositions.contains (i, d.pos) then continue
      let target := (renamedConst mapping d.name).getD d.name
      let some proof := retained[target]? | continue
      let type := renamedExpr mapping d.type
      if sameType false {d with type} proof then continue
      if (simpAttrs d).isEmpty then unregistered := unregistered.insert d.name
      convertible := convertible.push (d, target, type)
    let references := if unregistered.isEmpty then {} else Id.run do
      let droppedPositions := declarations.foldl (init := ({} : Std.HashSet Nat)) fun positions d =>
        if retainedPositions.contains (i, d.pos) then positions else positions.insert d.pos
      let mut used : Std.HashSet Name := {}
      for cmd in p.cmds do
        if droppedPositions.contains cmd.startPos.idx then continue
        let ranges := simpReferenceRanges cmd.stx
        if ranges.isEmpty then continue
        for (_, ti) in termInfos cmd do
          if ti.isBinder then continue
          let (some start, some stop) := (ti.stx.getPos?, ti.stx.getTailPos?) | continue
          unless ranges.any (fun (b, e) => b.idx ≤ start.idx && stop.idx ≤ e.idx) do continue
          for name in ti.expr.getUsedConstants.map userFacingName do
            if unregistered.contains name then used := used.insert name
      return used
    let mut forwarders : Std.HashMap Name (Name × MergeUnit) := {}
    for (d, target, type) in convertible do
      if unregistered.contains d.name && !references.contains d.name then continue
      -- Definitional equality suffices for sharing a proof. Uses such as
      -- `simp only` and `attribute [simp]` still need the original statement.
      let helper := freshHelperName (target.appendAfter "_merge_simp") usedNames processed
      usedNames := usedNames.insert helper
      let signature := {d with
        name := helper, type, deps := signatureDeps d mapping
        privateDecl := true, protectedDecl := false}
      let forwarder ← tryIO <| theoremForwarder signature target (qualifyName := true)
      forwarders := forwarders.insert d.name (helper, forwarder)
    -- Later uses of the old name, including `attribute [-simp]` and
    -- `simp only`, must resolve to the same rewrite as the registration.
    let referenceMap := (mapping.filter fun (n, _) => !forwarders.contains n) ++
      forwarders.toArray.map (fun (source, (helper, _)) => (source, helper))
    let edits ← if proofMaps[i]!.isEmpty && forwarders.isEmpty then pure docEdits[i]!
      else tryIO <| renameEdits p referenceMap
    units := units ++ mergeUnits i p originals[i]! merged referenceMap forwarders
      (edits ++ visibilityEdits[i]!) includeAlts
  units := units ++ wrappers
  if common.ignoreImports then
    let source := processed[0]?.map (fun p => trim (byteSlice p.content 0 p.bodyPos.idx)) |>.getD ""
    header := { text := if source.isEmpty then base.headerText else source }
  let order := orderMergeUnits units
  if order.cycle then
    tool := tool.warning "Some command groups depend on one another. Check the merged file's Lean diagnostics."
  let out := renderMergeUnits order.ordered header.text
  let (lean, changed) ← tryLeanIO common.timeoutSeconds <|
    if reparse then do
      let p' ← process base cfg out
      let messages ← p'.leanMessages cancelTk?
      let mut changed := #[]
      if (header.combinesImports || !preserved.isEmpty || merged.any (·.generated)) && !p'.hasErrors then
        let actual := (← mergeDecls 0 p').foldl
          (fun entries decl => entries.insert decl.name decl) ({} : Std.HashMap Name MergeDecl)
        for entry in merged do
          checkCancellation cancelTk?
          unless entry.clean && (entry.generated || header.combinesImports) do continue
          let mapping := sourceMaps[entry.doc]!
          let expected := { entry with
            type := renamedExpr mapping entry.type, value? := entry.value?.map (renamedExpr mapping) }
          unless (actual[entry.name]?).any (fun candidate =>
              candidate.clean && compatibleDecls true candidate expected) do
            let source := if header.combinesImports then "Combined imports" else "Merged command macros"
            changed := changed.push s!"{source} changed the elaboration of `{entry.name}`."
        for signature in preserved do
          unless (actual[signature.name]?).any (fun candidate =>
              candidate.clean && candidate.levelParams == signature.levelParams &&
                candidate.type == signature.type) do
            changed := changed.push s!"Merge changed the challenge signature of `{signature.name}`."
      pure (messages, changed)
    else pure (({} : Msgs), #[])
  for message in changed do
    tool := tool.error message
  let t1 ← tryIO nowMs
  let elabMs : Nat := processed.foldl (fun (n : Nat) p => n + p.elabMs) 0
  return Json.mkObj [
    ("lean_messages", toJson lean), ("tool_messages", toJson tool), ("content", Json.str out),
    ("timings", Json.mkObj [("parse_ms", elabMs), ("total_ms", t1 - t0)])]

end EurekaEngine
