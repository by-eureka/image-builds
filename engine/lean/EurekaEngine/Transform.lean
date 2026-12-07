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
  | .ok (cmds, names) =>
    -- Members of a mutual block share a command index but can be edited independently.
    return decls.filter fun d => cmds.contains d.cmd.index && (!sel.theoremsOnly || d.syn.isTheorem) &&
      names.contains (syntacticName p.inputCtx.fileMap d.cmd.currNamespace d.syn)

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

/-- Lean elaborates an omitted result annotation as a synthetic type hole on the
body's source span, in the context of the declaration's original binders. -/
private def inferredResult? (cmd : CmdInfo) (edit : Edit) (opts : Options) : IO (Option String) := do
  for (ctx, ti) in termInfos cmd do
    unless ti.stx.isOfKind ``Parser.Term.hole &&
        (ti.stx.getPos?.map (·.idx)) == some edit.start &&
        (ti.stx.getTailPos?.map (·.idx)) == some edit.stop do continue
    return ← ctx.runMetaM ti.lctx do
      let ty ← instantiateMVars ti.expr
      if ty.hasExprMVar || ty.hasSorry then return none
      return some (← withOptions (fun o => mergeOptions o opts) (ppExpr ty)).pretty
  return none

def theorem2sorry : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let ta ← TransformArgs.parse args
  let cfg := ta.common.toConfig cancelTk?
  let p ← runProcess base {cfg with elaborate := false} ta.content ta.common.timeoutSeconds
  let decls ← tryIO (collectDecls p)
  let chosen ← selectedDecls base cfg ta.content ta.sel p decls
  let omitted (d : Decl) := d.syn.sig?.any fun sig => sig.isOfKind ``Parser.Command.optDeclSig && sig[1].getNumArgs == 0
  -- The usual theorem-only path can erase proofs without elaborating them.
  let cmds ← if chosen.any omitted then do
    let typed ← runProcess base cfg ta.content ta.common.timeoutSeconds
    pure typed.cmds
  else pure #[]
  let mut edits : Array Edit := #[]
  let mut tool : Msgs := {}
  for d in chosen do
    if d.syn.kind == "axiom" || d.syn.kind == "inductive" || d.syn.kind == "structure" ||
       d.syn.kind == "class" || d.syn.kind == "class inductive" then continue
    let some e := sorryBodyEdit p.content d | continue
    if omitted d then
      let ty? ← tryIO do
        let some cmd := cmds[d.cmd.index]? | return none
        inferredResult? cmd e ta.common.ppOptions
      let some ty := ty? | do
        tool := tool.warning s!"Could not infer the result type of '{d.userName}'; its body was kept"
        continue
      edits := edits.push {e with text := ": " ++ ty ++ " := sorry"}
    else
      edits := edits.push e
  transformResponse base ta cancelTk? p (applyEdits p.content edits) tool t0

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
    let mut bindingEnd := 0
    for h in haveNodes body do
      -- Nodes arrive in source order. Keep the binders and type of an erased
      -- binding intact, then resume at the continuation after its value.
      if let some pos := h.getPos? then
        if pos.idx < bindingEnd then continue
      let (edit?, warn?) ← tryIO (haveSorryEdit p.content d.cmd h ta.common.ppOptions)
      if let some e := edit? then
        edits := edits.push e
        bindingEnd := e.stop
      if let some w := warn? then tool := tool.warning w
  transformResponse base ta cancelTk? p (applyEdits p.content edits) tool t0

/-! ## rename -/

private structure RecursiveRef where
  ctx : ContextInfo
  id : FVarId
  command : Syntax

private structure ConstantRef where
  start : RawPos
  stop : RawPos
  written : Name
  target : Name
  currNamespace : Name
  /-- Only ordinary term references resolve against local hypotheses. -/
  locals : Option LocalContext
  recursive? : Option RecursiveRef := none

/-- How much of a written identifier names the constant before any field projections. -/
private def constantStem (written target : Name) : Nat := Id.run do
  let w := written.components
  let cs := target.components
  let mut k := 0
  for i in [1 : min w.length cs.length + 1] do
    if w.take i == cs.drop (cs.length - i) then k := i
  return k

private def constantAt? (ti : TermInfo) : Option Name := do
  match ti.expr.getAppFn with
  | .const c _ => some c
  | .fvar id =>
    -- Recursive declarations are free variables while their bodies elaborate.
    guard (← ti.lctx.find? id).isAuxDecl
    ti.lctx.auxDeclToFullName.toList.lookup id
  | _ => none

-- The identifiers listed by open/export are relative to the specified
-- namespace, even when the surrounding declaration has local hypotheses.
private partial def namespaceSelectors (s : Syntax) (acc : Array (RawPos × RawPos) := #[]) : Array (RawPos × RawPos) :=
  if [``Parser.Command.«export», ``Parser.Command.openOnly, ``Parser.Command.openHiding,
      ``Parser.Command.openRenaming].contains s.getKind then
    match s.getPos?, s.getTailPos? with
    | some b, some e => acc.push (b, e)
    | _, _ => acc
  else s.getArgs.foldl (fun xs child => namespaceSelectors child xs) acc

private def collectConstantRefs (p : Processed) (decls : Array Decl) : Array ConstantRef := Id.run do
  let mut out := #[]
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for cmd in p.cmds do
    let selectors := namespaceSelectors cmd.stx
    for (ctx, ti) in termInfos cmd do
      unless ti.stx.isIdent && !ti.isBinder do continue
      let some c := constantAt? ti | continue
      if c == ``sorryAx then continue
      let (some b, some e) := (ti.stx.getPos?, ti.stx.getTailPos?) | continue
      let written := ti.stx.getId.eraseMacroScopes
      -- For old.fst the reference to old owns the edit. The projection
      -- elaborator can attach another constant to the same span.
      let w := written.replacePrefix `_root_ .anonymous
      if constantStem w (userFacingName c) == 0 || seen.contains (b.idx, e.idx) then continue
      seen := seen.insert (b.idx, e.idx)
      let inSelector := selectors.any fun (start, stop) => start.idx ≤ b.idx && e.idx ≤ stop.idx
      out := out.push ⟨b, e, written, c, ctx.currNamespace, if inSelector then none else some ti.lctx,
        ti.expr.getAppFn.fvarId?.map fun id => ⟨ctx, id, cmd.stx⟩⟩
  for d in decls do
    let some n := d.name? | continue
    let some declId := d.syn.declId? | continue
    let id := declId[0]
    let (some b, some e) := (id.getPos?, id.getTailPos?) | continue
    if seen.contains (b.idx, e.idx) then continue
    seen := seen.insert (b.idx, e.idx)
    out := out.push ⟨b, e, id.getId.eraseMacroScopes, userFacingName n, d.cmd.currNamespace, none, none⟩
  return out

/-- Locations, written names and resolved targets of constant references and declaration identifiers. -/
def constantReferences (p : Processed) (decls : Array Decl) : Array (RawPos × RawPos × Name × Name) :=
  (collectConstantRefs p decls).map fun r => (r.start, r.stop, r.written, r.target)

private def rewrittenName (written c c' : Name) (fullName : Bool) : Name := Id.run do
  let k := constantStem written c
  if k == 0 then return c'
  let cs := c.components
  let cs' := c'.components
  let prefixSame := cs'.length ≥ k && cs.take (cs.length - k) == cs'.take (cs'.length - k)
  let head := if prefixSame && !fullName then cs'.drop (cs'.length - k) else cs'
  return (head ++ written.components.drop k).foldl (· ++ ·) Name.anonymous

/-- Swap the constant's name and keep trailing field components. -/
def rewrittenIdent (written c c' : Name) (fullName := false) : String :=
  (rewrittenName written c c' fullName).toString

/-- Fully qualify the resolved constant and preserve any projections. -/
def expandedIdent (written c : Name) : String :=
  if constantStem written c == 0 then written.toString else rewrittenIdent written c c true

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

/-- In `@f a b`, explicit argument mode belongs to the complete application. -/
private partial def explicitCallAt? (s : Syntax) (pos : RawPos) : Option (RawPos × RawPos) := do
  let b ← s.getPos?
  let e ← s.getTailPos?
  guard (b.idx ≤ pos.idx && pos.idx < e.idx)
  let head := if s.getKind == ``Parser.Term.app then s[0] else s
  if head.getKind == ``Parser.Term.explicit && head[1].isIdent && head[1].getPos? == some pos then
    return (← head[0].getPos?, e)
  s.getArgs.findSome? (explicitCallAt? · pos)

/-- A recursive definition is still a local variable while its body elaborates. At the root
even its full name can be hidden by a parameter. Expose the same variable in the renamed
context and ascribe its function type so Lean can elaborate applications and named arguments. -/
private def recursiveBinding (r : RecursiveRef) (lctx : LocalContext)
    (mapping : Array (Name × Name)) : IO (String × String) := do
  let mut renamed := lctx
  for (fvar, fullName) in lctx.auxDeclToFullName.toList do
    if let some (.str _ last) := renamedConst mapping (userFacingName fullName) then
      renamed := renamed.setUserName fvar (.mkSimple last)
  r.ctx.runMetaM renamed do
    let exposed ← withExposedNames do return (← getLCtx).get! r.id
    let mut ty ← instantiateMVars (renamed.get! r.id).type
    -- The typed recursive reference will infer section parameters hidden by later binders.
    for id in (collectFVars {} ty).fvarIds do
      if !(renamed.getRoundtrippingUserName? id).any (!·.hasMacroScopes) then
        ty := ty.replaceFVarId id (← mkFreshExprMVar (renamed.get! id).type)
    ty := ty.replace fun
      | .const c us => do
        let dest ← renamedConst mapping (userFacingName c)
        guard (dest != userFacingName c)
        return mkConst (`_root_ ++ dest) us
      | _ => none
    let signature ← withOptions (fun o =>
      o.setBool `pp.piBinderNames true |>.setBool `pp.fullNames true |>.setBool `pp.mvars false) do
      let term ← PrettyPrinter.delab ty
      -- Older delaborators add a root qualifier even to an already-rooted destination.
      let term := term.raw.rewriteBottomUp fun stx =>
        if stx.isIdent && (`_root_._root_).isPrefixOf stx.getId then
          mkIdent (stx.getId.replacePrefix `_root_ .anonymous)
        else stx
      PrettyPrinter.ppTerm ⟨term⟩
    let name := nameInSource exposed.userName (Parser.getTokenTable r.ctx.env)
    return (name, signature.pretty)

/-- Rename resolved declarations and protect existing uses that a new name could shadow. -/
def constantRenameEdits (p : Processed) (decls : Array Decl) (mapping : Array (Name × Name)) : IO (Array Edit) := do
  if mapping.isEmpty then return #[]
  let tokens := Parser.getTokenTable p.state.env
  let mut edits := #[]
  for r in collectConstantRefs p decls do
    let c := userFacingName r.target
    let w := r.written.replacePrefix `_root_ .anonymous
    let dest := (renamedConst mapping c).getD c
    let rooted := w != r.written
    let protect := dest == c && r.locals.isSome && !rooted &&
      mapping.any fun (old, new) => old != new && new != c && constantStem w new > 0
    unless dest != c || protect do continue
    let short := rewrittenName w c dest false
    let shadowed := r.locals.any fun lctx =>
      r.currNamespace != dest.getPrefix || (lctx.findFromUserName? short.getRoot).any (!·.isImplementationDetail)
    let spelling := if protect || rooted || shadowed || c.getPrefix != dest.getPrefix then
      -- Recursive references resolve through the elaborator's local declaration
      -- table, which stores full names without the global _root_ prefix.
      let name := rewrittenName w c dest true
      if r.recursive?.isSome then name else `_root_ ++ name
    else short
    let mut text := nameInSource spelling tokens
    if let (some recRef, some lctx) := (r.recursive?, r.locals) then
      if dest.isAtomic && (lctx.findFromUserName? dest).any (!·.isImplementationDetail) then
        let (name, signature) ← recursiveBinding recRef lctx mapping
        let body := s!"(by expose_names; exact @{name})"
        if let some (atPos, stop) := explicitCallAt? recRef.command r.start then
          -- Keep the original @, its arguments, comments and implicit binder modes.
          -- Inlining the alias lets the termination checker see the recursive call.
          let mut alias := "recursiveCall"
          while (p.content.splitOn alias).length > 1 || mapping.any (fun (_, n) => n.getRoot == .mkSimple alias) do
            alias := alias ++ "_"
          edits := edits.push { start := atPos.idx, stop := atPos.idx, text := s!"(letI {alias} : {signature} := {body}; " }
          edits := edits.push { start := stop.idx, stop := stop.idx, text := ")" }
          text := alias
        else
          text := s!"({body} : {signature})"
        for field in w.components.drop (constantStem w c) do
          text := text ++ "." ++ nameInSource field tokens
    edits := edits.push {start := r.start.idx, stop := r.stop.idx, text}
  return edits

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
  -- Resolve shorthand against this file before looking at any uses. An
  -- imported declaration can share a suffix with one of the requested names.
  let resolved := declared.filterMap fun c => do
    let dest ← renamedConst mapping c <|> mapping.findSome? fun (old, new) => renameSuffix c old new
    return (c, dest)
  let edits ← tryIO (constantRenameEdits p decls resolved)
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

/-- Lean prepends the declarations introduced by an open. The same spelling can bring new
names into scope on its second use, for example `open A` when `A.A` also exists. -/
private def repeatsOpen (p : Processed) (cmd : CmdInfo) : Bool := Id.run do
  if cmd.trees.isEmpty then return false
  let after := match p.cmds[cmd.index + 1]? with
    | some next => next.openDecls
    | none => p.state.scopes.head!.openDecls
  let added := after.length - cmd.openDecls.length
  return after.take added == cmd.openDecls.take added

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
        let mut inner := cmd.stx
        while inner.isOfKind ``Parser.Command.in && inner[0].isOfKind ``Parser.Command.open do
          inner := inner[2]
        if inner.isOfKind ``Parser.Command.open then
          -- The entire command is a chain of local opens with no declaration.
          if let some (b, e) := commandSpan src cmd.stx then
            edits := edits.push { start := b, stop := e, text := "" }
            count := count + 1
        else if let (some b, some e) := (cmd.stx.getPos?, inner.getPos?) then
          if b < e then
            edits := edits.push { start := b.idx, stop := e.idx, text := "" }
            count := count + 1
        -- Removing an open past this point would also remove its enclosing command.
        while inner.isOfKind ``Parser.Command.in do
          inner := inner[2]
          let head := if inner.isOfKind ``Parser.Command.in then inner[0] else inner
          if head.isOfKind ``Parser.Command.open then
            if let some pos := head.getPos? then
              warnings := warnings.push s!"an `open` behind another `in` command was left unchanged (line {(p.inputCtx.fileMap.toPosition pos).line})"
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
    let mut previous : Option String := none
    for cmd in p.cmds do
      -- A repeated scope delimiter still opens or closes a scope. An intervening
      -- command can change what an open resolves to or reset an option.
      unless (cmd.stx.isOfKind ``Parser.Command.open || cmd.stx.isOfKind ``Parser.Command.set_option) &&
          !cmd.messages.any (·.severity == .error) do
        previous := none
        continue
      let text := stxText src cmd.stx
      if previous == some text && (!cmd.stx.isOfKind ``Parser.Command.open || repeatsOpen p cmd) then
        if let some (b, e) := commandSpan src cmd.stx then
          edits := edits.push { start := b, stop := e, text := "" }
          count := count + 1
      previous := some text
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
  let rollback := failsafe && (current.allMessages.filter (·.severity == .error)).size > originalErrors
  if rollback then
    tool := tool.warning "normalization introduced errors; the original content is returned (failsafe=true)"
    stats := {}
  let result := if rollback then p0 else current
  let lean ← tryIO result.leanMessages
  if p0.headerSubstituted then
    tool := tool.info "The imports did not match the environment's default header; the default header was substituted (ignore_imports=true)"
  let t1 ← tryIO nowMs
  let content := if rollback || result.content.endsWith "\n" then result.content else result.content ++ "\n"
  return Json.mkObj [
    ("lean_messages", toJson lean), ("tool_messages", toJson tool), ("content", Json.str content),
    ("timings", Json.mkObj [("parse_ms", p0.elabMs), ("total_ms", t1 - t0)]),
    ("normalize_stats", Json.mkObj (stats.counts.map fun (k, n) => (k, Json.num n)).toList)]

end EurekaEngine
