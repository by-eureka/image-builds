import EurekaEngine.Decls

open Lean Elab

namespace EurekaEngine

private def declaresCompilerSupport (stx : Syntax) : Bool :=
  [`Lean.Parser.Command.syntax, `Lean.Parser.Command.declare_syntax_cat,
   `Lean.Parser.Command.macro, `Lean.Parser.Command.macro_rules,
   `Lean.Parser.Command.elab, `Lean.Parser.Command.elab_rules,
   `Lean.Parser.Command.notation, `Lean.Parser.Command.infix,
   `Lean.Parser.Command.infixl, `Lean.Parser.Command.infixr,
   `Lean.Parser.Command.prefix, `Lean.Parser.Command.postfix,
   `Lean.Parser.Command.initialize].contains (innerCommand stx).getKind

private partial def elaboratedCommands (t : InfoTree) (found : Array (Name × Syntax))
    (ctx? : Option ContextInfo := none) : Array (Name × Syntax) :=
  match t with
  | .context inner child => elaboratedCommands child found (inner.mergeIntoOuter? ctx?)
  | .hole _ => found
  | .node info children => Id.run do
    let mut found := found
    match info with
    | .ofTermInfo _ | .ofTacticInfo _ => return found
    | .ofCommandInfo c =>
      -- Syntax and macro definitions may elaborate to compiler support declarations.
      if declaresCompilerSupport c.stx then return found
      if let some ctx := ctx? then found := found.push (ctx.currNamespace, c.stx)
    | _ => pure ()
    return children.foldl (fun acc child => elaboratedCommands child acc ctx?) found

private def generatedDecl (cmd : CmdInfo) (syn : SynDecl) (name : Name) : Decl :=
  { syn := { syn with cmd := cmd.stx }, cmd, name? := some name
    userName := userFacingName name, env := cmd.envAfter, generated := true }

/-- Use the members Lean elaborated, in their command order. Older Lean versions may omit
written members when expanding one of their siblings. Reuse the parsed declarations that
survive the expansion to keep their original source positions and visibility. -/
private def expandedMutualDecls (cmd : CmdInfo) (written : Array Decl)
    (commands : Array (Name × Syntax)) (newConsts : Std.HashSet Name) : Option (Array Decl) :=
  let writtenAt := written.foldl (init := ({} : Std.HashMap (Nat × Option Name) Decl))
    fun entries d => entries.insertIfNew (d.syn.startPos.idx, d.syn.shortName?) d
  -- Expand nested macros before accepting an intermediate version of the block.
  commands.reverse.findSome? fun (scope, stx) => do
    let original := innerCommand cmd.stx
    let expanded := innerCommand stx
    guard (expanded.isOfKind ``Parser.Command.mutual && expanded.getPos? == original.getPos?)
    let mut found := #[]
    let mut seenNames : Std.HashSet Name := {}
    for syn in declsInCommand cmd.index expanded do
      if let some d := writtenAt[(syn.startPos.idx, syn.shortName?)]? then
        if let some name := d.name? then seenNames := seenNames.insert name
        found := found.push d
      else if let some name := resolveWrittenDeclFrom? cmd syn newConsts.contains scope then
        unless seenNames.contains name do
          seenNames := seenNames.insert name
          found := found.push (generatedDecl cmd syn name)
    guard (found.any (·.generated))
    return Decl.withCommandDeclarations found

/-- Collect written declarations and named declarations emitted by command macros.
Several generated declarations can share one source span. -/
def collectElaboratedDecls (p : Processed) : IO (Array Decl) := do
  let written := (← collectDecls p).foldl (init := ({} : Std.HashMap Nat (Array Decl))) fun atCommand d =>
    atCommand.alter d.cmd.index fun group => some ((group.getD #[]).push d)
  let mut out := #[]
  for cmd in p.cmds do
    let ds := written[cmd.index]?.getD #[]
    if (!ds.isEmpty && !(innerCommand cmd.stx).isOfKind ``Parser.Command.mutual) ||
        cmd.newConsts.isEmpty || declaresCompilerSupport cmd.stx then
      out := out ++ ds
      continue
    let commands := cmd.trees.foldl (fun acc tree => elaboratedCommands tree acc) #[]
    let newConsts := Std.HashSet.ofArray cmd.newConsts
    if !ds.isEmpty then
      out := out ++ (expandedMutualDecls cmd ds commands newConsts).getD ds
      continue
    let mut seen : Std.HashSet Name := {}
    let mut generated := #[]
    for (scope, stx) in commands do
      for syn in declsInCommand cmd.index stx do
        let some n := resolveWrittenDeclFrom? cmd syn newConsts.contains scope | continue
        if seen.contains n then continue
        seen := seen.insert n
        generated := generated.push (generatedDecl cmd syn n)
    out := out ++ Decl.withCommandDeclarations generated
  return out

/-- Give hygienic generated declarations stable API names. Lean's macro scope numbers
can vary between elaboration passes, so keep them only in the underlying constant. -/
def stableGeneratedNames (decls : Array Decl) : Array Decl := Id.run do
  let needsName (d : Decl) := d.generated && d.userName.hasMacroScopes
  if !decls.any needsName then return decls
  let mut used := Std.HashSet.ofArray (decls.filterMap fun d =>
    if needsName d then none else some d.userName)
  let mut nextSuffix : Std.HashMap Name Nat := {}
  let mut out := #[]
  for d in decls do
    if !needsName d then
      out := out.push d
      continue
    let stem := d.userName.eraseMacroScopes
    let mut name := stem
    if used.contains stem then
      -- Earlier allocations consumed the lower suffixes. A written declaration
      -- or a different generated spelling can still occupy the next one.
      let mut suffix := nextSuffix.getD stem 1
      name := stem.str s!"_generated_{suffix}"
      while used.contains name do
        suffix := suffix + 1
        name := stem.str s!"_generated_{suffix}"
      nextSuffix := nextSuffix.insert stem (suffix + 1)
    used := used.insert name
    out := out.push { d with userName := name }
  return out

/-- The public names of scoped generated constants after `stableGeneratedNames`. -/
def generatedAliases (decls : Array Decl) : Std.HashMap Name Name :=
  decls.foldl (init := {}) fun aliases decl =>
    match decl.name? with
    | some name =>
      if decl.generated && name.hasMacroScopes then aliases.insert name decl.userName else aliases
    | none => aliases

def resolveElaboratedSelection (fm : FileMap) (sel : Selection) (decls : Array Decl) :
    Except String (Array Decl) := do
  let entries := decls.map fun d =>
    let name := if d.name?.isSome && d.syn.shortName?.isSome then d.userName
      else syntacticName fm d.cmd.currNamespace d.syn
    (d.syn, name)
  let selected ← resolveSelectionIndices sel entries (reportedInstanceNames decls)
  return decls.zipIdx.filterMap fun (d, i) =>
    if selected.binSearchContains i (· < ·) then some d else none

end EurekaEngine
