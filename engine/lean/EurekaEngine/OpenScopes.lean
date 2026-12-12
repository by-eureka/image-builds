import EurekaEngine.Decls

open Lean

namespace EurekaEngine

def resolveSourceNamespace (env : Environment) (currNamespace : Name)
    (openDecls : List OpenDecl) (id : Ident) : List Name :=
  match id.raw with
  | .ident _ _ name pre =>
    let resolved := pre.filterMap fun
      | .namespace ns => some ns
      | _ => none
    if resolved.isEmpty then ResolveName.resolveNamespace env currNamespace openDecls name else resolved
  | _ => []

structure OpenSelector where
  ident : Ident
  /-- The namespace used by the selector and the target it resolves to. -/
  targets : List (Name × Name)
  alias? : Option Ident := none

structure SourceOpen where
  stx : TSyntax ``Parser.Command.openDecl
  namespaces : List Name
  selectors : Array OpenSelector := #[]

/-- Resolve an opening in the scope before it takes effect. Simple opens resolve
their namespaces left to right. -/
private def enterOpen (env : Environment) (currNamespace : Name) (opens : List OpenDecl)
    (decl : TSyntax ``Parser.Command.openDecl) : SourceOpen × List OpenDecl :=
  let resolve := resolveSourceNamespace env currNamespace
  let named (ns : Ident) (items : Array Ident) (aliases : Array Ident := #[]) : SourceOpen :=
    let namespaces := resolve opens ns
    let selectors := items.mapIdx fun index ident =>
      let targets := namespaces.flatMap fun namespaceName =>
        let name := namespaceName ++ ident.getId
        if env.contains name then [(namespaceName, name)]
        else (resolveGlobalNameCompat env currNamespace opens name).filterMap fun (resolved, fields) =>
          if fields.isEmpty then some (namespaceName, resolved) else none
      { ident, targets, alias? := aliases[index]? }
    ⟨decl, namespaces, selectors⟩
  let explicitScope (openDecl : SourceOpen) := openDecl.selectors.foldl (init := opens) fun scope selector =>
    match selector.targets with
    | [(_, target)] => .explicit (selector.alias?.getD selector.ident).getId target :: scope
    | _ => scope
  match decl with
  | `(Parser.Command.openDecl| $nss*) =>
    let (used, scope) := nss.foldl (init := ([], opens)) fun (used, current) id =>
      let found := resolve current id
      (used ++ found, found.foldl (fun scope ns => .simple ns [] :: scope) current)
    (⟨decl, used, #[]⟩, scope)
  | `(Parser.Command.openDecl| scoped $nss*) =>
    (⟨decl, nss.toList.flatMap (resolve opens), #[]⟩, opens)
  | `(Parser.Command.openDecl| $ns hiding $ids*) =>
    let found := named ns ids
    let hidden := (ids.map (·.getId)).toList
    (found, found.namespaces.foldl (fun scope name => .simple name hidden :: scope) opens)
  | `(Parser.Command.openDecl| $ns ($ids*)) =>
    let found := named ns ids
    (found, explicitScope found)
  | `(Parser.Command.openDecl| $ns renaming $[$froms -> $tos],*) =>
    let found := named ns froms tos
    (found, explicitScope found)
  | _ => (⟨decl, [], #[]⟩, opens)

/-- Some elaborated terms omit the selector information from their info trees.
Visit the written open clauses in their lexical scopes, including the namespace
Lean enters for a qualified declaration. -/
partial def sourceOpens (cmd : CmdInfo) (commandOpens := false) : Array SourceOpen :=
  let namespaces : Std.HashMap Nat Name :=
    (declsInCommand cmd.index cmd.stx).foldl (init := {}) fun known decl =>
      match decl.shortName? with
      | some name =>
        let ns := (qualifyDeclName cmd.currNamespace name).getPrefix
        if ns == cmd.currNamespace then known else known.insert decl.startPos.idx ns
      | none => known
  visit namespaces cmd.currNamespace cmd.openDecls cmd.stx #[]
where
  visit (namespaces : Std.HashMap Nat Name) (currNamespace : Name)
      (opens : List OpenDecl) (stx : Syntax) (used : Array SourceOpen) : Array SourceOpen :=
    let currNamespace := (stx.getPos?.bind fun pos => namespaces[pos.idx]?).getD currNamespace
    let enter := enterOpen cmd.envBefore currNamespace opens
    if stx.isOfKind ``Parser.Command.in && stx[0].isOfKind ``Parser.Command.open then
      let (found, scope) := enter ⟨stx[0][1]⟩
      visit namespaces currNamespace scope stx[2] (if commandOpens then used.push found else used)
    else if stx.isOfKind ``Parser.Command.open then
      if commandOpens then used.push (enter ⟨stx[1]⟩).1 else used
    else if stx.isOfKind ``Parser.Term.open || stx.isOfKind ``Parser.Tactic.open then
      let (found, scope) := enter ⟨stx[1]⟩
      visit namespaces currNamespace scope stx[3] (used.push found)
    else if commandOpens && stx.isQuot then used
    else stx.getArgs.foldl (fun found child => visit namespaces currNamespace opens child found) used

end EurekaEngine
