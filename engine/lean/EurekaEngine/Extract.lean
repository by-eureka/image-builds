/-
Eureka Engine: `extract_decls` and `extract_theorems`.
-/
import Lean
import EurekaEngine.Compat
import EurekaEngine.Util
import EurekaEngine.Frontend
import EurekaEngine.Decls
import EurekaEngine.OpenScopes
import EurekaEngine.Check
import EurekaEngine.ProofStates

open Lean Elab Meta

namespace EurekaEngine

/-! ## Syntax statistics -/

/-- Atoms and identifiers of a syntax tree, in source order. -/
partial def tokensOf (stx : Syntax) (acc : Array String := #[]) : Array String :=
  match stx with
  | .atom _ v => if (trim v).isEmpty then acc else acc.push (trim v)
  | .ident _ raw _ _ => acc.push raw.toString
  | .node _ _ args => args.foldl (fun acc a => tokensOf a acc) acc
  | .missing => acc

/-- Is this syntax kind a tactic (member of the `tactic` category), other than a sequencing form? -/
def isTacticKind (env : Environment) (k : SyntaxNodeKind) : Bool :=
  if k == ``Parser.Tactic.tacticSeq || k == ``Parser.Tactic.tacticSeq1Indented ||
     k == ``Parser.Tactic.tacticSeqBracketed || k == ``Parser.Tactic.seq1 ||
     k == ``Parser.Tactic.nestedTactic || k == ``Parser.Tactic.paren || k == nullKind then false
  else match (Parser.parserExtension.getState env).categories.find? `tactic with
    | some cat => cat.kinds.contains k
    | none => false

/-- Count tactic nodes by kind inside a syntax tree. -/
partial def tacticCounts (env : Environment) (stx : Syntax) (acc : Array (String × Nat) := #[]) : Array (String × Nat) :=
  match stx with
  | .node _ k args =>
    let acc := if isTacticKind env k then bump acc k.toString else acc
    args.foldl (fun acc a => tacticCounts env a acc) acc
  | _ => acc
where
  bump (acc : Array (String × Nat)) (k : String) : Array (String × Nat) :=
    match acc.findIdx? (·.1 == k) with
    | some i => acc.modify i fun (k, n) => (k, n + 1)
    | none => acc.push (k, 1)

/-- Identifiers in a syntax tree with their positions (excluding `declId`s). -/
partial def identsOf (stx : Syntax) (acc : Array (RawPos × Name) := #[]) : Array (RawPos × Name) :=
  match stx with
  | .ident info _ v _ =>
    match info.getPos? with
    | some p => acc.push (p, v)
    | none => acc
  | .node _ k args =>
    if k == ``Parser.Command.declId then acc
    else args.foldl (fun acc a => identsOf a acc) acc
  | _ => acc

/-! ## Dependencies -/

structure Deps where
  localType : Array Name := #[]
  localValue : Array Name := #[]
  externalType : Array Name := #[]
  externalValue : Array Name := #[]
  localSyntactic : Array Name := #[]
  externalSyntactic : Array Name := #[]

private def pushNew (acc : Array Name) (n : Name) : Array Name :=
  if acc.contains n then acc else acc.push n

/-- Split the constants used by an expression into local (this file) and imported. -/
def splitConsts (env : Environment) (e : Expr) : Array Name × Array Name := Id.run do
  let mut loc := #[]
  let mut ext := #[]
  for c in e.getUsedConstants do
    if isLocalConstant env c then loc := pushNew loc c
    else ext := pushNew ext c
  return (loc, ext)

/-- Constants the identifiers written in the declaration's source refer to. Uses the info trees
first, then name resolution in the declaration's scope. -/
def syntacticDeps (d : Decl) : Array Name × Array Name := Id.run do
  let env := d.cmd.envAfter
  -- Expanded identifiers from several declarations can share the invocation's position.
  let key (p : RawPos) (name : Name) := (p.idx, if d.generated then name else .anonymous)
  -- An empty entry records a local occurrence. An absent entry allows name lookup.
  let mut resolvedIdents : Std.HashMap (Nat × Name) (Array Name) := {}
  for (_, ti) in termInfos d.cmd do
    unless ti.stx.isIdent do continue
    let some p := ti.stx.getPos? | continue
    let occurrence := key p ti.stx.getId
    let known := resolvedIdents[occurrence]?
    let ref := ti.expr.getAppFn
    if ti.isBinder || ref.isFVar then
      if known.isNone then
        resolvedIdents := resolvedIdents.insert occurrence #[]
    else if let .const c _ := ref then
      -- One tactic identifier can resolve in several goals.
      resolvedIdents := resolvedIdents.insert occurrence (pushNew (known.getD #[]) c)
  let mut loc := #[]
  let mut ext := #[]
  let idents := identsOf d.syn.core
  for (p, id) in idents do
    let constants : Array Name :=
      match resolvedIdents[key p id]? with
      | some resolved => resolved
      | none =>
        let candidates := resolveGlobalNameCompat env d.cmd.currNamespace d.cmd.openDecls id
        match candidates.filter (·.2.isEmpty) with
        | [(c, _)] => #[c]
        | _ => #[]
    for c in constants do
      if isLocalConstant env c then loc := pushNew loc c
      else if isImportedConstant env c then ext := pushNew ext c
  return (loc, ext)

/-- Hash of the type after unfolding module-local elaboration auxiliaries (`foo.match_1`, …). -/
def unfoldedTypeHash (env : Environment) (type : Expr) : IO UInt32 := do
  let unfolded ← runMetaIn env {} do
    let mut e := type
    for _ in [:8] do
      let e' := e.replace fun sub =>
        match sub.getAppFn with
        | .const c ls =>
          if isLocalConstant env c && c.isInternalDetail then
            match env.find? c with
            | some ci@(.defnInfo _) =>
              if ci.levelParams.length == ls.length then
                some ((ci.instantiateValueLevelParams! ls).beta sub.getAppArgs)
              else none
            | _ => none
          else none
        | _ => none
      if e' == e then break
      e := e'
    return e
  return unfolded.hash.toUInt32

/-! ## Documents -/

structure ExtractOptions where
  names? : Option (Array String)
  indices? : Option (Array Int)
  elaborateProofs : Bool
  dependenciesOnly : Bool
  elaborate : Bool
  theoremsOnly : Bool
  ppOptions : Options

structure ExtractionIndex where
  producer : Std.HashMap Name Nat
  commandDeps : Array (Array Nat)
  scopeCommands : Array Bool

/-- Namespace references in the elaborated command's scope, including `open … in` commands. -/
private def usedNamespaces (ctx : ContextInfo) (stx : Syntax) : List Name :=
  let resolve := resolveSourceNamespace ctx.env ctx.currNamespace ctx.openDecls
  match stx with
  | `(export $ns ($_ids*)) => resolve ns
  | `(open $decl:openDecl) =>
    match decl with
    | `(Parser.Command.openDecl| scoped $nss*) => nss.toList.flatMap resolve
    | `(Parser.Command.openDecl| $ns ($_ids*)) => resolve ns
    | `(Parser.Command.openDecl| $ns renaming $[$_froms -> $_tos],*) => resolve ns
    | _ =>
      -- Simple opens are already in the recorded scope. Resolving their spelling again could
      -- pick up a namespace that only became visible because of this open.
      ctx.openDecls.filterMap fun
        | .simple ns _ => some ns
        | .explicit .. => none
  | _ => []

/-- Lean elaborates each child of a null node returned by a command macro. -/
private partial def unpackCommands (stx : Syntax) : Array Syntax :=
  if stx.isOfKind nullKind then stx.getArgs.flatMap unpackCommands else #[stx]

private def activeParserScopes (env : Environment) : NameSet :=
  let state := Parser.parserExtension.ext.getState (asyncMode := .local) env
  (state.stateStack.head?.map (·.activeScopes)).getD {}

private def parserScopeNames (scopes : NameSet) : Array Name := Id.run do
  let mut result := #[]
  for name in scopes do result := result.push name
  return result

private unsafe def sameActiveParserScopesFast (before after : NameSet) : Bool :=
  ptrEq before after || parserScopeNames before == parserScopeNames after

@[implemented_by sameActiveParserScopesFast]
private def sameActiveParserScopes (before after : NameSet) : Bool :=
  parserScopeNames before == parserScopeNames after

private unsafe def prependedEntriesFast {α : Type} (before after : List α) : List α :=
  go after []
where
  -- Adding an entry prepends it to the persistent list of entries in this file.
  go (remaining reversed : List α) : List α :=
    if ptrEq remaining before then reversed.reverse
    else match remaining with
      | entry :: tail => go tail (entry :: reversed)
      | [] => after.take (after.length - before.length)

@[implemented_by prependedEntriesFast]
private def prependedEntries {α : Type} (before after : List α) : List α :=
  after.take (after.length - before.length)

private def addedAliasTargets (before after : Environment) : List Name :=
  let entriesBefore := Lean.aliasExtension.getEntries before
  let entriesAfter := Lean.aliasExtension.getEntries after
  (prependedEntries entriesBefore entriesAfter).filterMap fun (aliasName, target) =>
    if (getAliases before aliasName false).contains target then none else some target

private def pushSimpRuleTargets (targets : Array Name) (rule : SimpTheorem) : Array Name :=
  targets.push rule.origin.key ++ rule.proof.getUsedConstants

private def sameSimpRule (old new : SimpTheorem) : Bool :=
  old.proof == new.proof && old.origin == new.origin && old.priority == new.priority &&
    old.levelParams == new.levelParams && old.post == new.post && old.perm == new.perm &&
    old.rfl == new.rfl

private def simpTrieContents : DiscrTree.Trie SimpTheorem →
    Array SimpTheorem × Array (DiscrTree.Key × DiscrTree.Trie SimpTheorem) := by
  run_tac
    if (← getEnv).contains `Lean.Meta.DiscrTree.Trie.chain then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact fun
        | .node values children => (values, children)
        | .chain key child => (#[], #[(key, child)])))
    else
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact fun
        | .node values children => (values, children)))

private partial def simpTrieTargetsCore
    (shared : DiscrTree.Trie SimpTheorem → DiscrTree.Trie SimpTheorem → Bool)
    (old new : DiscrTree.Trie SimpTheorem) (targets : Array Name) : Array Name := Id.run do
  if shared old new then return targets
  let (oldRules, oldChildren) := simpTrieContents old
  let (newRules, newChildren) := simpTrieContents new
  let mut targets := targets
  for rule in newRules do
    unless oldRules.any (sameSimpRule rule) do
      targets := pushSimpRuleTargets targets rule
  for (key, child) in newChildren do
    let empty := DiscrTree.Trie.node #[] #[]
    let oldChild := oldChildren.binSearch (key, empty) (fun a b => a.1 < b.1)
    targets := simpTrieTargetsCore shared ((oldChild.map (·.2)).getD empty) child targets
  return targets

private unsafe def simpTrieTargetsFast := simpTrieTargetsCore ptrEq

@[implemented_by simpTrieTargetsFast]
private def simpTrieTargets := simpTrieTargetsCore (fun _ _ => false)

private def activeSimpRuleTargets (old new : SimpTheoremTree) (targets : Array Name) : Array Name :=
  foldMapEntryChanges old.root new.root targets fun targets _ oldTrie newTrie =>
    simpTrieTargets (oldTrie.getD (.node #[] #[])) newTrie targets

private abbrev SimpExtensionState := ScopedEnvExtension.StateStack SimpEntry SimpEntry SimpTheorems

private def simpStateTargets (old new : SimpExtensionState) (targets : Array Name) : Array Name := Id.run do
  let mut targets := targets
  -- Scoped registrations can be inactive until a later `open scoped`.
  for entry in prependedEntries old.newEntries new.newEntries do
    let rule := match entry with
      | .global rule | .scoped _ rule => rule
    match rule with
    | .thm thm => targets := pushSimpRuleTargets targets thm
    | .toUnfold name => targets := targets.push name
    | .toUnfoldThms name thms => targets := targets.push name ++ thms
  -- Local registrations can replace a rule's priority or phase without changing its origin.
  let oldActive := (old.stateStack.head?.map (·.state)).getD {}
  let newActive := (new.stateStack.head?.map (·.state)).getD {}
  targets := activeSimpRuleTargets oldActive.pre newActive.pre targets
  targets := activeSimpRuleTargets oldActive.post newActive.post targets
  targets := foldMapEntryChanges oldActive.toUnfoldThms newActive.toUnfoldThms targets
    fun targets name previous thms => if previous == some thms then targets else targets.push name ++ thms
  targets := targets ++ addedMapKeys oldActive.toUnfold.set newActive.toUnfold.set
  targets := targets ++ (addedMapKeys oldActive.erased.set newActive.erased.set).map Origin.key
  return targets ++ (addedMapKeys newActive.erased.set oldActive.erased.set).map Origin.key

private unsafe def simpRegistrationTargetsFast (ext : SimpExtension) (before after : Environment)
    (targets : Array Name) : Array Name :=
  let old := ext.ext.getState (asyncMode := .local) before
  let new := ext.ext.getState (asyncMode := .local) after
  if ptrEq old new then targets else simpStateTargets old new targets

@[implemented_by simpRegistrationTargetsFast]
private def simpRegistrationTargets (ext : SimpExtension) (before after : Environment)
    (targets : Array Name) : Array Name :=
  simpStateTargets (ext.ext.getState (asyncMode := .local) before)
    (ext.ext.getState (asyncMode := .local) after) targets

-- Walk command elaboration only. A tactic or term's info does not establish a source command.
private partial def elaboratedReplayCommand : InfoTree → Bool
  | .context _ tree => elaboratedReplayCommand tree
  | .node (.ofCommandInfo command) children =>
    let stx := command.stx
    if stx.isOfKind ``Parser.Command.attribute || stx.isOfKind ``Parser.Command.«export» then true
    else if stx.isOfKind ``Parser.Command.declaration then false
    -- An explicit attribute prefix of a declaration has only command-local scope.
    else if stx.isOfKind ``Parser.Command.in && stx[0].isOfKind ``Parser.Command.attribute &&
        (innerCommand stx).isOfKind ``Parser.Command.declaration then false
    else children.any elaboratedReplayCommand
  | .node (.ofMacroExpansionInfo _) children => children.any elaboratedReplayCommand
  | _ => false

private def preservesSourceScope (cmd : CmdInfo) (infos : Array (ContextInfo × Info)) : Bool := Id.run do
  let changesContext (stx : Syntax) :=
    isScopingCommand stx || (innerCommand stx).isOfKind ``Parser.Command.«export»
  if cmd.scopeChanged || changesContext cmd.stx then return true
  -- Command elaborators can leave scoped notation active without changing the command scope stack.
  if !sameActiveParserScopes (activeParserScopes cmd.envBefore) (activeParserScopes cmd.envAfter) then
    return true
  let mut expanded := #[cmd.stx]
  for (_, info) in infos do
    -- Track only expansions of commands emitted by the outer macro.
    if let .ofMacroExpansionInfo expansion := info then
      -- Lean may wrap a declaration or an `in` command in a temporary scope.
      if [``Parser.Command.declaration, ``Parser.Command.in].contains expansion.stx.getKind then continue
      if let some i := expanded.findIdx? (· == expansion.stx) then
        let commands := unpackCommands expansion.output
        if commands.any changesContext then return true
        expanded := expanded.eraseIdxIfInBounds i ++ commands
  -- A custom command can call `elabCommand` directly, without emitting a macro expansion.
  return cmd.trees.any elaboratedReplayCommand

/-- Earlier commands needed to replay each source command. Compute this once
per full extraction, including references erased from the kernel expression. -/
def sourceDependencies (p : Processed) (cancelTk? : Option IO.CancelToken := none) : IO ExtractionIndex := do
  let mut deps := #[]
  let mut producer : Std.HashMap Name Nat := {}
  let mut namespaceProducer : Std.HashMap Name Nat := {}
  let mut scopeCommands := #[]
  for cmd in p.cmds do
    checkCancellation cancelTk?
    let infos := allInfos cmd
    let mut refs := (addedAliasTargets cmd.envBefore cmd.envAfter).toArray
    for ext in p.simpExtensions do
      refs := simpRegistrationTargets ext cmd.envBefore cmd.envAfter refs
    scopeCommands := scopeCommands.push (!refs.isEmpty || preservesSourceScope cmd infos)
    let constants := cmd.newConsts.map (fun n => (n, cmd.envAfter)) ++ cmd.exampleEnv?.toList.toArray
    for (n, env) in constants do
      if let some ci := env.find? n then
        refs := refs ++ ci.type.getUsedConstants
        if let some v := constValue? ci then refs := refs ++ v.getUsedConstants
    let mut required : Std.HashSet Nat := {}
    for n in refs do
      if let some i := producer[n]? then required := required.insert i
    unless producer.isEmpty && namespaceProducer.isEmpty do
      for opened in sourceOpens cmd do
        for ns in opened.namespaces do
          if let some i := namespaceProducer[ns]? then required := required.insert i
        for selector in opened.selectors do
          for (_, name) in selector.targets do
            if let some i := producer[name]? then required := required.insert i
    for (ctx, info) in infos do
      match info with
      | .ofTermInfo ti =>
        unless producer.isEmpty do
          -- Tactics can elaborate terms whose implicit arguments never enter the proof.
          let expr := if ti.expr.hasMVar then (instantiateMVarsCore ctx.mctx ti.expr).1 else ti.expr
          required := expr.foldConsts required fun name needed =>
            match producer[name]? with
            | some i => needed.insert i
            | none => needed
      | .ofCommandInfo command =>
        for ns in usedNamespaces ctx command.stx do
          if let some i := namespaceProducer[ns]? then required := required.insert i
      | _ => pure ()
    deps := deps.push required.toArray
    for n in cmd.newConsts do
      producer := producer.insert n cmd.index
      -- A qualified definition can introduce a namespace without a namespace command.
      let mut ns := n.getPrefix
      while !ns.isAnonymous && !cmd.envBefore.isNamespace ns do
        namespaceProducer := namespaceProducer.insert ns cmd.index
        ns := ns.getPrefix
  return { producer, commandDeps := deps, scopeCommands }

/-- Reproduce the selected command in its original context. Dependencies precede
their consumers, so a single backwards pass collects the transitive closure. -/
def selfContained (p : Processed) (d : Decl) (localDeps : Array Name)
    (index : ExtractionIndex) : String := Id.run do
  let cmds := p.cmds.extract 0 (d.cmd.index + 1)
  let mut needed : Std.HashSet Nat := ({} : Std.HashSet Nat).insert d.cmd.index
  for n in localDeps do
    if let some i := index.producer[n]? then needed := needed.insert i
  for cmd in cmds.reverse do
    if needed.contains cmd.index || index.scopeCommands[cmd.index]! then
      needed := needed.insert cmd.index
      for i in index.commandDeps[cmd.index]! do needed := needed.insert i
  let header := trim (byteSlice p.content 0 p.bodyPos.idx)
  let mut parts := if header.isEmpty then #[] else #[header]
  for cmd in cmds do
    if needed.contains cmd.index then
      parts := parts.push (stxText p.content cmd.stx)
  let tokens := Parser.getTokenTable d.cmd.envAfter
  for h in d.cmd.scopeHeadersAfter.take d.cmd.scopeDepthAfter do
    parts := parts.push (if h.isEmpty then "end" else "end " ++ nameInSource (Name.mkSimple h) tokens)
  return "\n\n".intercalate parts.toList

private def signatureText (source : String) (decl : SynDecl) : String :=
  match decl.body? with
  | some body =>
    match decl.core.getPos?, body.getPos? with
    | some beginPos, some endPos => trim (sliceStr source beginPos endPos)
    | _, _ => stxText source decl.core
  | none => stxText source decl.core

/-- Render the expanded declaration for inspection. Its replayable source still uses the
original command and its scope, including the macro's hygiene. -/
private def generatedDeclText (p : Processed) (d : Decl) : IO (String × String) := do
  let expanded := d.syn.decl.rewriteBottomUp fun stx =>
    match stx with
    | .ident info raw name pre => .ident info raw name.eraseMacroScopes pre
    | other => other
  let rendered ← try
    some <$> runMetaIn d.env p.opts (do return (← PrettyPrinter.ppCategory `command expanded).pretty)
  catch _ =>
    pure none
  let some text := rendered | return (stxText p.content d.cmd.stx, "")
  let signature := do
    let parsed ← (Parser.runParserCategory d.env `command text).toOption
    let decl ← (declsInCommand 0 parsed)[0]?
    return signatureText text decl
  return (text, signature.getD "")

/-- Build the document of one declaration. -/
def documentOf (p : Processed) (decls : Array Decl) (d : Decl) (o : ExtractOptions)
    (restricted : Bool) (deprecatedMessages : Bool) (index? : Option ExtractionIndex := none)
    (generatedAliases : Std.HashMap Name Name := {}) (cancelTk? : Option IO.CancelToken := none) : IO Json := do
  let fm := p.inputCtx.fileMap
  let src := p.content
  let env := d.env
  let lineStart := (fm.toPosition (if d.generated then d.cmd.startPos else d.syn.startPos)).line
  let lineEnd := (fm.toPosition (if d.generated then d.cmd.endPos else d.syn.endPos)).line
  let ci? := d.name?.bind env.find?
  let mut fields : Array (String × Json) := #[
    ("kind", d.syn.kind), ("index", d.cmd.index), ("line_pos", lineStart), ("end_line_pos", lineEnd)]
  -- Dependencies.
  let (lt, et) := match ci? with
    | some ci => splitConsts env ci.type
    | none => (#[], #[])
  let bodyElaborated := o.elaborate && (o.elaborateProofs || !d.syn.isTheorem)
  let value? := if bodyElaborated then ci?.bind constValue? else none
  let (lv, ev) := match value? with
    | some v => splitConsts env v
    | none => (#[], #[])
  let (ls, es) := if o.elaborate then syntacticDeps d else syntacticDepsUnelaborated d
  let isSorry := bodyElaborated && d.directlyUsesSorry
  let localNames (names : Array Name) := names.map fun name => generatedAliases.getD name name
  fields := fields ++ #[
    ("is_sorry", toJson isSorry),
    ("local_type_dependencies", toJson (localNames lt)), ("local_value_dependencies", toJson (localNames lv)),
    ("external_type_dependencies", toJson et), ("external_value_dependencies", toJson ev),
    ("local_syntactic_dependencies", toJson (localNames ls)), ("external_syntactic_dependencies", toJson es)]
  let full := o.elaborate && !o.dependenciesOnly
  let (declText, signature) ←
    if full && d.generated then generatedDeclText p d
    else pure (stxText src d.syn.decl, signatureText src d.syn)
  let (typeStr, typeHash, unfoldedHash, typeDepth, termDepth) ← match ci? with
    | some ci =>
      if full then
        let s ← runMetaIn env (mergeOptions p.opts o.ppOptions) do
          return (← ppExpr (annotateNumeralTypes ci.type)).pretty
        -- Bound universe names, like term binder names, are local to the declaration.
        let levels := (List.range ci.levelParams.length).map fun i => Level.param (.num .anonymous i)
        let hashType := ci.instantiateTypeLevelParams levels
        let u ← unfoldedTypeHash env hashType
        pure (s, some hashType.hash.toUInt32, some u, ci.type.approxDepth.toNat,
          (value?.map (·.approxDepth.toNat)).getD 0)
      else pure ("", none, none, 0, 0)
    | none => pure ("", none, none, 0, 0)
  let bodyStx := d.syn.body?.getD Syntax.missing
  let counts := if full then tacticCounts d.cmd.envAfter bodyStx else #[]
  let proofLength := counts.foldl (fun n (_, c) => n + c) 0
  let messages := (p.cmds[d.cmd.index]?.getD d.cmd).messages.filter fun m =>
    let pos := fm.ofPosition m.pos
    d.syn.containsPos pos && (!d.generated || !decls.any fun peer =>
      peer.cmd.index == d.cmd.index && peer.name? != d.name? && peer.syn.containsPos pos)
  let declMsgs ← bucketMessages messages cancelTk?
  let emptyMsgs : Msgs := {}
  let content ← if full && !restricted && o.elaborateProofs then do
    let index ← match index? with | some i => pure i | none => sourceDependencies p
    pure (selfContained p d (lt ++ lv) index)
  else pure ""
  fields := fields ++ #[
    ("declaration", if full then Json.str declText else ""),
    ("content", content),
    ("tokens", if full then toJson (tokensOf d.syn.decl) else toJson (#[] : Array String)),
    ("signature", if full then Json.str signature else ""),
    ("type", typeStr),
    ("type_hash", match typeHash with | some h => Json.num h.toNat | none => Json.null),
    ("unfolded_type_hash", match unfoldedHash with | some h => Json.num h.toNat | none => Json.null),
    ("type_depth", typeDepth), ("term_depth", termDepth),
    ("proof_length", proofLength),
    ("tactic_counts", Json.mkObj (counts.map fun (k, n) => (k, Json.num n)).toList),
    ("wall_ms", if full then d.cmd.wallMs else 0), ("heartbeats", if full then d.cmd.heartbeats else 0),
    ("declaration_messages", toJson (if full then declMsgs else emptyMsgs)),
    ("theorem_messages", toJson (if full && deprecatedMessages then declMsgs else emptyMsgs))]
  return Json.mkObj fields.toList
where
  /-- Without elaboration, resolve the written identifiers against the imports only. -/
  syntacticDepsUnelaborated (d : Decl) : Array Name × Array Name := Id.run do
    let env := d.cmd.envAfter
    let mut ext := #[]
    for (_, id) in identsOf d.syn.core do
      match resolveGlobalNameCompat env d.cmd.currNamespace d.cmd.openDecls id |>.filter (·.2.isEmpty) with
      | [(c, _)] => if isImportedConstant env c then ext := pushNew ext c
      | _ => pure ()
    return (#[], ext)

/-- Shared implementation of `extract_decls` / `extract_theorems`. -/
def extractImpl (base : BaseEnv) (args : Json) (cancelTk? : Option IO.CancelToken) (theoremsOnlyTool : Bool) : EngineM Json := do
  let t0 ← tryIO nowMs
  let content ← Args.str args "content"
  let common ← CommonArgs.parse args
  let names? ← Args.strList? args "names"
  let indices? ← Args.intList? args "indices"
  let elaborateProofs ← if theoremsOnlyTool then pure true else Args.bool args "elaborate_proofs" true
  let dependenciesOnly ← if theoremsOnlyTool then pure false else Args.bool args "dependencies_only" false
  let elaborate ← if theoremsOnlyTool then pure true else Args.bool args "elaborate" true
  let o : ExtractOptions := {
    names? := names?, indices? := indices?, elaborateProofs := elaborateProofs,
    dependenciesOnly := dependenciesOnly, elaborate := elaborate, theoremsOnly := theoremsOnlyTool,
    ppOptions := common.ppOptions }
  let mut cfg := { (common.toConfig cancelTk?) with elaborateExamples := true, elaborate }
  let mut tool : Msgs := {}
  let sel : Selection := { names?, indices?, theoremsOnly := theoremsOnlyTool }
  if sel.isActive then
    tool := tool.warning "names/indices given: documents cover the selection and each document's `content` is empty"
  if !elaborateProofs then
    cfg := { cfg with skipProofs := .all, skipExpandedProofs := .all }
    tool := tool.warning "elaborate_proofs=false: theorem proofs were replaced by sorry; proof-dependent fields are empty or incomplete"
  if dependenciesOnly then
    tool := tool.warning "dependencies_only=true: only kinds, positions and dependency lists are populated"
  if !elaborate then
    tool := tool.warning "elaborate=false: the file was only parsed; only kinds, positions and syntactic dependencies are populated"
  let { processed := p, declarations := decls, generatedAliases, .. } ←
    processDeclarations base cfg content sel common.timeoutSeconds (allowReportedInstances := !theoremsOnlyTool)
  let chosen := decls.filter fun d => d.selectable theoremsOnlyTool && d.syn.kind != "unknown"
  tryLeanIO common.timeoutSeconds do
    let index? ← if !sel.isActive && elaborate && elaborateProofs && !dependenciesOnly then
      some <$> sourceDependencies p cancelTk?
    else pure none
    let mut docs : Array (String × Json) := #[]
    for d in chosen do
      checkCancellation cancelTk?
      let doc ← documentOf p decls d o sel.isActive theoremsOnlyTool index? generatedAliases cancelTk?
      docs := docs.push (toString d.userName, doc)
    checkCancellation cancelTk?
    let fields ← baseResponse p tool t0 #[("parse_ms", p.elabMs)] cancelTk?
    return Json.mkObj <| fields.toList ++ [("documents", Json.mkObj docs.toList)]

def extractDecls : Tool := fun base args tk => extractImpl base args tk false
def extractTheorems : Tool := fun base args tk => extractImpl base args tk true

end EurekaEngine
