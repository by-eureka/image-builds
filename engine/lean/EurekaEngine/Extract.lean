/-
Eureka Engine: `extract_decls`, `extract_theorems` and `extract_proof_states`.
-/
import Lean
import EurekaEngine.Compat
import EurekaEngine.Util
import EurekaEngine.Frontend
import EurekaEngine.Decls
import EurekaEngine.Check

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

private def resolveSourceNamespace (env : Environment) (currNamespace : Name)
    (openDecls : List OpenDecl) (id : Ident) : List Name :=
  match id.raw with
  | .ident _ _ name pre =>
    let resolved := pre.filterMap fun
      | .namespace ns => some ns
      | _ => none
    if resolved.isEmpty then ResolveName.resolveNamespace env currNamespace openDecls name else resolved
  | _ => []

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

/-- Resolve an opening and update the namespace lookup for its body. Lean resolves a list
of simple openings left to right. Scoped and explicit opens do not change namespace lookup. -/
private def enterOpen (env : Environment) (currNamespace : Name) (opens : List OpenDecl)
    (decl : TSyntax ``Parser.Command.openDecl) : List Name × List OpenDecl :=
  let resolve := resolveSourceNamespace env currNamespace
  match decl with
  | `(Parser.Command.openDecl| $nss*) =>
    nss.foldl (init := ([], opens)) fun (used, current) id =>
      let found := resolve current id
      (used ++ found, found.foldl (fun scope ns => .simple ns [] :: scope) current)
  | `(Parser.Command.openDecl| scoped $nss*) => (nss.toList.flatMap (resolve opens), opens)
  | `(Parser.Command.openDecl| $ns hiding $ids*) =>
    let found := resolve opens ns
    let hidden := (ids.map (·.getId)).toList
    (found, found.foldl (fun scope ns => .simple ns hidden :: scope) opens)
  | `(Parser.Command.openDecl| $ns ($_ids*)) => (resolve opens ns, opens)
  | `(Parser.Command.openDecl| $ns renaming $[$_froms -> $_tos],*) => (resolve opens ns, opens)
  | _ => ([], opens)

/-- Term-local opens may be absent from the info tree. Walk the source syntax with its
lexical opens, entering a qualified declaration's namespace before resolving its proof. -/
private partial def proofNamespaces (cmd : CmdInfo) : List Name :=
  let namespaces : Std.HashMap Nat Name :=
    (declsInCommand cmd.index cmd.stx).foldl (init := {}) fun known decl =>
      match decl.shortName? with
      | some name =>
        let ns := (qualifyDeclName cmd.currNamespace name).getPrefix
        if ns == cmd.currNamespace then known else known.insert decl.startPos.idx ns
      | none => known
  visit cmd.envBefore namespaces cmd.currNamespace cmd.openDecls cmd.stx []
where
  visit (env : Environment) (namespaces : Std.HashMap Nat Name) (currNamespace : Name)
      (opens : List OpenDecl) (stx : Syntax) (used : List Name) : List Name :=
    let currNamespace := (stx.getPos?.bind fun pos => namespaces[pos.idx]?).getD currNamespace
    if stx.isOfKind ``Parser.Command.in && stx[0].isOfKind ``Parser.Command.open then
      let (_, scope) := enterOpen env currNamespace opens ⟨stx[0][1]⟩
      visit env namespaces currNamespace scope stx[2] used
    else if stx.isOfKind ``Parser.Term.open || stx.isOfKind ``Parser.Tactic.open then
      let (found, scope) := enterOpen env currNamespace opens ⟨stx[1]⟩
      visit env namespaces currNamespace scope stx[3] (found ++ used)
    else
      stx.getArgs.foldl (fun found child => visit env namespaces currNamespace opens child found) used

/-- Lean elaborates each child of a null node returned by a command macro. -/
private partial def unpackCommands (stx : Syntax) : Array Syntax :=
  if stx.isOfKind nullKind then stx.getArgs.flatMap unpackCommands else #[stx]

private def preservesSourceScope (cmd : CmdInfo) (infos : Array (ContextInfo × Info)) : Bool := Id.run do
  let changesContext (stx : Syntax) :=
    isScopingCommand stx || (innerCommand stx).isOfKind ``Parser.Command.«export»
  if cmd.scopeChanged || changesContext cmd.stx then return true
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
  return false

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
    scopeCommands := scopeCommands.push (preservesSourceScope cmd infos)
    let mut refs : Array Name := #[]
    let constants := cmd.newConsts.map (fun n => (n, cmd.envAfter)) ++ cmd.exampleEnv?.toList.toArray
    for (n, env) in constants do
      if let some ci := env.find? n then
        refs := refs ++ ci.type.getUsedConstants
        if let some v := constValue? ci then refs := refs ++ v.getUsedConstants
    let mut required : Std.HashSet Nat := {}
    for n in refs do
      if let some i := producer[n]? then required := required.insert i
    if !namespaceProducer.isEmpty then
      for ns in proofNamespaces cmd do
        if let some i := namespaceProducer[ns]? then required := required.insert i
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

/-! ## extract_proof_states -/

/-- Byte offsets of the end of each line (1-based line index in the result's position). -/
def lineEnds (src : String) : Array Nat := Id.run do
  let bytes := src.toUTF8
  let mut out := #[]
  for i in [:bytes.size] do
    if bytes[i]! == 10 then
      let endPos := if i > 0 && bytes[i - 1]! == 13 then i - 1 else i
      out := out.push endPos
  if bytes.size == 0 || bytes[bytes.size - 1]! != 10 then out := out.push bytes.size
  return out

def extractProofStates : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let content ← Args.str args "content"
  let common ← CommonArgs.parse args
  let p ← runProcess base (common.toConfig cancelTk?) content common.timeoutSeconds
  tryLeanIO common.timeoutSeconds do
    let fm := p.inputCtx.fileMap
    let ends := lineEnds p.content
    let cap := 10000000
    let mut states : Array Json := #[]
    let mut total := 0
    let mut truncated := false
    let mut tool : Msgs := {}
    let mut cmdIndex := 0
    for i in [:ends.size] do
      checkCancellation cancelTk?
      let line := i + 1
      let hover : RawPos := RawPos.ofIdx ends[i]!
      while true do
        let some next := p.cmds[cmdIndex + 1]? | break
        if hover.idx < next.startPos.idx then break
        cmdIndex := cmdIndex + 1
      let some cmd := p.cmds[cmdIndex]? | break
      -- The editor can show goals throughout whitespace and comments after the last tactic.
      let stop := (cmd.stx.getTrailingTailPos?.getD cmd.endPos).idx
      if hover.idx < cmd.startPos.idx || hover.idx > stop then continue
      let results := cmd.trees.toList.flatMap (·.goalsAt? fm hover)
      if results.isEmpty then continue
      let blocks ← results.filterMapM fun r => do
        checkCancellation cancelTk?
        let goals := if r.useAfter then r.tacticInfo.goalsAfter else r.tacticInfo.goalsBefore
        if goals.isEmpty then return none
        let ctx := { r.ctxInfo with mctx := if r.useAfter then r.tacticInfo.mctxAfter else r.tacticInfo.mctxBefore }
        return some (← ppGoals ctx goals common.ppOptions)
      let text := if blocks.isEmpty then "no goals" else "\n".intercalate blocks
      if total + text.length > cap then
        truncated := true
        tool := tool.warning s!"proof_states truncated at line {line}: the 10,000,000-character cap was reached"
        break
      total := total + text.length
      states := states.push (Json.mkObj [("line", line), ("proof_state", text)])
    checkCancellation cancelTk?
    let fields ← baseResponse p tool t0 #[("parse_ms", p.elabMs)] cancelTk?
    return Json.mkObj <| fields.toList ++ [("proof_states", Json.arr states), ("truncated", truncated)]

end EurekaEngine
