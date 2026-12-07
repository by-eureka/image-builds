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
  -- Position → constant, from term infos whose syntax is an identifier.
  let mut byPos : Std.HashMap Nat Name := {}
  for (_, ti) in termInfos d.cmd do
    if ti.stx.isIdent then
      if let .const c _ := ti.expr.getAppFn then
        if let some p := ti.stx.getPos? then
          byPos := byPos.insert p.idx c
  let mut loc := #[]
  let mut ext := #[]
  let idents := identsOf d.syn.core
  for (p, id) in idents do
    let c? : Option Name :=
      match byPos.get? p.idx with
      | some c => some c
      | none =>
        match resolveGlobalNameCompat env d.cmd.currNamespace d.cmd.openDecls id |>.filter (·.2.isEmpty) with
        | [(c, _)] => some c
        | _ => none
    if let some c := c? then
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

/-- Earlier commands needed to replay each source command. Compute this once
per full extraction, including references erased from the kernel expression. -/
def sourceDependencies (p : Processed) : ExtractionIndex := Id.run do
  let mut deps := #[]
  let mut producer : Std.HashMap Name Nat := {}
  let mut namespaceProducer : Std.HashMap Name Nat := {}
  for cmd in p.cmds do
    let mut refs : Array Name := #[]
    let constants := cmd.newConsts.map (fun n => (n, cmd.envAfter)) ++ cmd.exampleEnv?.toList.toArray
    for (n, env) in constants do
      if let some ci := env.find? n then
        refs := refs ++ ci.type.getUsedConstants
        if let some v := constValue? ci then refs := refs ++ v.getUsedConstants
    for (_, ti) in termInfos cmd do
      if let .const c _ := ti.expr.getAppFn then refs := refs.push c
    let mut required : Std.HashSet Nat := {}
    for n in refs do
      if let some i := producer[n]? then required := required.insert i
    let inner := innerCommand cmd.stx
    if inner.isOfKind ``Parser.Command.open || inner.isOfKind ``Parser.Command.«export» then
      for (_, id) in identsOf inner do
        for ns in ResolveName.resolveNamespace cmd.envBefore cmd.currNamespace cmd.openDecls id do
          if let some i := namespaceProducer[ns]? then required := required.insert i
    deps := deps.push required.toArray
    for n in cmd.newConsts do
      producer := producer.insert n cmd.index
      -- A qualified definition can introduce a namespace without a namespace command.
      let mut ns := n.getPrefix
      while !ns.isAnonymous && !cmd.envBefore.isNamespace ns do
        namespaceProducer := namespaceProducer.insert ns cmd.index
        ns := ns.getPrefix
  return { producer, commandDeps := deps }

/-- Reproduce the selected command in its original context. Dependencies precede
their consumers, so a single backwards pass collects the transitive closure. -/
def selfContained (p : Processed) (_decls : Array Decl) (d : Decl) (localDeps : Array Name)
    (index : ExtractionIndex := sourceDependencies p) : String := Id.run do
  let cmds := p.cmds.extract 0 (d.cmd.index + 1)
  let mut needed : Std.HashSet Nat := ({} : Std.HashSet Nat).insert d.cmd.index
  for n in localDeps do
    if let some i := index.producer[n]? then needed := needed.insert i
  for cmd in cmds.reverse do
    if needed.contains cmd.index || isScopingCommand cmd.stx || (innerCommand cmd.stx).isOfKind ``Parser.Command.«export» then
      needed := needed.insert cmd.index
      for i in index.commandDeps[cmd.index]! do needed := needed.insert i
  let header := trim (byteSlice p.content 0 p.bodyPos.idx)
  let mut parts := if header.isEmpty then #[] else #[header]
  let mut scopes : Array String := #[]
  for cmd in cmds do
    if needed.contains cmd.index then
      parts := parts.push (stxText p.content cmd.stx)
      scopes := scopes.extract 0 (cmd.scopeDepthAfter - cmd.openedScopeHeaders.size) ++ cmd.openedScopeHeaders
  for h in scopes.reverse do
    parts := parts.push (if h.isEmpty then "end" else "end " ++ (Name.mkSimple h).toString)
  return "\n\n".intercalate parts.toList

/-- Build the document of one declaration. -/
def documentOf (p : Processed) (decls : Array Decl) (d : Decl) (o : ExtractOptions)
    (restricted : Bool) (deprecatedMessages : Bool) (index? : Option ExtractionIndex := none) : IO Json := do
  let fm := p.inputCtx.fileMap
  let src := p.content
  let env := d.env
  let lineStart := (fm.toPosition d.syn.startPos).line
  let lineEnd := (fm.toPosition d.syn.endPos).line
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
  let isSorry := match d.name? with
    | some n => bodyElaborated && constUsesSorry env n (d.cmd.newConsts ++ (if d.syn.kind == "example" then #[n] else #[]))
    | none => false
  fields := fields ++ #[
    ("is_sorry", isSorry),
    ("local_type_dependencies", toJson lt), ("local_value_dependencies", toJson lv),
    ("external_type_dependencies", toJson et), ("external_value_dependencies", toJson ev),
    ("local_syntactic_dependencies", toJson ls), ("external_syntactic_dependencies", toJson es)]
  let full := o.elaborate && !o.dependenciesOnly
  let declText := stxText src d.syn.decl
  let signature := match d.syn.body? with
    | some body =>
      match d.syn.core.getPos?, body.getPos? with
      | some b, some e => trim (sliceStr src b e)
      | _, _ => stxText src d.syn.core
    | none => stxText src d.syn.core
  let (typeStr, typeHash, unfoldedHash, typeDepth, termDepth) ← match ci? with
    | some ci =>
      if full then
        let s ← runMetaIn env (mergeOptions p.opts o.ppOptions) do return (← ppExpr ci.type).pretty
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
  let declMsgs ← bucketMessages <| d.cmd.messages.filter fun m =>
    let pos := fm.ofPosition m.pos
    d.syn.containsPos pos
  let emptyMsgs : Msgs := {}
  let content :=
    if full && !restricted && o.elaborateProofs then
      let index := match index? with | some i => i | none => sourceDependencies p
      selfContained p decls d (lt ++ lv) index
    else ""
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
  let (cfg', only?) ← applySelection base cfg content sel
  cfg := cfg'
  if only?.isSome then
    tool := tool.warning "names/indices given: unselected declarations were not elaborated, so `content` is empty and messages reflect only the selected declarations"
  if !elaborateProofs then
    cfg := { cfg with skipProofs := .all }
    tool := tool.warning "elaborate_proofs=false: theorem proofs were replaced by sorry; proof-dependent fields are empty or incomplete"
  if dependenciesOnly then
    tool := tool.warning "dependencies_only=true: only kinds, positions and dependency lists are populated"
  if !elaborate then
    tool := tool.warning "elaborate=false: the file was only parsed; only kinds, positions and syntactic dependencies are populated"
  let p ← runProcess base cfg content common.timeoutSeconds
  let p := restrictToSelection p only?
  let decls ← tryIO (collectDecls p)
  let chosen := decls.filter fun d =>
    (!theoremsOnlyTool || d.syn.isTheorem) && d.syn.kind != "unknown" &&
    (match only? with | some only => only.contains d.cmd.index | none => true)
  let index? := if only?.isNone && elaborate && elaborateProofs && !dependenciesOnly then some (sourceDependencies p) else none
  let mut docs : Array (String × Json) := #[]
  for d in chosen do
    let doc ← tryIO (documentOf p decls d o only?.isSome theoremsOnlyTool index?)
    docs := docs.push (toString d.userName, doc)
  let t1 ← tryIO nowMs
  let fields ← tryIO <| baseResponse p tool #[("parse_ms", p.elabMs), ("total_ms", t1 - t0)]
  return Json.mkObj <| fields.toList ++ [("documents", Json.mkObj docs.toList)]

def extractDecls : Tool := fun base args tk => extractImpl base args tk false
def extractTheorems : Tool := fun base args tk => extractImpl base args tk true

/-! ## extract_proof_states -/

/-- Byte offsets of the end of each line (1-based line index in the result's position). -/
def lineEnds (src : String) : Array Nat := Id.run do
  let bytes := src.toUTF8
  let mut out := #[]
  for i in [:bytes.size] do
    if bytes[i]! == 10 then out := out.push i
  if bytes.size == 0 || bytes[bytes.size - 1]! != 10 then out := out.push bytes.size
  return out

def extractProofStates : Tool := fun base args cancelTk? => do
  let t0 ← tryIO nowMs
  let content ← Args.str args "content"
  let common ← CommonArgs.parse args
  let p ← runProcess base (common.toConfig cancelTk?) content common.timeoutSeconds
  let fm := p.inputCtx.fileMap
  let ends := lineEnds p.content
  let cap := 10000000
  let mut states : Array Json := #[]
  let mut total := 0
  let mut truncated := false
  let mut tool : Msgs := {}
  for i in [:ends.size] do
    let line := i + 1
    let hover : RawPos := RawPos.ofIdx ends[i]!
    -- Which command holds this position?
    let some cmd := p.cmds.find? fun c => c.startPos.idx ≤ hover.idx && hover.idx ≤ c.endPos.idx + 1 | continue
    let mut results : List GoalsAtResult := []
    for t in cmd.trees do
      results := results ++ t.goalsAt? fm hover
    let r :: _ := results | continue
    let goals := if r.useAfter then r.tacticInfo.goalsAfter else r.tacticInfo.goalsBefore
    let ctx := { r.ctxInfo with mctx := if r.useAfter then r.tacticInfo.mctxAfter else r.tacticInfo.mctxBefore }
    let text ← tryIO (ppGoals ctx goals common.ppOptions)
    if total + text.length > cap then
      truncated := true
      tool := tool.warning s!"proof_states truncated at line {line}: the 10,000,000-character cap was reached"
      break
    total := total + text.length
    states := states.push (Json.mkObj [("line", line), ("proof_state", text)])
  let t1 ← tryIO nowMs
  let fields ← tryIO <| baseResponse p tool #[("parse_ms", p.elabMs), ("total_ms", t1 - t0)]
  return Json.mkObj <| fields.toList ++ [("proof_states", Json.arr states), ("truncated", truncated)]

end EurekaEngine
