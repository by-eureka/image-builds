/-
Eureka Engine: declarations.

Finding the declarations in a processed file (through `in` wrappers and `mutual`
blocks), resolving their constant names, validating them (sorry, axioms, unsafe)
and reading goals out of the info trees.
-/
import Lean
import EurekaEngine.Compat
import EurekaEngine.Util
import EurekaEngine.Frontend

open Lean Elab

namespace EurekaEngine

/-! ## Syntactic shape -/

/-- One declaration inside a command, as syntax. -/
structure SynDecl where
  cmdIndex : Nat
  /-- The whole command, including `set_option … in` / `open … in` wrappers. -/
  cmd : Syntax
  /-- The `declaration` (or `lemma`) node: modifiers plus the declaration core. -/
  decl : Syntax
  /-- The declaration core (`theorem …`, `def …`, …). -/
  core : Syntax
  kind : String
  isTheorem : Bool
  modifiers : Syntax
  declId? : Option Syntax
  /-- The signature node (`declSig` or `optDeclSig`), if the kind has one. -/
  sig? : Option Syntax
  /-- The body node (`declVal`), if the kind has one. -/
  body? : Option Syntax
  isPrivate : Bool
  isProtected : Bool
deriving Inhabited

namespace SynDecl

/-- The short name written in the `declId`, if any. -/
def shortName? (d : SynDecl) : Option Name :=
  d.declId?.map fun id => id[0].getId

/-- Start position of the declaration (modifiers included). -/
def startPos (d : SynDecl) : RawPos := d.decl.getPos?.getD (d.cmd.getPos?.getD 0)

/-- End position of the declaration. -/
def endPos (d : SynDecl) : RawPos := d.decl.getTailPos?.getD (d.cmd.getTailPos?.getD 0)

/-- Does `[b, e)` fall inside the declaration? -/
def containsRange (d : SynDecl) (b e : RawPos) : Bool :=
  d.startPos.idx ≤ b.idx && e.idx ≤ d.endPos.idx

/-- Does the declaration contain this position? -/
def containsPos (d : SynDecl) (p : RawPos) : Bool :=
  d.startPos.idx ≤ p.idx && p.idx ≤ d.endPos.idx

end SynDecl

private def visibilityOf (mods : Syntax) : Bool × Bool := Id.run do
  -- declModifiers: docComment? attributes? visibility? noncomputable? unsafe? partial?
  if mods.getNumArgs < 3 then return (false, false)
  let vis := mods[2]
  if vis.getNumArgs == 0 then return (false, false)
  let k := vis[0].getKind
  return (k == ``Parser.Command.private, k == ``Parser.Command.protected)

private def optional? (stx : Syntax) : Option Syntax :=
  if stx.isMissing || (stx.getKind == nullKind && stx.getNumArgs == 0) then none
  else if stx.getKind == nullKind then some stx[0] else some stx

/-- Interpret a `declaration` node (or a Mathlib `lemma` node). -/
def synDeclOf (cmdIndex : Nat) (cmd decl : Syntax) : Option SynDecl := do
  let mods := decl[0]
  let core := decl[1]
  let (isPrivate, isProtected) := visibilityOf mods
  let k := core.getKind
  let mk (kind : String) (isTheorem : Bool) (declId? sig? body? : Option Syntax) : SynDecl :=
    { cmdIndex, cmd, decl, core, kind, isTheorem, modifiers := mods, declId?, sig?, body?, isPrivate, isProtected }
  if k == ``Parser.Command.theorem then
    return mk "theorem" true (some core[1]) (some core[2]) (some core[3])
  else if k == ``Parser.Command.definition then
    return mk "def" false (some core[1]) (some core[2]) (some core[3])
  else if k == ``Parser.Command.abbrev then
    return mk "abbrev" false (some core[1]) (some core[2]) (some core[3])
  else if k == ``Parser.Command.opaque then
    return mk "opaque" false (some core[1]) (some core[2]) (optional? core[3])
  else if k == ``Parser.Command.instance then
    return mk "instance" false (optional? core[3]) (some core[4]) (some core[5])
  else if k == ``Parser.Command.axiom then
    return mk "axiom" false (some core[1]) (some core[2]) none
  else if k == ``Parser.Command.example then
    return mk "example" false none (some core[1]) (some core[2])
  else if k == ``Parser.Command.inductive then
    return mk "inductive" false (some core[1]) (some core[2]) none
  else if k.toString.endsWith "coinductive" then
    return mk "inductive" false (some core[1]) (some core[2]) none
  else if k == ``Parser.Command.classInductive then
    return mk "class inductive" false (some core[1]) (some core[2]) none
  else if k == ``Parser.Command.structure then
    let kind := if core[0].isOfKind ``Parser.Command.classTk then "class" else "structure"
    return mk kind false (some core[1]) (some core[2]) none
  else if decl.getKind.toString.endsWith "lemma" && core.getNumArgs ≥ 4 then
    -- `lemma declId declSig declVal`, elaborated as a theorem
    return mk "theorem" true (some core[1]) (some core[2]) (some core[3])
  else
    return mk "unknown" false none none none

/-- The declarations in a command (several for `mutual`). -/
partial def declsInCommand (cmdIndex : Nat) (cmd : Syntax) : Array SynDecl :=
  go cmd
where
  go (stx : Syntax) : Array SynDecl :=
    if stx.isOfKind ``Parser.Command.in then
      go stx[2]
    else if stx.isOfKind ``Parser.Command.mutual then
      stx[1].getArgs.flatMap go
    else if stx.isOfKind ``Parser.Command.declaration then
      match synDeclOf cmdIndex cmd stx with
      | some d => #[d]
      | none => #[]
    else if stx.getKind.toString.endsWith "lemma" && stx.getNumArgs == 2 &&
        stx[1].getNumArgs ≥ 4 && stx[1][0].getAtomVal == "lemma" then
      match synDeclOf cmdIndex cmd stx with
      | some d => #[d]
      | none => #[]
    else #[]

/-- Strip `in` wrappers. -/
partial def innerCommand (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Parser.Command.in then innerCommand stx[2] else stx

/-- Is this a scoping or option command that shapes how later declarations are read
(`namespace`, `section`, `end`, `open`, `variable`, `universe`, `set_option`, …)? -/
def isScopingCommand (stx : Syntax) : Bool :=
  let k := (innerCommand stx).getKind
  k == ``Parser.Command.namespace || k == ``Parser.Command.section || k == ``Parser.Command.end ||
  k == ``Parser.Command.open || k == ``Parser.Command.variable || k == ``Parser.Command.universe ||
  k == ``Parser.Command.set_option || k.toString.endsWith "noncomputableSection" ||
  k == ``Parser.Command.include || k == ``Parser.Command.omit ||
  k.toString.endsWith "attribute" || k.toString.endsWith "notation" || k.toString.endsWith "macro_rules" ||
  k.toString.endsWith "syntax" || k.toString.endsWith "infix" || k.toString.endsWith "infixl" ||
  k.toString.endsWith "infixr" || k.toString.endsWith "prefix" || k.toString.endsWith "postfix" ||
  k.toString.endsWith "elab_rules" || k.toString.endsWith "macro" || k.toString.endsWith "elab" ||
  k == ``Parser.Command.initialize || k.toString.endsWith "declare_syntax_cat"

/-! ## Names -/

/-- Internal/auxiliary names that are never "the" declaration of a command. -/
def isAuxiliaryName (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || env.isConstructor n || isAuxRecursor env n || isNoConfusion env n ||
  isRecCore env n || isCasesOnRecursor env n || (n.getRoot.toString.startsWith "_" && !n.isAnonymous) ||
  (match n with
    | .str _ s => s == "match_1" || s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "_proof" ||
        s == "eq_1" || s.startsWith "eq_" || s == "below" || s == "brecOn" || s == "binductionOn" ||
        s == "recOn" || s == "casesOn" || s == "rec" || s == "ibelow" || s == "noConfusionType" ||
        s == "sizeOf_spec" || s.startsWith "inj" || s.startsWith "_sizeOf" || s.startsWith "_unfold" ||
        s == "mk.injEq" || s == "mk.inj" || s == "mk.sizeOf_spec"
    | _ => false)

/-- The constant introduced by this command under the declaration's written name. -/
def resolveWrittenDecl? (cmd : CmdInfo) (d : SynDecl) (scope : Name := cmd.currNamespace) :
    Option Name := do
  let short ← d.shortName?
  let base := qualifyDeclName scope short
  let candidates := [base, mkPrivateName cmd.envAfter base]
  candidates.find? cmd.newConsts.contains

/-- The constant a declaration defines, by declaration ranges (auto-named instances). -/
def resolveByRanges (p : Processed) (cmd : CmdInfo) (d : SynDecl) : IO (Option Name) := do
  let fm := p.inputCtx.fileMap
  let startPos := fm.toPosition d.startPos
  let corePos := fm.toPosition (d.core.getPos?.getD d.startPos)
  let names ← runMetaIn cmd.envAfter p.opts do
    let mut out : Array Name := #[]
    for n in cmd.newConsts do
      if isAuxiliaryName cmd.envAfter n then continue
      if let some r ← findDeclarationRanges? n then
        if r.range.pos == startPos || r.range.pos == corePos then
          out := out.push n
    return out
  if names.isEmpty then return none
  -- Prefer the shortest name: fields and constructors are longer than the parent.
  let best := names.foldl (fun (b : Name) n => if n.toString.length < b.toString.length then n else b) names[0]!
  return some best

/-- A declaration together with the constant it produced (none for `example`). -/
structure Decl where
  syn : SynDecl
  cmd : CmdInfo
  /-- Full constant name (possibly a private name). -/
  name? : Option Name
  /-- The name used in reports: private prefix stripped; `_example_<line>_<col>` for examples. -/
  userName : Name
  /-- The environment holding the constant: the command's, or the side environment of an `example`. -/
  env : Environment
  /-- Named declarations emitted together by this command, when it emits several. -/
  commandDeclarations : Array Name := #[]
  /-- The declaration was recovered from command elaboration rather than the parsed source. -/
  generated : Bool := false

def Decl.withCommandDeclarations (decls : Array Decl) : Array Decl :=
  if decls.size ≤ 1 then decls
  else
    let names := decls.filterMap (·.name?)
    decls.map fun d => { d with commandDeclarations := names }

/-- Only consider positions written in the macro invocation. -/
def invocationRange (cmd : CmdInfo) (stx : Syntax) : Option (Nat × Nat) := do
  let .original .. := stx.getHeadInfo | none
  let some (.original ..) := stx.getTailInfo? | none
  let start ← stx.getPos?
  let stop ← stx.getTailPos?
  guard (cmd.startPos.idx ≤ start.idx && start.idx < stop.idx && stop.idx ≤ cmd.endPos.idx)
  return (start.idx, stop.idx)

/-- All declarations of a processed file, with resolved names, in source order. -/
def collectDecls (p : Processed) : IO (Array Decl) := do
  let fm := p.inputCtx.fileMap
  let mut out := #[]
  for cmd in p.cmds do
    let mut decls := #[]
    for d in declsInCommand cmd.index cmd.stx do
      if d.kind == "example" then
        let pos := fm.toPosition (d.core.getPos?.getD d.startPos)
        let userName := Name.mkSimple s!"_example_{pos.line}_{pos.column}"
        match cmd.exampleEnv? with
        | some (n, env) => decls := decls.push { syn := d, cmd, name? := some n, userName, env }
        | none => decls := decls.push { syn := d, cmd, name? := none, userName, env := cmd.envAfter }
        continue
      let name? ← match resolveWrittenDecl? cmd d with
        | some n => pure (some n)
        | none => resolveByRanges p cmd d
      let userName ← match name? with
        | some n => pure (userFacingName n)
        | none =>
          let pos := fm.toPosition (d.core.getPos?.getD d.startPos)
          pure <| match d.shortName? with
            | some s => qualifyDeclName cmd.currNamespace s
            | none => Name.mkSimple s!"_decl_{pos.line}_{pos.column}"
      decls := decls.push { syn := d, cmd, name?, userName, env := cmd.envAfter }
    out := out ++ Decl.withCommandDeclarations decls
  return out

/-- Theorem-or-everything view used by `names`/`indices` selection. -/
def Decl.selectable (d : Decl) (theoremsOnly : Bool) : Bool :=
  !theoremsOnly || d.syn.isTheorem

/-- The syntactic name of a declaration before elaboration (for selection): namespace plus
the written name, `_root_` honoured. Instances without a name get `_instance_<line>_<column>`. -/
def syntacticName (fm : FileMap) (currNamespace : Name) (d : SynDecl) : Name :=
  match d.shortName? with
  | some short => qualifyDeclName currNamespace short
  | none =>
    let pos := fm.toPosition (d.core.getPos?.getD d.startPos)
    if d.kind == "example" then Name.mkSimple s!"_example_{pos.line}_{pos.column}"
    else Name.mkSimple s!"_instance_{pos.line}_{pos.column}"

/-! ## Selection by names / indices -/

structure Selection where
  names? : Option (Array String) := none
  indices? : Option (Array Int) := none
  theoremsOnly : Bool := true

def Selection.isActive (s : Selection) : Bool := s.names?.isSome || s.indices?.isSome

structure ResolvedSelection where
  /-- Sorted byte offsets of declaration starts in the processed source. -/
  declarationStarts : Array Nat

def ResolvedSelection.includesStart (selection : ResolvedSelection) (start : RawPos) : Bool :=
  selection.declarationStarts.binSearchContains start.idx (· < ·)

def ResolvedSelection.includes (selection : ResolvedSelection) (d : SynDecl) : Bool :=
  selection.includesStart d.startPos

private def findNamedDecls (pool : Array ((SynDecl × Name) × Nat)) (reportedNames : Std.HashMap Nat Name)
    (accept : Name → Bool) : Array (Nat × Name) :=
  pool.filterMap fun ((decl, written), index) =>
    if let some reported := reportedNames[decl.startPos.idx]?.filter accept then
      some (index, reported)
    else if accept written then some (index, written)
    else none

/-- Resolve names and indices against the source order. Reported names add selectors for the
same declarations. Return input indices so declarations can share a source position. -/
def resolveSelectionIndices (sel : Selection) (decls : Array (SynDecl × Name))
    (reportedNames : Std.HashMap Nat Name := {}) (deferName : Name → Bool := fun _ => false) :
    Except String (Array Nat) := do
  let pool := decls.zipIdx.filter fun ((d, _), _) => !sel.theoremsOnly || d.isTheorem
  let mut chosen := #[]
  if let some names := sel.names? then
    for n in names do
      let target := n.toName
      let exact := findNamedDecls pool reportedNames (· == target)
      -- The rendered keys of hygienic names can contain numeric Name components.
      let exact := if exact.isEmpty then findNamedDecls pool reportedNames (fun name => name.toString == n) else exact
      let found := if exact.isEmpty then
        findNamedDecls pool reportedNames (fun name => nameEndsWith name.eraseMacroScopes target)
        else exact
      if found.size != 1 && deferName target then continue
      if found.isEmpty then
        throw s!"No declaration named '{n}' found"
      if found.size > 1 then
        let cands := ", ".intercalate (found.map (toString ·.2)).toList
        throw s!"Ambiguous name '{n}': matches {cands}"
      chosen := chosen.push found[0]!.1
  if let some idxs := sel.indices? then
    for i in idxs do
      let j : Int := if i < 0 then (pool.size : Int) + i else i
      if j < 0 || j ≥ pool.size then
        throw s!"Index {i} out of range: the file has {pool.size} selectable declarations"
      chosen := chosen.push pool[j.toNat]!.2
  return chosen.qsort

/-- Resolve selectors to the positions used by source-based editing and elaboration. -/
def resolveSelection (sel : Selection) (decls : Array (SynDecl × Name))
    (reportedNames : Std.HashMap Nat Name := {}) (deferName : Name → Bool := fun _ => false) :
    Except String ResolvedSelection := do
  let indices ← resolveSelectionIndices sel decls reportedNames deferName
  let starts := (indices.map fun i => decls[i]!.1.startPos.idx).qsort
  return { declarationStarts := starts }

/-- List declarations from the parse-only pass with their syntactic names. -/
def scannedDecls (p : Processed) : Array (SynDecl × Name) := Id.run do
  let fm := p.inputCtx.fileMap
  let mut out := #[]
  for cmd in p.cmds do
    for d in declsInCommand cmd.index cmd.stx do
      out := out.push (d, syntacticName fm cmd.currNamespace d)
  return out

structure PreparedSelection where
  config : ProcessConfig
  selected? : Option ResolvedSelection := none
  scanned? : Option (Array (SynDecl × Name)) := none

def SynDecl.isAnonymousInstance (decl : SynDecl) : Bool :=
  decl.kind == "instance" && decl.shortName?.isNone

/-- Keep reported names keyed by source position so they cannot affect declaration indices. -/
def reportedInstanceNames (decls : Array Decl) : Std.HashMap Nat Name :=
  decls.foldl (init := {}) fun names decl =>
    if decl.syn.isAnonymousInstance then names.insert decl.syn.startPos.idx decl.userName else names

def PreparedSelection.resolve (prepared : PreparedSelection) (sel : Selection) (decls : Array Decl) :
    EngineM (Option ResolvedSelection) := do
  let some scanned := prepared.scanned? | return prepared.selected?
  match resolveSelection sel scanned (reportedInstanceNames decls) with
  | .error e => userError e
  | .ok selected => return some selected

/-! ## Info trees -/

private partial def foldInfoTree (t : InfoTree)
    (f : ContextInfo → Info → List MetavarContext → α → α) (acc : α)
    (ctx? : Option ContextInfo) (tactics? : Option (List MetavarContext)) : α :=
  match t with
  | .context pctx t' => foldInfoTree t' f acc (pctx.mergeIntoOuter? ctx?) tactics?
  | .node i cs =>
    let acc := match ctx? with
      | some ctx => f ctx i (tactics?.getD []) acc
      | none => acc
    let tactics? := match tactics?, i with
      | some tactics, .ofTacticInfo tac => some (tac.mctxAfter :: tactics)
      | _, _ => tactics?
    cs.foldl (fun acc c => foldInfoTree c f acc ctx? tactics?) acc
  | .hole _ => acc

/-- Fold over all info nodes with their context. -/
def foldInfos (t : InfoTree) (f : ContextInfo → Info → α → α) (acc : α)
    (ctx? : Option ContextInfo := none) : α :=
  foldInfoTree t (fun ctx info _ => f ctx info) acc ctx? none

/-- All `(ctx, info)` pairs of a command, in tree order. -/
def allInfos (cmd : CmdInfo) : Array (ContextInfo × Info) :=
  cmd.trees.foldl (fun acc t => foldInfos t (fun ctx i acc => acc.push (ctx, i)) acc) #[]

/-- All tactic infos of a command. -/
def tacticInfos (cmd : CmdInfo) : Array (ContextInfo × TacticInfo) :=
  (allInfos cmd).filterMap fun
    | (ctx, .ofTacticInfo ti) => some (ctx, ti)
    | _ => none

/-- All term infos of a command. -/
def termInfos (cmd : CmdInfo) : Array (ContextInfo × TermInfo) :=
  (allInfos cmd).filterMap fun
    | (ctx, .ofTermInfo ti) => some (ctx, ti)
    | _ => none

/-- Term infos with the final metavariable contexts of their enclosing tactics,
ordered from the innermost tactic to the outermost. -/
def termInfosWithTacticContexts (cmd : CmdInfo) :
    Array (ContextInfo × TermInfo × List MetavarContext) :=
  cmd.trees.foldl (fun acc tree => foldInfoTree tree (fun ctx info tactics acc =>
    match info with
    | .ofTermInfo ti => acc.push (ctx, ti, tactics)
    | _ => acc) acc none (some [])) #[]

open Meta in
/-- A term's snapshot can predate assignments made by its enclosing tactic. -/
def instantiateAtSite (expr : Expr) (tactics : List MetavarContext) : MetaM Expr := do
  let resolved ← instantiateMVars expr
  if !resolved.hasMVar then return resolved
  for mctx in tactics do
    let candidate ← withMCtx mctx (instantiateMVars expr)
    if !candidate.hasMVar then return candidate
  return resolved

/-- Pretty-print goals as the goal panel does. -/
def ppGoals (ctx : ContextInfo) (goals : List MVarId) (opts : Options := {}) : IO String := do
  if goals.isEmpty then return "no goals"
  let ctx := { ctx with options := mergeOptions ctx.options opts }
  let fmt ← ctx.ppGoals goals
  return trim fmt.pretty

/-- Pretty-print a goal `lctx ⊢ type` without an existing metavariable. -/
def ppGoalOf (ctx : ContextInfo) (lctx : LocalContext) (type : Expr) (opts : Options := {}) : IO String := do
  let ctx := { ctx with options := mergeOptions ctx.options opts }
  ctx.runMetaM lctx do
    let m ← Meta.mkFreshExprMVar type
    return trim (← Meta.ppGoal m.mvarId!).pretty

private def narrowerTactic (pos : RawPos) (candidate current : TacticInfo) : Bool :=
  let width (t : TacticInfo) := (t.stx.getTailPos?.getD pos).idx - pos.idx
  width candidate < width current

/-- Innermost tactic info whose range starts at `pos`. -/
def tacticAt? (cmd : CmdInfo) (pos : RawPos) (visible : ContextInfo → Bool := fun _ => true) :
    Option (ContextInfo × TacticInfo) := Id.run do
  let mut best : Option (ContextInfo × TacticInfo) := none
  for (ctx, ti) in tacticInfos cmd do
    if ti.stx.getPos? == some pos && visible ctx then
      match best with
      | none => best := some (ctx, ti)
      | some (_, b) =>
        if narrowerTactic pos ti b then best := some (ctx, ti)
  return best

/-- Innermost tactic info whose range contains `pos`. -/
def tacticContaining? (cmd : CmdInfo) (pos : RawPos) : Option (ContextInfo × TacticInfo) := Id.run do
  let mut best : Option (ContextInfo × TacticInfo) := none
  for (ctx, ti) in tacticInfos cmd do
    let (some b, some e) := (ti.stx.getPos?, ti.stx.getTailPos?) | continue
    if b.idx ≤ pos.idx && pos.idx ≤ e.idx then
      match best with
      | none => best := some (ctx, ti)
      | some (_, bt) =>
        let w (t : TacticInfo) := (t.stx.getTailPos?.getD pos).idx - (t.stx.getPos?.getD pos).idx
        if w ti < w bt then best := some (ctx, ti)
  return best

/-! ## Validation -/

/-- The axioms Lean's kernel assumes and the API allows by default. -/
def standardAxioms : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]

/-- Validation of one declared constant. -/
structure DeclReport where
  decl : Decl
  hasErrors : Bool
  usesSorry : Bool
  badAxioms : Array Name
  isUnsafe : Bool

def DeclReport.failed (r : DeclReport) : Bool :=
  r.hasErrors || r.usesSorry || !r.badAxioms.isEmpty || r.isUnsafe

/-- Does the constant (or an auxiliary of it) use `sorry`? -/
def constUsesSorry (env : Environment) (n : Name) (newConsts : Array Name)
    (includeSynthetic : Bool := true) : Bool := Id.run do
  let hasSorry (expr : Expr) :=
    if includeSynthetic then expr.hasSorry else expr.hasNonSyntheticSorry
  let check (c : Name) : Bool :=
    match env.find? c with
    | some ci => hasSorry ci.type || (constValue? ci).any hasSorry
    | none => false
  if check n then return true
  for c in newConsts do
    if n.isPrefixOf c && check c then return true
  return false

/-- Check the declaration and its auxiliaries. A named peer and its auxiliaries belong
to that peer even when its name extends this declaration's name. -/
def Decl.directlyUsesSorry (d : Decl) (includeSynthetic : Bool := true) : Bool :=
  d.name?.any fun n =>
    let constants := if d.commandDeclarations.isEmpty then d.cmd.newConsts else
      d.cmd.newConsts.filter fun c => !d.commandDeclarations.any fun peer =>
        n != peer && n.isPrefixOf peer && peer.isPrefixOf c
    constUsesSorry d.env n constants includeSynthetic

private structure AxiomTraversal where
  pending : List Name
  visited : Std.HashSet Name := {}
  axioms : Array Name := #[]

private def visitAxiomDependency (env importEnv : Environment) (root : Name)
    (stopAt : Array Name) (name : Name) (state : AxiomTraversal) : AxiomTraversal := Id.run do
  let mut state := state
  if state.visited.contains name then return state
  state := { state with visited := state.visited.insert name }
  if name != root && stopAt.contains name then return state
  -- Lean can expose only the type of an imported theorem. Its module records the real axioms.
  if env.header.isModule && isImportedConstant env name then
    let _ : MonadEnv (StateM Environment) := { getEnv := get, modifyEnv := modify }
    let imported : Array Name := StateT.run' (m := Id) (Lean.collectAxioms name) importEnv
    for axiomName in imported do
      if !state.axioms.contains axiomName then
        state := { state with axioms := state.axioms.push axiomName }
    return state
  match env.find? name with
  | some (.axiomInfo info) =>
    if !state.axioms.contains name then state := { state with axioms := state.axioms.push name }
    -- An assumption used in a proof can itself depend on another assumption.
    if name != root then state := { state with pending := info.type.getUsedConstants.toList ++ state.pending }
  | some info =>
    let mut pending := info.type.getUsedConstants.toList ++ state.pending
    if let .inductInfo inductiveInfo := info then
      if isLocalConstant env name then pending := inductiveInfo.ctors ++ pending
    if let some value := constValue? info then pending := value.getUsedConstants.toList ++ pending
    state := { state with pending }
  | none => pure ()
  return state

private def AxiomTraversal.step (state : AxiomTraversal) (env importEnv : Environment)
    (root : Name) (stopAt : Array Name) : AxiomTraversal :=
  match state.pending with
  | [] => state
  | name :: rest => visitAxiomDependency env importEnv root stopAt name { state with pending := rest }

/-- Collect axioms from local declarations and an imported proof environment. -/
def collectAxiomsExceptWithImports (env importEnv : Environment) (root : Name)
    (stopAt : Array Name) : Array Name := Id.run do
  let mut state : AxiomTraversal := { pending := [root] }
  while !state.pending.isEmpty do
    state := state.step env importEnv root stopAt
  return state.axioms

/-- Axioms used by a constant, not descending into the constants in `stopAt` (permitted sorries). -/
def collectAxiomsExcept (env : Environment) (n : Name) (stopAt : Array Name) : Array Name :=
  collectAxiomsExceptWithImports env env n stopAt

/-- Walk the same proof dependencies while honoring a worker deadline. -/
def auditAxioms (env importEnv : Environment) (root : Name) (stopAt : Array Name)
    (cancelTk? : Option IO.CancelToken) : IO (Array Name) := do
  let mut state : AxiomTraversal := { pending := [root] }
  while !state.pending.isEmpty do
    checkCancellation cancelTk?
    state := state.step env importEnv root stopAt
  checkCancellation cancelTk?
  return state.axioms

/-- Load proof bodies for module imports from before Lean exported axiom dependencies. -/
def legacyAxiomImports? (p : Processed) : IO (Option Environment) := do
  unless p.importEnv.header.isModule && Lean.version.major == 4 && Lean.version.minor < 30 do
    return none
  -- Keep the proof bodies in a separate audit environment with no elaborator extensions.
  let imports := p.importEnv.allImportedModuleNames.map fun name =>
    ({ module := name, importAll := true } : Import)
  some <$> importModules imports {} 0 (level := .private)

/-- Axioms used by a constant that are not allowed. `allowed` may contain glob patterns
ending in `*`. -/
def disallowedAxioms (axioms : Array Name) (allowed : Array String) (allowedNames : Array Name) : Array Name :=
  let ok (a : Name) : Bool :=
    standardAxioms.contains a || allowedNames.contains a || allowed.any fun pat =>
      if pat.endsWith "*" then a.toString.startsWith (dropLastBytes pat 1) else a.toString == pat
  axioms.filter (!ok ·)

/-- Validate every named declaration of a processed file. `extraAllowedAxioms` extends the
standard set (glob patterns ending in `*` allowed); `skipNames` are not checked for sorries or
axioms (permitted sorries). A declaration "has errors" when elaboration did not produce its
constant, or the kernel rejected it (Lean then adds it as an axiom of itself). -/
def reportDecls (p : Processed) (decls : Array Decl) (extraAllowedAxioms : Array String := #[])
    (skipNames : Array Name := #[]) (allowedNames : Array Name := #[])
    (cancelTk? : Option IO.CancelToken := none) : IO (Array DeclReport) := do
  checkCancellation cancelTk?
  let auditedImports? ← if decls.isEmpty then pure none else legacyAxiomImports? p
  let mut out := #[]
  let isPermitted (d : Decl) :=
    d.syn.isTheorem && skipNames.any (nameEndsWith d.userName)
  -- Full names of the permitted declarations, so axiom collection stops at them.
  let stopAt := decls.filterMap fun d' =>
    if isPermitted d' then d'.name? else none
  for d in decls do
    checkCancellation cancelTk?
    if d.syn.kind == "example" then continue
    let env := d.env
    let permitted := isPermitted d
    match d.name? with
    | none =>
      -- The declaration produced no constant: it did not compile.
      out := out.push { decl := d, hasErrors := true, usesSorry := false, badAxioms := #[], isUnsafe := false }
    | some n =>
      let axioms ← if permitted then pure #[] else
        auditAxioms env (auditedImports?.getD env) n stopAt cancelTk?
      -- A non-axiom that is its own axiom was rejected by the kernel and added as an axiom.
      let isAxiomDecl := match env.find? n with
        | some (.axiomInfo _) => true
        | _ => false
      let hasErrors := d.cmd.aborted?.isSome || (!isAxiomDecl && axioms.contains n)
      let usesSorry := !permitted && (axioms.contains ``sorryAx || d.directlyUsesSorry)
      let badAxioms := disallowedAxioms axioms extraAllowedAxioms allowedNames
      let badAxioms := badAxioms.filter fun a => a != ``sorryAx && a != n
      let isUnsafe := match env.find? n with
        | some ci => ci.isUnsafe
        | none => false
      out := out.push { decl := d, hasErrors, usesSorry, badAxioms, isUnsafe }
  checkCancellation cancelTk?
  return out

/-- Does the file use the banned `open private` command? -/
def usesOpenPrivate (p : Processed) : Bool :=
  p.cmds.any fun c =>
    let k := (innerCommand c.stx).getKind.toString
    k.endsWith "openPrivate" || k.endsWith "open_private" || k.endsWith "openPrivateIn"

/-- Messages about failed declarations, in the API's wording. -/
def validationMessages (reports : Array DeclReport) : Array String := Id.run do
  let mut out := #[]
  for r in reports do
    let n := r.decl.userName
    if r.usesSorry || r.hasErrors then
      out := out.push s!"Declaration '{n}' is incomplete (uses 'sorry' or has errors)"
    for a in r.badAxioms do
      out := out.push s!"In '{n}': Axiom '{a}' is not in the allowed set of standard axioms"
    if r.isUnsafe then
      out := out.push s!"Unsafe function '{n}' detected"
  return out

/-! ## Goals at sorries and errors -/

private structure SorryGoal where
  ctx : ContextInfo
  pos : RawPos
  render : IO String

private def termSorryGoal (ctx : ContextInfo) (info : TermInfo) : Option SorryGoal := do
  guard <| info.stx.isOfKind ``Parser.Term.sorry
  let pos ← info.stx.getPos?
  let render := match info.expectedType? with
    | some ty => ppGoalOf ctx info.lctx ty
    | none => pure ""
  return { ctx, pos, render }

/-- `-:L:C: info: unsolved goals at sorry:\n…` for each sorry, and
`-:L:C: info: unsolved goals at error:\n…` for each error. -/
def goalInfos (p : Processed) (onlyCmds : Option (Std.HashSet Nat) := none)
    (visible : RawPos → Bool := fun _ => true) (owners? : Option (Std.HashSet Name) := none)
    (cancelTk? : Option IO.CancelToken := none) : IO (Array String) := do
  let fm := p.inputCtx.fileMap
  let visibleContext (ctx : ContextInfo) := owners?.all fun owners => ctx.parentDecl?.all owners.contains
  let location (ctx : ContextInfo) (pos : RawPos) :=
    Name.num ((owners?.bind fun _ => ctx.parentDecl?).getD .anonymous) pos.idx
  let mut out := #[]
  for cmd in p.cmds do
    checkCancellation cancelTk?
    if let some only := onlyCmds then
      if !only.contains cmd.index then continue
    let errors := cmd.messages.filter fun m => m.severity == .error && visible (fm.ofPosition m.pos)
    let mut errorTactics : Std.HashMap Nat (Option (ContextInfo × TacticInfo)) := {}
    for message in errors do
      errorTactics := errorTactics.insert (fm.ofPosition message.pos).idx none
    let mut tacticPositions : Std.HashSet Name := {}
    let mut tacticSorries : Array SorryGoal := #[]
    let mut termSorries : Array SorryGoal := #[]
    for (ctx, info) in allInfos cmd do
      checkCancellation cancelTk?
      match info with
      | .ofTacticInfo tactic =>
        let some pos := tactic.stx.getPos? | continue
        tacticPositions := tacticPositions.insert (location ctx pos)
        if tactic.stx.isOfKind ``Parser.Tactic.tacticSorry then
          tacticSorries := tacticSorries.push { ctx, pos, render := ppGoals ctx tactic.goalsBefore }
        if let some current := errorTactics[pos.idx]? then
          if visibleContext ctx && current.all (fun (_, previous) => narrowerTactic pos tactic previous) then
            errorTactics := errorTactics.insert pos.idx (some (ctx, tactic))
      | .ofTermInfo term =>
        if let some goal := termSorryGoal ctx term then
          termSorries := termSorries.push goal
      | _ => pure ()
    let mut seen : Std.HashSet Name := {}
    -- A term-level `sorry` nested in the `sorry` tactic shares its position.
    let standaloneTermSorries :=
      termSorries.filter fun goal => !tacticPositions.contains (location goal.ctx goal.pos)
    for goal in tacticSorries ++ standaloneTermSorries do
      checkCancellation cancelTk?
      let key := location goal.ctx goal.pos
      if !visible goal.pos || !visibleContext goal.ctx || seen.contains key then continue
      seen := seen.insert key
      let lc := fm.toPosition goal.pos
      out := out.push s!"-:{lc.line}:{lc.column}: info: unsolved goals at sorry:\n{← goal.render}"
    for m in errors do
      checkCancellation cancelTk?
      let goals ← match (errorTactics[(fm.ofPosition m.pos).idx]?).join with
        | some (ctx, ti) => ppGoals ctx ti.goalsBefore
        | none => pure ""
      let goals := if goals == "no goals" then "" else goals
      out := out.push s!"-:{m.pos.line}:{m.pos.column}: info: unsolved goals at error:\n{goals}"
  checkCancellation cancelTk?
  return out

end EurekaEngine
