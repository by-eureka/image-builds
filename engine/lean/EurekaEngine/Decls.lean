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
    else if stx.getKind.toString.endsWith "lemma" && stx.getNumArgs == 2 then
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

/-- Qualify a written declaration name in its command scope. -/
private def qualifyDeclName (ns written : Name) : Name :=
  if `_root_ |>.isPrefixOf written then written.replacePrefix `_root_ .anonymous
  else ns ++ written

/-- The constant a declaration defines, by its written name and namespace, if it exists. -/
def resolveByName (env : Environment) (currNamespace : Name) (d : SynDecl) : Option Name := do
  let short ← d.shortName?
  let base := qualifyDeclName currNamespace short
  let candidates := [base, mkPrivateName env base]
  candidates.find? fun c => env.contains c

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

/-- All declarations of a processed file, with resolved names, in source order. -/
def collectDecls (p : Processed) : IO (Array Decl) := do
  let fm := p.inputCtx.fileMap
  let mut out := #[]
  for cmd in p.cmds do
    for d in declsInCommand cmd.index cmd.stx do
      if d.kind == "example" then
        let pos := fm.toPosition (d.core.getPos?.getD d.startPos)
        let userName := Name.mkSimple s!"_example_{pos.line}_{pos.column}"
        match cmd.exampleEnv? with
        | some (n, env) => out := out.push { syn := d, cmd, name? := some n, userName, env }
        | none => out := out.push { syn := d, cmd, name? := none, userName, env := cmd.envAfter }
        continue
      let name? ← match resolveByName cmd.envAfter cmd.currNamespace d with
        | some n => pure (some n)
        | none => resolveByRanges p cmd d
      let userName ← match name? with
        | some n => pure (userFacingName n)
        | none =>
          let pos := fm.toPosition (d.core.getPos?.getD d.startPos)
          pure <| match d.shortName? with
            | some s => qualifyDeclName cmd.currNamespace s
            | none => Name.mkSimple s!"_decl_{pos.line}_{pos.column}"
      out := out.push { syn := d, cmd, name?, userName, env := cmd.envAfter }
  return out

/-- Theorem-or-everything view used by `names`/`indices` selection. -/
def Decl.selectable (d : Decl) (theoremsOnly : Bool) : Bool :=
  !theoremsOnly || d.syn.isTheorem

/-- The syntactic name of a declaration before elaboration (for selection): namespace plus
the written name, `_root_` honoured. Instances without a name get `_instance_<line>`. -/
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

/-- Resolve a selection against the declarations found by a parse-only pass.
Returns the selected command indices and the selected names, or a user error. -/
def resolveSelection (sel : Selection) (decls : Array (SynDecl × Name)) :
    Except String (Std.HashSet Nat × Array Name) := do
  let pool := decls.filter fun (d, _) => !sel.theoremsOnly || d.isTheorem
  let mut chosen : Array (SynDecl × Name) := #[]
  if let some names := sel.names? then
    for n in names do
      let target := n.toName
      let exact := pool.filter fun (_, full) => full == target
      let found := if exact.isEmpty then pool.filter (fun (_, full) => nameEndsWith full target) else exact
      if found.isEmpty then
        throw s!"No declaration named '{n}' found"
      if found.size > 1 then
        let cands := ", ".intercalate (found.map (toString ·.2)).toList
        throw s!"Ambiguous name '{n}': matches {cands}"
      chosen := chosen.push found[0]!
  if let some idxs := sel.indices? then
    for i in idxs do
      let j : Int := if i < 0 then (pool.size : Int) + i else i
      if j < 0 || j ≥ pool.size then
        throw s!"Index {i} out of range: the file has {pool.size} selectable declarations"
      chosen := chosen.push pool[j.toNat]!
  let cmds := chosen.foldl (fun (s : Std.HashSet Nat) (d, _) => s.insert d.cmdIndex) {}
  return (cmds, chosen.map (·.2))

/-- Parse-only pass listing declarations with their syntactic names. -/
def scanDecls (base : BaseEnv) (cfg : ProcessConfig) (content : String) : IO (Array (SynDecl × Name)) := do
  let p ← process base { cfg with elaborate := false, skipProofs := .none } content
  let fm := p.inputCtx.fileMap
  let mut out := #[]
  for cmd in p.cmds do
    for d in declsInCommand cmd.index cmd.stx do
      out := out.push (d, syntacticName fm cmd.currNamespace d)
  return out

/-- Set up the selection: pre-scan when needed and build the `skipProofs` predicate. -/
def applySelection (base : BaseEnv) (cfg : ProcessConfig) (content : String) (sel : Selection) :
    EngineM (ProcessConfig × Option (Std.HashSet Nat)) := do
  if !sel.isActive then return (cfg, none)
  let decls ← tryIO (scanDecls base cfg content)
  match resolveSelection sel decls with
  | .error e => userError e
  | .ok (cmds, _) =>
    return ({ cfg with skipProofs := .some fun i => !cmds.contains i }, some cmds)

/-! ## Info trees -/

/-- Fold over all info nodes with their context. -/
partial def foldInfos (t : InfoTree) (f : ContextInfo → Info → α → α) (acc : α)
    (ctx? : Option ContextInfo := none) : α :=
  match t with
  | .context pctx t' => foldInfos t' f acc (pctx.mergeIntoOuter? ctx?)
  | .node i cs =>
    let acc := match ctx? with
      | some ctx => f ctx i acc
      | none => acc
    cs.foldl (fun acc c => foldInfos c f acc ctx?) acc
  | .hole _ => acc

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

/-- Innermost tactic info whose range starts at `pos`. -/
def tacticAt? (cmd : CmdInfo) (pos : RawPos) : Option (ContextInfo × TacticInfo) := Id.run do
  let mut best : Option (ContextInfo × TacticInfo) := none
  for (ctx, ti) in tacticInfos cmd do
    if ti.stx.getPos? == some pos then
      match best with
      | none => best := some (ctx, ti)
      | some (_, b) =>
        let w (t : TacticInfo) := (t.stx.getTailPos?.getD pos).idx - pos.idx
        if w ti < w b then best := some (ctx, ti)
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
def constUsesSorry (env : Environment) (n : Name) (newConsts : Array Name) : Bool := Id.run do
  let check (c : Name) : Bool :=
    match env.find? c with
    | some ci => ci.type.hasSorry || ((constValue? ci).map (·.hasSorry)).getD false
    | none => false
  if check n then return true
  for c in newConsts do
    if n.isPrefixOf c && check c then return true
  return false

/-- Axioms used by a constant, not descending into the constants in `stopAt` (permitted sorries). -/
partial def collectAxiomsExcept (env : Environment) (n : Name) (stopAt : Array Name) : Array Name := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  let mut stack : List Name := [n]
  while !stack.isEmpty do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != n && stopAt.contains c then continue
      match env.find? c with
      | some (.axiomInfo info) =>
        axioms := axioms.push c
        -- An assumption used in a proof can itself depend on another assumption.
        if c != n then stack := info.type.getUsedConstants.toList ++ stack
      | some ci =>
        stack := ci.type.getUsedConstants.toList ++ stack
        if let .inductInfo info := ci then
          if isLocalConstant env c then stack := info.ctors ++ stack
        if let some v := constValue? ci then
          stack := v.getUsedConstants.toList ++ stack
      | none => pure ()
  return axioms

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
def reportDecls (_p : Processed) (decls : Array Decl) (extraAllowedAxioms : Array String := #[])
    (skipNames : Array Name := #[]) (allowedNames : Array Name := #[]) : IO (Array DeclReport) := do
  let mut out := #[]
  -- Full names of the permitted declarations, so axiom collection stops at them.
  let stopAt := decls.filterMap fun d' =>
    if skipNames.any (fun s => s == d'.userName || nameEndsWith d'.userName s) then d'.name? else none
  for d in decls do
    if d.syn.kind == "example" then continue
    let env := d.env
    let permitted := skipNames.any fun s => s == d.userName || nameEndsWith d.userName s
    match d.name? with
    | none =>
      -- The declaration produced no constant: it did not compile.
      out := out.push { decl := d, hasErrors := true, usesSorry := false, badAxioms := #[], isUnsafe := false }
    | some n =>
      let axioms := if permitted then #[] else collectAxiomsExcept env n stopAt
      -- A non-axiom that is its own axiom was rejected by the kernel and added as an axiom.
      let isAxiomDecl := match env.find? n with
        | some (.axiomInfo _) => true
        | _ => false
      let hasErrors := d.cmd.aborted?.isSome || (!isAxiomDecl && axioms.contains n)
      let usesSorry := !permitted && (axioms.contains ``sorryAx || constUsesSorry env n d.cmd.newConsts)
      let badAxioms := disallowedAxioms axioms extraAllowedAxioms allowedNames
      let badAxioms := badAxioms.filter fun a => a != ``sorryAx && a != n
      let isUnsafe := match env.find? n with
        | some ci => ci.isUnsafe
        | none => false
      out := out.push { decl := d, hasErrors, usesSorry, badAxioms, isUnsafe }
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

/-- `-:L:C: info: unsolved goals at sorry:\n…` for each sorry, and
`-:L:C: info: unsolved goals at error:\n…` for each error. -/
def goalInfos (p : Processed) (onlyCmds : Option (Std.HashSet Nat) := none) : IO (Array String) := do
  let fm := p.inputCtx.fileMap
  let mut out := #[]
  for cmd in p.cmds do
    if let some only := onlyCmds then
      if !only.contains cmd.index then continue
    let mut seen : Std.HashSet Nat := {}
    -- Tactic sorries first (the `sorry` tactic expands to `exact sorry`, whose term we skip).
    for (ctx, ti) in tacticInfos cmd do
      if ti.stx.isOfKind ``Parser.Tactic.tacticSorry then
        let some pos := ti.stx.getPos? | continue
        if seen.contains pos.idx then continue
        seen := seen.insert pos.idx
        let goals ← ppGoals ctx ti.goalsBefore
        let lc := fm.toPosition pos
        out := out.push s!"-:{lc.line}:{lc.column}: info: unsolved goals at sorry:\n{goals}"
    for (ctx, ti) in termInfos cmd do
      if ti.stx.isOfKind ``Parser.Term.sorry then
        let some pos := ti.stx.getPos? | continue
        -- A term-level `sorry` nested in the `sorry` tactic shares its position.
        if seen.contains pos.idx || (tacticAt? cmd pos).isSome then continue
        seen := seen.insert pos.idx
        let goals ← match ti.expectedType? with
          | some ty => ppGoalOf ctx ti.lctx ty
          | none => pure ""
        let lc := fm.toPosition pos
        out := out.push s!"-:{lc.line}:{lc.column}: info: unsolved goals at sorry:\n{goals}"
    for m in cmd.messages do
      if m.severity != .error then continue
      let pos := fm.ofPosition m.pos
      let goals ← match tacticAt? cmd pos with
        | some (ctx, ti) => ppGoals ctx ti.goalsBefore
        | none => pure ""
      let goals := if goals == "no goals" then "" else goals
      out := out.push s!"-:{m.pos.line}:{m.pos.column}: info: unsolved goals at error:\n{goals}"
  return out

end EurekaEngine
