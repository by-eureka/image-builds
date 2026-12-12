/-
Eureka Engine: `verify_proof`.

Elaborates the formal statement and the candidate separately on the same imports,
then checks that every declaration of the statement is provided by the candidate
with the same kind and type (and value, for definitions that are not sorried),
that structure projections match, and that the candidate's declarations are complete
(no sorry, disallowed axioms, or unsafe code). Optionally checks if the candidate proves the negation.
-/
import Lean
import EurekaEngine.Compat
import EurekaEngine.Util
import EurekaEngine.Frontend
import EurekaEngine.ElaboratedDecls
import EurekaEngine.Check

open Lean Elab Meta

namespace EurekaEngine

/-- A declared constant of the formal statement or the candidate. -/
structure Required where
  decl : Decl
  name : Name
  info : ConstantInfo
  /-- `def x : T := sorry` in the formal statement: an answer to be filled in. -/
  sorriedDef : Bool

/-- The declared constants of a processed file, by user-facing name. -/
def requiredDecls (p : Processed) (decls : Array Decl) : IO (Array Required) := do
  let mut out := #[]
  for d in decls do
    let some n := d.name? | continue
    if d.syn.kind == "example" then continue
    let some ci := d.env.find? n | continue
    let sorried := match ci with
      | .defnInfo v => v.value.hasSorry
      | .opaqueInfo v => v.value.hasSorry
      | _ => false
    out := out.push { decl := d, name := n, info := ci, sorriedDef := sorried && d.syn.kind != "theorem" }
  return out

/-- Kind word of a constant, for "Kind mismatch" messages. -/
def kindWord (d : Decl) : String := d.syn.kind

/-- Follow transparent local definitions to the answers that can become variables. Imported
declarations and fixed opaque constants stay folded. Cache results across the file's definitions. -/
private partial def dependsOnAnswer (env : Environment) (answers : NameSet) (name : Name)
    : StateM (Std.HashMap Name Bool) Bool := do
  if answers.contains name then return true
  if let some result := (← get)[name]? then return result
  if !isLocalConstant env name then return false
  let some (.defnInfo info) := env.find? name | return false
  modify (·.insert name false)
  let deps := info.value.getUsedConstants ++ info.type.getUsedConstants
  let result ← deps.anyM (dependsOnAnswer env answers)
  modify (·.insert name result)
  return result

/-- Transparent definitions to expand in a disproof because they depend on quantified answers. -/
private def derivedAnswerDefs (env : Environment) (sorried : Array Name) : NameSet := Id.run do
  let answers := sorried.foldl (fun (acc : NameSet) name =>
    match env.find? name with
    | some info => if info.levelParams.isEmpty then acc.insert name else acc
    | none => acc) {}
  if answers.isEmpty then return {}
  let collect : StateM (Std.HashMap Name Bool) NameSet := do
    let mut derived : NameSet := {}
    for name in localConstants env do
      if sorried.contains name then continue
      if ← dependsOnAnswer env answers name then derived := derived.insert name
    return derived
  return (collect.run {}).1

/-- Find an answer still referenced by a type after quantification. -/
private def remainingAnswerDependency (env : Environment) (type : Expr)
    (answers : Array Name) : Option Name := Id.run do
  let mut pending := type.getUsedConstants.toList
  let mut visited : NameSet := {}
  while !pending.isEmpty do
    let name :: rest := pending | break
    pending := rest
    if answers.contains name then return some name
    if visited.contains name || !isLocalConstant env name then continue
    visited := visited.insert name
    let some info := env.find? name | continue
    -- A referenced theorem contributes its type. Its proof does not affect the negation.
    let dependencies := match info with
      | .thmInfo thm => thm.type.getUsedConstantsAsSet
      | _ => info.getUsedConstantsAsSet
    pending := dependencies.toList ++ pending
  return none

/-- Check kernel equality in the candidate's environment. When the statement has answer holes,
also require equality without unfolding those definitions, even through aliases or at other universes. -/
def typesMatch (env : Environment) (opts : Options) (useDefEq : Bool) (sorried : Array Name)
    (expected got : Expr) : IO Bool := do
  if expected == got then return true
  if !useDefEq then return false
  if expected.hasLooseBVars || got.hasLooseBVars then return false
  if !kernelIsDefEq env {} expected got then return false
  if sorried.isEmpty then return true
  let result ← (runMetaIn env opts do
    withTransparency .all <|
      withCanUnfoldPred (fun _ info => pure (!sorried.contains info.name)) <|
        isDefEq expected got).toBaseIO
  -- If the restricted comparison cannot establish equality, the signature has not been verified.
  return result.toOption.getD false

/-- The negation of a theorem statement for `verify_negation`: expand derived definitions
and quantify the answers used by the theorem or its answer binders in declaration order. -/
def negatedType (env : Environment) (opts : Options) (sorried : Array Name) (type : Expr)
    (derived : NameSet := {}) : IO Expr := do
  runMetaIn env opts do
    let mut lctx ← getLCtx
    let mut bindings : Std.HashMap Name Expr := {}
    let mut fvars := #[]
    let rewrite (bindings : Std.HashMap Name Expr) (e : Expr) : MetaM Expr := do
      let e ← if derived.isEmpty then pure e else deltaExpand e derived.contains
      return e.replace fun
        | .const n _ => bindings[n]?
        | _ => none
    for name in sorried do
      let some info := env.find? name | continue
      -- A local variable has a fixed universe; polymorphic answers stay constants.
      if !info.levelParams.isEmpty then continue
      let id ← mkFreshFVarId
      lctx := lctx.mkLocalDecl id name (← rewrite bindings info.type)
      bindings := bindings.insert name (.fvar id)
      fvars := fvars.push (.fvar id)
    let body := mkNot (← rewrite bindings type)
    withLCtx lctx (← getLocalInstances) do
      mkForallFVars fvars body (usedOnly := true)

/-- Translate matched declarations from the statement environment into the candidate environment. -/
private partial def translateConstants (names : Std.HashMap Name Name) (expression : Expr) : Expr :=
  if names.isEmpty then expression
  else expression.replace fun
    | .const name levels => names[name]?.map fun target => .const target levels
    | .proj name field value =>
      names[name]?.map fun target => .proj target field (translateConstants names value)
    | _ => none

private def structureProjections (info : StructureInfo) : Array Name :=
  info.fieldInfo.map (·.projFn) ++ info.parentInfo.map (·.projFn)

private partial def applyDefaultFields (fields : Std.HashMap Name Expr) (value : Expr) :
    MetaM (Option Expr) := do
  let .lam name type body _ := value | return some value
  let some arg := fields[name]? | return none
  unless ← isDefEq (← inferType arg) type do return none
  applyDefaultFields fields (body.instantiate1 arg)

private partial def defaultArgumentNames : Expr → List Name
  | .lam name _ body _ => name :: defaultArgumentNames body
  | _ => []

private def defaultValuesMatch (env : Environment) (opts : Options) (useDefEq : Bool)
    (sorried : Array Name) (generatedNames : Std.HashMap Name Name)
    (req cand : Required) (before after : Name) : IO Bool := do
  let (some (.defnInfo expected), some (.defnInfo actual)) :=
    (req.decl.env.find? before, cand.decl.env.find? after)
    | return false
  -- The structure already checks the field type. Like a definition body, a default
  -- left as a hole can be filled, even when the result uses additional field arguments.
  if expected.value.hasNonSyntheticSorry then return true
  if expected.levelParams.length != actual.levelParams.length then return false
  let levels := expected.levelParams.map Level.param
  let expectedType := translateConstants generatedNames expected.type
  let actualType := actual.type.instantiateLevelParams actual.levelParams levels
  let expectedBody := translateConstants generatedNames expected.value
  let actualBody := actual.value.instantiateLevelParams actual.levelParams levels
  let ctor := getStructureCtor cand.decl.env cand.name
  let fieldsIn (body : Expr) := (defaultArgumentNames body).drop ctor.numParams
  if fieldsIn expectedBody == fieldsIn actualBody &&
      (← typesMatch env opts useDefEq sorried expectedType actualType) &&
      (← typesMatch env opts useDefEq sorried expectedBody actualBody) then return true
  if !useDefEq then return false
  -- Lean's default functions take only the fields mentioned by their bodies.
  -- Compare their values at the same field arguments when those parameter lists differ.
  let some flat := cand.decl.env.find? (mkFlatCtorOfStructCtorName ctor.name) | return false
  let shared ← (runMetaIn env opts do
    forallTelescope (flat.instantiateTypeLevelParams levels) fun args _ => do
      let params := args.extract 0 ctor.numParams
      let mut fields : Std.HashMap Name Expr := {}
      for arg in args[ctor.numParams:] do
        fields := fields.insert (← arg.fvarId!.getDecl).userName arg
      let some lhs ← applyDefaultFields fields (expectedBody.beta params) | return none
      let some rhs ← applyDefaultFields fields (actualBody.beta params) | return none
      return some (← mkLambdaFVars args lhs, ← mkLambdaFVars args rhs)).toBaseIO
  let .ok (some (lhs, rhs)) := shared | return false
  typesMatch env opts useDefEq sorried lhs rhs

private def resolvedNamesMatch (rename : Name → Name) :
    Syntax.Preresolved → Syntax.Preresolved → Bool
  | .namespace before, .namespace after => rename before == after
  | .decl before beforeFields, .decl after afterFields =>
    rename before == after && beforeFields == afterFields
  | _, _ => false

/-- Compare quoted tactics without rebuilding either tree. Lean records a derived raw
identifier spelling for these syntax constants, so compare its name and resolutions. -/
private partial def tacticSyntaxMatches (rename : Name → Name) : Syntax → Syntax → Bool
  | .missing, .missing => true
  | .atom _ lhs, .atom _ rhs => lhs == rhs
  | .ident _ _ lhs lhsResolved, .ident _ _ rhs rhsResolved =>
    rename lhs == rhs && lhsResolved.isEqv rhsResolved (resolvedNamesMatch rename)
  | .node _ lhs lhsChildren, .node _ rhs rhsChildren =>
    rename lhs == rhs && lhsChildren.isEqv rhsChildren (tacticSyntaxMatches rename)
  | _, _ => false

private def defaultTacticsMatch (req cand : Required) (generatedNames : Std.HashMap Name Name)
    (before after : Name) : Bool := Id.run do
  let original := req.decl.env
  let candidate := cand.decl.env
  let (some (.defnInfo expected), some (.defnInfo actual)) := (original.find? before, candidate.find? after)
    | return false
  -- Lean quotes a field tactic without source positions. Most stored syntax compares directly.
  if expected.value == actual.value then return true
  if generatedNames.isEmpty && !req.name.hasMacroScopes then return false
  let (.safe, .safe) := (expected.safety, actual.safety) | return false
  -- For moved macro invocations, read the quoted syntax and translate its identifiers.
  -- This decodes the default tactic without invoking it.
  let some lhs := (evalSyntaxConstant original {} before).toOption | return false
  let some rhs := (evalSyntaxConstant candidate {} after).toOption | return false
  let fromScope := extractMacroScopes req.name
  let toScope := extractMacroScopes cand.name
  let nameInCandidate (name : Name) : Name :=
    if let some matched := generatedNames[name]? then matched
    else
      let scope := extractMacroScopes name
      if !fromScope.scopes.isEmpty && scope.equalScope fromScope then
        { toScope with name := scope.name }.review
      else name
  return tacticSyntaxMatches nameInCandidate lhs rhs

/-- Structure literals use elaborator defaults that do not appear in constructor types. -/
private def structureDefaultMismatch (env : Environment) (opts : Options) (useDefEq : Bool)
    (sorried : Array Name) (req cand : Required) (generatedNames : Std.HashMap Name Name) :
    IO (Option String) := do
  let original := req.decl.env
  let candidate := cand.decl.env
  for field in getStructureFieldsFlattened original req.name (includeSubobjectFields := false) do
    let value := s!"default value for field '{field}'"
    let before := getEffectiveDefaultFnForField? original req.name field
    let after := getEffectiveDefaultFnForField? candidate cand.name field
    match before, after with
    | none, none => pure ()
    | some _, none => return some s!"{value} was removed"
    | none, some _ => return some s!"{value} was added"
    | some before, some after =>
      -- Descendants resolve locally supplied defaults differently from inherited ones.
      let declaredBefore := (getDefaultFnForField? original req.name field).isSome
      let declaredAfter := (getDefaultFnForField? candidate cand.name field).isSome
      if declaredBefore != declaredAfter then
        return some s!"{value} changed between declared and inherited"
      if !(← defaultValuesMatch env opts useDefEq sorried generatedNames req cand before after) then
        return some s!"{value} has changed"
    let tactic := s!"default tactic for field '{field}'"
    match getAutoParamFnForField? original req.name field, getAutoParamFnForField? candidate cand.name field with
    | none, none => pure ()
    | some _, none => return some s!"{tactic} was removed"
    | none, some _ => return some s!"{tactic} was added"
    | some before, some after =>
      if !defaultTacticsMatch req cand generatedNames before after then return some s!"{tactic} has changed"
  return none

/-- Preserve projection names, field order, and visibility. Compare parent projection types even
when overlapping parents contribute no constructor field. -/
private def structureProjectionMismatch (env : Environment) (opts : Options) (useDefEq : Bool)
    (sorried : Array Name) (req cand : Required) (generatedNames : Std.HashMap Name Name) :
    IO (Option String) := do
  let some expected := getStructureInfo? req.decl.env req.name | return none
  let some actual := getStructureInfo? cand.decl.env cand.name
    | return some "candidate structure metadata is missing"
  if expected.fieldNames != actual.fieldNames then
    return some s!"expected fields {expected.fieldNames.toList}, got {actual.fieldNames.toList}"
  let expectedParents := expected.parentInfo.map fun parent =>
    userFacingName (generatedNames.getD parent.projFn parent.projFn)
  let actualParents := actual.parentInfo.map (userFacingName ·.projFn)
  if expectedParents != actualParents then
    return some s!"expected parent projections {expectedParents.toList}, got {actualParents.toList}"
  -- Both field arrays are sorted by field name, and both parent arrays are in source order.
  for (original, candidate) in (structureProjections expected).zip (structureProjections actual) do
    if !isPrivateName original && isPrivateName candidate then
      return some s!"public projection '{original}' is private in the candidate"
  for (original, candidate) in expected.parentInfo.zip actual.parentInfo do
    let name := userFacingName original.projFn
    let (some expected, some actual) := (req.decl.env.find? original.projFn, cand.decl.env.find? candidate.projFn)
      | return some s!"missing parent projection '{name}'"
    let levels := expected.levelParams.map Level.param
    let expectedType := translateConstants generatedNames expected.type
    if expected.levelParams.length != actual.levelParams.length ||
        !(← typesMatch env opts useDefEq sorried expectedType (actual.instantiateTypeLevelParams levels)) then
      return some s!"parent projection '{name}' has a different type"
  structureDefaultMismatch env opts useDefEq sorried req cand generatedNames

/-- Compare one required declaration against the candidate. Returns tool errors. -/
def compareDecl (envC : Environment) (opts : Options) (useDefEq : Bool) (sorried : Array Name)
    (req : Required) (cand? : Option Required) (negate : Bool) (derived : NameSet := {})
    (generatedNames : Std.HashMap Name Name := {}) : IO (Array String) := do
  let n := req.decl.userName
  if negate && (req.sorriedDef || (cand?.isNone && derived.contains req.name)) then return #[]
  let some cand := cand? | return #[s!"Missing required declaration '{n}'"]
  if req.decl.syn.kind != cand.decl.syn.kind && !(req.decl.syn.kind == "theorem" && cand.decl.syn.kind == "theorem") then
    return #[s!"Kind mismatch for '{n}': candidate has {kindWord cand.decl} but expected {kindWord req.decl}"]
  if !isPrivateName req.name && isPrivateName cand.name then
    return #[s!"Visibility mismatch for '{n}': candidate declaration is private but expected public"]
  -- Instantiate the candidate's universe parameters with the statement's names.
  let what := if req.decl.syn.isTheorem then "Theorem" else "Definition"
  if req.info.levelParams.length != cand.info.levelParams.length then
    return #[s!"{what} '{n}' does not match expected signature: universe parameters differ"]
  let levels := req.info.levelParams.map Level.param
  let candType := cand.info.instantiateTypeLevelParams levels
  let expectedType ← if negate && req.decl.syn.isTheorem then
    negatedType req.decl.env opts sorried req.info.type derived
  else pure req.info.type
  if negate && req.decl.syn.isTheorem && !sorried.isEmpty then
    if let some answer := remainingAnswerDependency req.decl.env expectedType sorried then
      let kind := if (req.decl.env.find? answer).any (!·.levelParams.isEmpty) then
        "universe-polymorphic answer" else "unquantified answer"
      return #[s!"Cannot verify the negation of '{n}': its type depends on {kind} '{userFacingName answer}'"]
  let expectedType := translateConstants generatedNames expectedType
  let sorried := sorried.map fun name => generatedNames.getD name name
  if !(← typesMatch envC opts useDefEq sorried expectedType candType) then
    return #[s!"{what} '{n}' does not match expected signature: expected type {← ppIn envC opts expectedType}, got {← ppIn envC opts candType}"]
  -- Definitions must have the same value, unless the statement left them as sorry.
  match req.info, cand.info with
  | .defnInfo _, .defnInfo _ | .opaqueInfo _, .opaqueInfo _ =>
    if !req.sorriedDef then
      let expected := translateConstants generatedNames (req.info.value! (allowOpaque := true))
      let actual := (cand.info.value! (allowOpaque := true)).instantiateLevelParams cand.info.levelParams levels
      if !(← typesMatch envC opts useDefEq sorried expected actual) then
        return #[s!"Definition '{n}' does not match expected signature: expected value {← ppIn envC opts expected}, got {← ppIn envC opts actual}"]
  | .inductInfo rv, .inductInfo cv =>
    let ctors := rv.ctors.map fun name => generatedNames.getD name name
    if ctors != cv.ctors || rv.numParams != cv.numParams || rv.numIndices != cv.numIndices then
      return #[s!"Definition '{n}' does not match expected signature: constructors differ"]
    for (c, actual) in rv.ctors.zip ctors do
      let ctorName := if req.name.hasMacroScopes then
        c.eraseMacroScopes.replacePrefix req.name.eraseMacroScopes n else c
      match envC.find? actual, req.decl.env.find? c with
      | some cc, some rc =>
        let expectedType := translateConstants generatedNames rc.type
        if !(← typesMatch envC opts useDefEq sorried expectedType (cc.instantiateTypeLevelParams levels)) then
          let expected ← ppIn envC opts expectedType
          let got ← ppIn envC opts cc.type
          return #[s!"Definition '{ctorName}' does not match expected signature: " ++
            s!"expected type {expected}, got {got}"]
      | _, _ => return #[s!"Missing required declaration '{ctorName}'"]
    if let some detail ← structureProjectionMismatch envC opts useDefEq sorried req cand generatedNames then
      return #[s!"Definition '{n}' does not match expected signature: {detail}"]
  | .axiomInfo _, .axiomInfo _ => pure ()
  | .defnInfo _, _ | _, .defnInfo _ =>
    return #[s!"Kind mismatch for '{n}': candidate has {kindWord cand.decl} but expected {kindWord req.decl}"]
  | _, _ => pure ()
  return #[]

structure VerifyOutcome where
  okay : Bool
  toolMsgs : Msgs
  failed : Array String

private structure InvocationOrigin where
  stem : Name
  kind : String := ""
  stx : Syntax
  deriving BEq

private instance : Hashable InvocationOrigin where
  hash key := mixHash (mixHash (hash key.stem) (hash key.kind)) (syntaxStructureHash key.stx)

private abbrev InvocationGroups := Std.HashMap InvocationOrigin (List (Required × Nat))

private def invocationOrigin (req : Required) : Option InvocationOrigin := do
  let name := req.decl.userName
  guard (req.decl.generated && name.hasMacroScopes)
  return { stem := name.eraseMacroScopes, stx := req.decl.cmd.stx }

private def groupInvocations (decls : Array Required)
    (key : Required → Option InvocationOrigin) : InvocationGroups := Id.run do
  let mut groups : InvocationGroups := {}
  let mut next := 0
  for req in decls do
    let index := next
    next := next + 1
    let some origin := key req | continue
    groups := groups.insert origin ((req, index) :: groups.getD origin [])
  return groups

/-- Match a changed hygienic name only when the same invocation identifies one
declaration on either side and the candidate name belongs to no other obligation. -/
private def candidateDeclaration (byName : Std.HashMap Name Required) (formalNames : NameSet)
    (formalOrigins candidateOrigins : InvocationGroups)
    (req : Required) : Option Required := do
  if let some exact := byName[req.decl.userName]? then return exact
  let origin ← invocationOrigin req
  let [_] := formalOrigins.getD origin [] | none
  let [(matched, _)] := candidateOrigins.getD origin [] | none
  guard (!formalNames.contains matched.decl.userName)
  return matched

private def writtenBodyArgument (req : Required) : Option (Nat × Nat) := do
  guard req.decl.generated
  match req.info with
  | .thmInfo _ | .defnInfo _ | .opaqueInfo _ => pure ()
  | _ => none
  let body ← req.decl.syn.body?
  guard (body.isOfKind ``Parser.Command.declValSimple)
  invocationRange req.decl.cmd body[1]

private partial def eraseBodyArguments (cmd : CmdInfo) (ranges : Std.HashSet (Nat × Nat))
    (stx : Syntax) : Syntax :=
  if (invocationRange cmd stx).any ranges.contains then .missing
  else
    match stx with
    | .node info kind children => .node info kind (children.map (eraseBodyArguments cmd ranges))
    | other => other

/-- Normalize arguments that became written bodies of generated declarations. -/
private def bodyInvocationShapes (decls : Array Required) : Std.HashMap Nat Syntax := Id.run do
  let mut invocations : Std.HashMap Nat (CmdInfo × Std.HashSet (Nat × Nat)) := {}
  for req in decls do
    let some range := writtenBodyArgument req | continue
    let cmd := req.decl.cmd
    let (_, ranges) := invocations.getD cmd.index (cmd, {})
    invocations := invocations.insert cmd.index (cmd, ranges.insert range)
  let mut shapes := {}
  for (index, cmd, ranges) in invocations.toList do
    let shape := eraseBodyArguments cmd ranges cmd.stx
    if shape != cmd.stx then shapes := shapes.insert index shape
  return shapes

private def bodyInvocationOrigin (shapes : Std.HashMap Nat Syntax) (req : Required) :
    Option InvocationOrigin := do
  let origin ← invocationOrigin req
  -- A named theorem can provide the written proof argument for a generated type's invocation.
  let stx := shapes.getD req.decl.cmd.index origin.stx
  return { origin with kind := req.decl.syn.kind, stx }

/-- When a written body edit changes a scope number, compare occurrences of the same
macro invocation in declaration order. Each matched candidate can satisfy one obligation. -/
private def pairDeclarations (formal candidate obligations : Array Required) :
    Array (Required × Option Required) := Id.run do
  let mut byName : Std.HashMap Name Required := {}
  for req in candidate do
    byName := byName.insertIfNew req.decl.userName req
  let formalNames := formal.foldl (init := ({} : NameSet)) fun names req =>
    names.insert req.decl.userName
  let formalOrigins := groupInvocations formal invocationOrigin
  let candidateOrigins := groupInvocations candidate invocationOrigin
  let exact := obligations.map fun req =>
    (req, candidateDeclaration byName formalNames formalOrigins candidateOrigins req)
  if formalOrigins.isEmpty then return exact
  let formalGroups :=
    groupInvocations obligations (bodyInvocationOrigin (bodyInvocationShapes formal))
  let candidateGroups :=
    groupInvocations candidate (bodyInvocationOrigin (bodyInvocationShapes candidate))
  let mut aligned : Array (Option Required) := Array.replicate obligations.size none
  for (key, original) in formalGroups.toList do
    let edited := candidateGroups.getD key []
    if original.length != edited.length then continue
    -- Both lists were collected in reverse declaration order.
    for ((_, i), (req, _)) in original.zip edited do
      aligned := aligned.set! i (some req)
  -- A scope number can belong to a different invocation after a move or a body edit,
  -- even when every original kernel name is present in the candidate.
  let reserved := Std.HashSet.ofArray (aligned.filterMap (fun matched => matched.map (·.name)))
  return (exact.zip aligned).map fun ((req, cand?), matched?) =>
    (req, matched?.or (cand?.filter (fun cand => !reserved.contains cand.name)))

/-- Constructors and projections carry the hygiene of the matched generated type. -/
private def addGeneratedNames (names : Std.HashMap Name Name) (req cand : Required) :
    Std.HashMap Name Name := Id.run do
  if req.decl.userName == cand.decl.userName then return names
  let names := names.insert req.name cand.name
  let add (names : Std.HashMap Name Name) (pair : Name × Name) :=
    if pair.1 != pair.2 && pair.1.eraseMacroScopes == pair.2.eraseMacroScopes then
      names.insert pair.1 pair.2 else names
  let (.inductInfo expected, .inductInfo actual) := (req.info, cand.info) | return names
  let names := (expected.ctors.zip actual.ctors).foldl add names
  let some expected := getStructureInfo? req.decl.env req.name | return names
  let some actual := getStructureInfo? cand.decl.env cand.name | return names
  let mut names := ((structureProjections expected).zip (structureProjections actual)).foldl add names
  for field in getStructureFieldsFlattened req.decl.env req.name (includeSubobjectFields := false) do
    for lookup in [getEffectiveDefaultFnForField?, getAutoParamFnForField?] do
      let (some before, some after) := (lookup req.decl.env req.name field, lookup cand.decl.env cand.name field)
        | continue
      names := add names (before, after)
  return names

/-- Run the comparison of every statement declaration plus the candidate validation. -/
def verifyAgainst (pc : Processed) (declarations : Array (Required × Option Required))
    (candDecls : Array Decl) (opts : Options) (useDefEq : Bool) (sorried : Array Name)
    (reports : Array DeclReport) (displayName : Required → Option Required → Name)
    (negate : Bool) (derived : NameSet := {})
    (cancelTk? : Option IO.CancelToken := none) : IO VerifyOutcome := do
  checkCancellation cancelTk?
  let envC := pc.state.env
  let generatedNames := declarations.foldl (init := ({} : Std.HashMap Name Name)) fun names (req, cand?) =>
    match cand? with
    | some cand => addGeneratedNames names req cand
    | none => names
  let mut tool : Msgs := {}
  let mut failed : Array Name := #[]
  for (req, cand?) in declarations do
    checkCancellation cancelTk?
    let name := displayName req cand?
    let displayed := { req with decl := { req.decl with userName := name } }
    let errs ← compareDecl envC opts useDefEq sorried displayed cand? negate derived generatedNames
    for e in errs do
      tool := tool.error e
    if !errs.isEmpty then failed := failed.push name
  checkCancellation cancelTk?
  -- Every declaration of the candidate must be complete.
  for w in validationMessages reports do
    tool := tool.error w
  for r in reports do
    if r.failed then failed := failed.push r.decl.userName
  if usesOpenPrivate pc then
    tool := tool.error "Candidate uses banned 'open private' command"
    failed := failed ++ candDecls.map (·.userName)
  let okay := !pc.hasErrors && tool.errors.isEmpty
  let failedStrs := (failed.foldl (fun (acc : Array Name) n => if acc.contains n then acc else acc.push n) #[]).map toString
  return { okay, toolMsgs := tool, failed := failedStrs }

/-- A proof may rely on a candidate axiom only when the statement declares its exact signature. -/
private def matchingStatementAxioms (formal candidate : Array Required) : Array Name :=
  formal.filterMap fun r => do
    guard (r.decl.syn.kind == "axiom")
    let c ← candidate.find? fun c => c.decl.userName == r.decl.userName && c.decl.syn.kind == "axiom"
    guard (r.info.levelParams.length == c.info.levelParams.length)
    guard (r.info.type == c.info.instantiateTypeLevelParams (r.info.levelParams.map Level.param))
    return c.name

private def hygieneIndependentSyntax (stx : Syntax) : Syntax :=
  stx.rewriteBottomUp fun
    | .ident info raw name _ => .ident info raw name.eraseMacroScopes []
    | .node info kind children => .node info kind.eraseMacroScopes children
    | other => other

private abbrev HygienicProofKey := Name × Option Syntax

/-- Map public names to the source positions and syntax of the permitted expanded proofs. -/
private def permittedHygienicProofs (decls : Array Decl) (names : Array Name) :
    Array HygienicProofKey := Id.run do
  let hygienic := decls.filter fun decl =>
    decl.generated && decl.syn.isTheorem && decl.name?.any (·.hasMacroScopes)
  let byPosition := hygienic.foldl (init := ({} : Std.HashMap Name (Array Syntax))) fun found decl =>
    let key := declarationKey decl true
    found.insert key ((found.getD key #[]).push decl.syn.decl)
  return hygienic.filterMap fun decl => do
    guard (names.any (nameEndsWith decl.userName))
    let position := declarationKey decl true
    let siblings := byPosition.getD position #[]
    -- Scope numbers can change between passes. Prefer the source position and,
    -- for declarations sharing it, the expanded syntax if that is distinct.
    if siblings.size == 1 then return (position, none)
    let shape := hygieneIndependentSyntax decl.syn.decl
    if (siblings.filter (fun stx => hygieneIndependentSyntax stx == shape)).size == 1 then
      return (position, some shape)
    return (declarationKey decl, none)

def verifyProof (base : BaseEnv) (args : Json) (cancelTk? : Option IO.CancelToken) : EngineM Json := do
  let t0 ← tryIO nowMs
  let formalText ← Args.str args "formal_statement"
  let content ← Args.str args "content"
  let common ← CommonArgs.parse args
  let permitted := (← Args.strList? args "permitted_sorries").getD #[]
  let useDefEq ← Args.bool args "use_def_eq" true
  let verifyNegation ← Args.bool args "verify_negation" false
  let allowStatementAxioms ← Args.bool args "allow_statement_axioms" false
  let allowBvDecide ← Args.bool args "allow_bv_decide" false
  let cfg := common.toConfig cancelTk?
  -- The formal statement.
  let tf0 ← tryIO nowMs
  let pf ← runProcess base cfg formalText common.timeoutSeconds
  let tf1 ← tryIO nowMs
  if pf.hasErrors then
    let msgs ← tryLeanIO common.timeoutSeconds (bucketMessages pf.allMessages cancelTk?)
    userError s!"formal_statement does not compile: {msgs.errors.getD 0 ""}"
  let formalDecls ← tryIO (collectElaboratedDecls pf)
  let formal ← tryIO (requiredDecls pf formalDecls)
  -- Skip permitted candidate proofs at declaration elaboration, including in macro expansions.
  let permittedNames := permitted.map String.toName
  let tc0 ← tryIO nowMs
  let permittedKeys ← if permittedNames.isEmpty then pure (#[] : Array HygienicProofKey) else do
    let parsed ← runProcess base { cfg with elaborate := false } content common.timeoutSeconds
    if let some (_, discovered) ← discoverExpandedDeclarations base cfg parsed content common.timeoutSeconds then
      pure (permittedHygienicProofs discovered permittedNames)
    else pure #[]
  let cfgC :=
    if permitted.isEmpty then cfg
    else { cfg with skipExpandedProofs := .some fun ns decl =>
      let name := qualifyDeclName ns decl[1][1][0].getId
      if name.hasMacroScopes then
        let position := expandedProofKey ns decl true
        let exact := expandedProofKey ns decl
        permittedKeys.any fun (key, shape?) =>
          match shape? with
          | some shape => position == key && hygieneIndependentSyntax decl == shape
          | none => position == key || exact == key
      else permittedNames.any (nameEndsWith name) }
  let pc ← runProcess base cfgC content common.timeoutSeconds
  let tc1 ← tryIO nowMs
  let candDecls ← tryIO (collectElaboratedDecls pc)
  let reported := stableGeneratedNames candDecls
  if !permittedNames.isEmpty && !pc.hasErrors then
    let confirmed := permittedHygienicProofs reported permittedNames
    if confirmed != permittedKeys then
      userError "Permitted declarations changed during elaboration"
  let candidate ← tryIO (requiredDecls pc candDecls)
  let sorried := formal.filter (·.sorriedDef) |>.map (·.name)
  let td0 ← tryIO nowMs
  let assumptions := if allowStatementAxioms then matchingStatementAxioms formal candidate else #[]
  let patterns := if allowBvDecide then #["Lean.ofReduceBool", "*.bv_decide*", "*bvDecide*", "Std.Tactic.BVDecide.*"] else #[]
  let reports ← tryLeanIO common.timeoutSeconds <|
    reportDecls pc reported patterns permittedNames assumptions cancelTk?
  -- A statement axiom may be omitted. If the candidate reuses its name for a
  -- definition or theorem, compare the declarations so it cannot specialize the assumption.
  let obligations := formal.filter fun r =>
    r.decl.syn.kind != "axiom" || candidate.any fun c =>
      c.decl.userName == r.decl.userName && c.decl.syn.kind != "axiom"
  let paired := pairDeclarations formal candidate obligations
  let formalAliases := generatedAliases (stableGeneratedNames formalDecls)
  let candidateAliases := generatedAliases reported
  let displayName (req : Required) (cand? : Option Required) :=
    let name := formalAliases.getD req.name req.decl.userName
    match cand? with
    | some cand => candidateAliases.getD cand.name name
    | none => name
  let outcome ← tryLeanIO common.timeoutSeconds <|
    verifyAgainst pc paired reported pc.opts useDefEq sorried reports displayName false (cancelTk? := cancelTk?)
  let formalTheorems := formal.filter (·.decl.syn.isTheorem) |>.map (toString ·.decl.userName)
  let negation? ←
    if verifyNegation then
      if formalTheorems.isEmpty then
        let tool := ({} : Msgs).error "Cannot verify a negation without a named theorem in formal_statement"
        pure (some { okay := false, toolMsgs := tool, failed := #[] })
      else
        let derived := derivedAnswerDefs pf.state.env sorried
        let neg ← tryLeanIO common.timeoutSeconds <|
          verifyAgainst pc paired reported pc.opts useDefEq sorried reports displayName true derived cancelTk?
        pure (some neg)
    else pure none
  let td1 ← tryIO nowMs
  let fields ← tryLeanIO common.timeoutSeconds <|
    baseResponse pc outcome.toolMsgs t0 #[
      ("formal_statement_ms", tf1 - tf0), ("declarations_ms", td1 - td0),
      ("candidate_ms", tc1 - tc0)] cancelTk?
  -- Private field for the gateway's optional Comparator step: what the statement declares.
  let formalDefs := formal.filter (·.sorriedDef) |>.map (toString ·.decl.userName)
  let macroScoped := formal.any fun r => (r.decl.syn.isTheorem || r.sorriedDef) && r.decl.userName.hasMacroScopes
  let manifest := [("theorems", toJson formalTheorems), ("definitions", toJson formalDefs)]
  let manifest := if macroScoped then manifest ++ [("macro_scoped", toJson true)] else manifest
  let mut obj := fields.toList ++ [
    ("okay", Json.bool outcome.okay),
    ("failed_declarations", toJson outcome.failed),
    ("_formal_declarations", Json.mkObj manifest)]
  if let some neg := negation? then
    obj := obj ++ [("negation", Json.mkObj [
      ("okay", Json.bool neg.okay), ("tool_messages", toJson neg.toolMsgs),
      ("failed_declarations", toJson neg.failed)])]
  return Json.mkObj obj

end EurekaEngine
