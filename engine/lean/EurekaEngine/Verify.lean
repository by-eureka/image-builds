/-
Eureka Engine: `verify_proof`.

Elaborates the formal statement and the candidate separately on the same imports,
then checks that every declaration of the statement is provided by the candidate
with the same kind and type (and value, for definitions that are not sorried),
that the candidate's declarations are complete (no sorry, no disallowed axioms,
no unsafe code), and optionally whether the candidate proves the negation.
-/
import Lean
import EurekaEngine.Compat
import EurekaEngine.Util
import EurekaEngine.Frontend
import EurekaEngine.Decls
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

/-- Replace the sorried definitions by free variables so neither side unfolds them. Returns the
local context holding the variables and the rewritten expressions. -/
def abstractSorried (env : Environment) (sorried : Array Name) (es : Array Expr) : MetaM (LocalContext × Array Expr) := do
  let mut lctx ← getLCtx
  let mut subst : Array (Name × Expr) := #[]
  let rewrite (bindings : Array (Name × Expr)) (e : Expr) : Expr := e.replace fun
    | .const c _ => (bindings.find? (·.1 == c)).map (·.2)
    | _ => none
  for n in sorried do
    let some ci := env.find? n | continue
    -- Only non-polymorphic constants can become variables; others stay constants.
    if !ci.levelParams.isEmpty then continue
    let fvarId ← mkFreshFVarId
    lctx := lctx.mkLocalDecl fvarId n (rewrite subst ci.type)
    subst := subst.push (n, .fvar fvarId)
  return (lctx, es.map (rewrite subst))

/-- Are the two types the same, up to `use_def_eq`? Both are checked in `env` (the candidate's
environment), with the sorried definitions of the statement treated as opaque variables. -/
def typesMatch (env : Environment) (opts : Options) (useDefEq : Bool) (sorried : Array Name)
    (expected got : Expr) : IO Bool := do
  if expected == got then return true
  if !useDefEq then return false
  runMetaIn env opts do
    let (lctx, es) ← abstractSorried env sorried #[expected, got]
    let e := es[0]!
    let g := es[1]!
    if e == g then return true
    if e.hasLooseBVars || g.hasLooseBVars then return false
    return kernelIsDefEq env lctx e g

/-- Pretty-print an expression in an environment at the root scope. -/
def ppIn (env : Environment) (opts : Options) (e : Expr) : IO String := do
  runMetaIn env opts do
    return (← ppExpr e).pretty

/-- The negation of a theorem statement for `verify_negation`: sorried definitions that occur
in the type or its answer binders are universally quantified, in declaration order. -/
def negatedType (env : Environment) (opts : Options) (sorried : Array Name) (type : Expr) : IO Expr := do
  runMetaIn env opts do
    let (lctx, es) ← abstractSorried env sorried #[type]
    let body := mkNot es[0]!
    withLCtx lctx (← getLocalInstances) do
      let fvars := sorried.filterMap fun n => lctx.findFromUserName? n |>.map (.fvar ·.fvarId)
      mkForallFVars fvars body (usedOnly := true)

/-- Compare one required declaration against the candidate. Returns tool errors. -/
def compareDecl (envC : Environment) (opts : Options) (useDefEq : Bool) (sorried : Array Name)
    (req : Required) (cand? : Option Required) (negate : Bool) : IO (Array String) := do
  let n := req.decl.userName
  if negate && req.sorriedDef then return #[]
  let some cand := cand? | return #[s!"Missing required declaration '{n}'"]
  if req.decl.syn.kind != cand.decl.syn.kind && !(req.decl.syn.kind == "theorem" && cand.decl.syn.kind == "theorem") then
    return #[s!"Kind mismatch for '{n}': candidate has {kindWord cand.decl} but expected {kindWord req.decl}"]
  -- Instantiate the candidate's universe parameters with the statement's names.
  let what := if req.decl.syn.isTheorem then "Theorem" else "Definition"
  if req.info.levelParams.length != cand.info.levelParams.length then
    return #[s!"{what} '{n}' does not match expected signature: universe parameters differ"]
  let levels := req.info.levelParams.map Level.param
  let candType := cand.info.instantiateTypeLevelParams levels
  let expectedType ← if negate && req.decl.syn.isTheorem then
    negatedType req.decl.env opts sorried req.info.type
  else pure req.info.type
  if !(← typesMatch envC opts useDefEq sorried expectedType candType) then
    return #[s!"{what} '{n}' does not match expected signature: expected type {← ppIn envC opts expectedType}, got {← ppIn envC opts candType}"]
  -- Definitions must have the same value, unless the statement left them as sorry.
  match req.info, cand.info with
  | .defnInfo _, .defnInfo _ | .opaqueInfo _, .opaqueInfo _ =>
    if !req.sorriedDef then
      let expected := req.info.value! (allowOpaque := true)
      let actual := (cand.info.value! (allowOpaque := true)).instantiateLevelParams cand.info.levelParams levels
      if !(← typesMatch envC opts useDefEq sorried expected actual) then
        return #[s!"Definition '{n}' does not match expected signature: expected value {← ppIn envC opts expected}, got {← ppIn envC opts actual}"]
  | .inductInfo rv, .inductInfo cv =>
    if rv.ctors != cv.ctors || rv.numParams != cv.numParams || rv.numIndices != cv.numIndices then
      return #[s!"Definition '{n}' does not match expected signature: constructors differ"]
    for c in rv.ctors do
      match envC.find? c, req.decl.env.find? c with
      | some cc, some rc =>
        if !(← typesMatch envC opts useDefEq sorried rc.type (cc.instantiateTypeLevelParams levels)) then
          return #[s!"Definition '{c}' does not match expected signature: expected type {← ppIn envC opts rc.type}, got {← ppIn envC opts cc.type}"]
      | _, _ => return #[s!"Missing required declaration '{c}'"]
  | .axiomInfo _, .axiomInfo _ => pure ()
  | .defnInfo _, _ | _, .defnInfo _ =>
    return #[s!"Kind mismatch for '{n}': candidate has {kindWord cand.decl} but expected {kindWord req.decl}"]
  | _, _ => pure ()
  return #[]

structure VerifyOutcome where
  okay : Bool
  toolMsgs : Msgs
  failed : Array String

/-- Run the comparison of every statement declaration plus the candidate validation. -/
def verifyAgainst (pc : Processed) (formal : Array Required) (candidate : Array Required)
    (candDecls : Array Decl) (opts : Options) (useDefEq : Bool) (sorried : Array Name)
    (reports : Array DeclReport) (negate : Bool) : IO VerifyOutcome := do
  let envC := pc.state.env
  let mut tool : Msgs := {}
  let mut failed : Array Name := #[]
  for req in formal do
    let cand? := candidate.find? fun c => c.decl.userName == req.decl.userName
    let errs ← compareDecl envC opts useDefEq sorried req cand? negate
    for e in errs do
      tool := tool.error e
    if !errs.isEmpty then failed := failed.push req.decl.userName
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
    let msgs ← tryIO (bucketMessages pf.allMessages)
    userError s!"formal_statement does not compile: {msgs.errors.getD 0 ""}"
  let formalDecls ← tryIO (collectDecls pf)
  let formal ← tryIO (requiredDecls pf formalDecls)
  -- The candidate; the proofs of permitted sorries are not elaborated.
  let permittedNames := permitted.map String.toName
  let cfgC ←
    if permitted.isEmpty then pure cfg
    else do
      let decls ← tryIO (scanDecls base cfg content)
      let skip : Std.HashSet Nat := decls.foldl (fun s (d, n) =>
        if d.isTheorem && permittedNames.any (fun p => p == n || nameEndsWith n p) then s.insert d.cmdIndex else s) {}
      pure { cfg with skipProofs := .some fun i => skip.contains i }
  let tc0 ← tryIO nowMs
  let pc ← runProcess base cfgC content common.timeoutSeconds
  let tc1 ← tryIO nowMs
  let candDecls ← tryIO (collectDecls pc)
  let candidate ← tryIO (requiredDecls pc candDecls)
  let sorried := formal.filter (·.sorriedDef) |>.map (·.name)
  let td0 ← tryIO nowMs
  let assumptions := if allowStatementAxioms then matchingStatementAxioms formal candidate else #[]
  let patterns := if allowBvDecide then #["Lean.ofReduceBool", "*.bv_decide*", "*bvDecide*", "Std.Tactic.BVDecide.*"] else #[]
  let reports ← tryIO (reportDecls pc candDecls patterns permittedNames assumptions)
  -- A statement axiom may be omitted. If the candidate reuses its name for a
  -- definition or theorem, compare the declarations so it cannot specialize the assumption.
  let obligations := formal.filter fun r =>
    r.decl.syn.kind != "axiom" || candidate.any fun c =>
      c.decl.userName == r.decl.userName && c.decl.syn.kind != "axiom"
  let outcome ← tryIO <| verifyAgainst pc obligations candidate candDecls pc.opts useDefEq sorried reports false
  let negation? ←
    if verifyNegation then
      let neg ← tryIO <| verifyAgainst pc obligations candidate candDecls pc.opts useDefEq sorried reports true
      pure (some neg)
    else pure none
  let td1 ← tryIO nowMs
  let t1 ← tryIO nowMs
  let fields ← tryIO <| baseResponse pc outcome.toolMsgs #[
    ("total_ms", t1 - t0), ("formal_statement_ms", tf1 - tf0), ("declarations_ms", td1 - td0), ("candidate_ms", tc1 - tc0)]
  -- Private field for the gateway's optional Comparator step: what the statement declares.
  let formalTheorems := formal.filter (·.decl.syn.isTheorem) |>.map (toString ·.decl.userName)
  let formalDefs := formal.filter (·.sorriedDef) |>.map (toString ·.decl.userName)
  let mut obj := fields.toList ++ [
    ("okay", Json.bool outcome.okay),
    ("failed_declarations", toJson outcome.failed),
    ("_formal_declarations", Json.mkObj [("theorems", toJson formalTheorems), ("definitions", toJson formalDefs)])]
  if let some neg := negation? then
    obj := obj ++ [("negation", Json.mkObj [
      ("okay", Json.bool neg.okay), ("tool_messages", toJson neg.toolMsgs),
      ("failed_declarations", toJson neg.failed)])]
  return Json.mkObj obj

end EurekaEngine
