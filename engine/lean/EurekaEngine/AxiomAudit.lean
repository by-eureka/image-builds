import Lean
import EurekaEngine.Compat
import EurekaEngine.Util

open Lean

namespace EurekaEngine

private unsafe def preservesLocalConstants (after : PHashMap Name ConstantInfo)
    (oldNode newNode : PersistentHashMap.Node Name ConstantInfo) : Bool := Id.run do
  if ptrEq oldNode newNode then return true
  let sameEntry := fun name info => (after.find? name).any (ptrEq info)
  let scan := fun node => ({ root := node } : PHashMap Name ConstantInfo).foldl
    (fun ok name info => ok && sameEntry name info) true
  let .entries oldEntries := oldNode | return scan oldNode
  let .entries newEntries := newNode | return scan oldNode
  for i in [:oldEntries.size] do
    let entry := oldEntries[i]!
    let current := newEntries[i]?.getD .null
    if ptrEq entry current then continue
    match entry, current with
    | .entry name info, _ => unless sameEntry name info do return false
    | .ref previous, .ref next => unless preservesLocalConstants after previous next do return false
    | .ref previous, _ => unless scan previous do return false
    | .null, _ => continue
  return true

private unsafe def retainsAuditContextImpl (before after : Environment) : Bool :=
  !before.isExporting && !after.isExporting &&
    ptrEq before.header after.header &&
    ptrEq before.constants.map₁ after.constants.map₁ &&
    ptrEq before.const2ModIdx after.const2ModIdx &&
    preservesLocalConstants after.constants.map₂ before.constants.map₂.root after.constants.map₂.root

/-- A compiled audit can reuse a summary if its kernel constants and import metadata are
still present. Compare shared trie nodes first so ordinary command extensions are cheap. -/
@[implemented_by retainsAuditContextImpl]
private def retainsAuditContext (_ _ : Environment) : Bool := false

private structure Dependencies where
  axioms : Array Name := #[]
  next : List Name := []
  cacheable : Bool := true

private def axiomDependencies (env importEnv : Environment) (root : Bool) (name : Name) :
    Dependencies := Id.run do
  -- A compiled module can expose only the type of an imported proof. Use the module's audit.
  if env.header.isModule && isImportedConstant env name then
    let _ : MonadEnv (StateM Environment) := { getEnv := get, modifyEnv := modify }
    return { axioms := StateT.run' (m := Id) (Lean.collectAxioms name) importEnv }
  -- The kernel map retains the checked proof and its dependencies in the private view.
  let checked? := if env.isExporting then none else env.toKernelEnv.find? name
  let some info := checked?.orElse (fun _ => env.find? name) | return { cacheable := false }
  let cacheable := checked?.isSome && (!root || match info with
    | .axiomInfo _ => false
    | _ => true)
  if let .axiomInfo assumption := info then
    -- An assumption used by another declaration can depend on further assumptions in its type.
    return {
      axioms := #[name]
      next := if root then [] else assumption.type.getUsedConstants.toList
      cacheable }
  let mut next := info.type.getUsedConstants.toList
  if let .inductInfo inductiveInfo := info then
    if isLocalConstant env name then next := inductiveInfo.ctors ++ next
  if let some value := constValue? info then next := value.getUsedConstants.toList ++ next
  return { next, cacheable }

/-- A saved theorem elaboration and its auxiliary constants. Other declarations are read
from the selected proof's environment. -/
structure ProofReplay where
  root : Name
  env : Environment
  auxiliaries : Std.HashSet Name

private structure Traversal where
  pending : List (Name × Option ProofReplay)
  visited : Std.HashSet (Name × Option Name) := {}
  seenAxioms : Std.HashSet Name := {}
  axioms : Array Name := #[]
  cacheable : Bool := true
  includeRootAxiomType : Bool := false

private abbrev Summaries := Std.HashMap Name (Array Name)

private def Traversal.step (state : Traversal) (env importEnv : Environment) (root : Name)
    (stopAt : Array Name) (summaries? : Option Summaries)
    (replayed? : Option ProofReplay := none) : Traversal := Id.run do
  let mut state := state
  let (name, parent?) :: rest := state.pending | return state
  state := { state with pending := rest }
  if name != root && stopAt.contains name then return state
  let key := (name, parent?.map (·.root))
  if state.visited.contains key then
    -- A summary is safe to splice in everywhere only if its root is outside a cycle.
    return { state with cacheable := state.cacheable && name != root }
  state := { state with visited := state.visited.insert key }
  let isRoot := name == root
  let cached? := if isRoot || parent?.isSome then none else summaries?.bind (·[name]?)
  let local? := replayed?.orElse (fun _ => parent?)
  let deps : Dependencies := match cached? with
    | some axioms => { axioms := axioms }
    | none => axiomDependencies (local?.elim env (·.env)) importEnv
        (isRoot && !state.includeRootAxiomType) name
  for axiomName in deps.axioms do
    unless state.seenAxioms.contains axiomName do
      state := { state with
        seenAxioms := state.seenAxioms.insert axiomName
        axioms := state.axioms.push axiomName }
  return { state with
    pending := deps.next.map (fun dep => (dep, local?.filter (·.auxiliaries.contains dep))) ++ state.pending
    cacheable := state.cacheable && deps.cacheable }

/-- Collect axioms from local declarations and an imported proof environment. -/
def collectAxiomsExceptWithImports (env importEnv : Environment) (root : Name)
    (stopAt : Array Name) : Array Name := Id.run do
  let mut state : Traversal := { pending := [(root, none)] }
  while !state.pending.isEmpty do
    state := state.step env importEnv root stopAt none
  return state.axioms

/-- Axioms used by a constant, stopping at each permitted declaration in `stopAt`. -/
def collectAxiomsExcept (env : Environment) (root : Name) (stopAt : Array Name) : Array Name :=
  collectAxiomsExceptWithImports env env root stopAt

private def runAudit (env importEnv : Environment) (root : Name) (stopAt : Array Name)
    (cancelTk? : Option IO.CancelToken) (summaries? : Option Summaries := none)
    (replay? : Option (Name → IO (Option ProofReplay)) := none)
    (includeRootAxiomType : Bool := false) : IO Traversal := do
  let mut state : Traversal := { pending := [(root, none)], includeRootAxiomType }
  while !state.pending.isEmpty do
    checkCancellation cancelTk?
    let (name, parent?) := state.pending.head!
    let replayed? ← match replay? with
      | some replay =>
        if parent?.isNone && (name == root || !(summaries?.any (·.contains name))) &&
            !state.visited.contains (name, none) &&
            (name == root || !stopAt.contains name) then replay name
        else pure none
      | none => pure none
    state := state.step env importEnv root stopAt summaries? replayed?
  checkCancellation cancelTk?
  return state

/-- Walk proof dependencies while honoring the worker deadline. -/
def auditAxioms (env importEnv : Environment) (root : Name) (stopAt : Array Name)
    (cancelTk? : Option IO.CancelToken) : IO (Array Name) := do
  return (← runAudit env importEnv root stopAt cancelTk?).axioms

/-- The printed axioms after restoring any required proof. The print command includes
dependencies in the type of a root axiom. -/
def auditPrintedAxioms (env : Environment) (root : Name) (replay : Name → IO (Option ProofReplay))
    (cancelTk? : Option IO.CancelToken) : IO (Option (Array Name)) := do
  let restored ← IO.mkRef false
  let replay (name : Name) := do
    let result ← replay name
    if result.isSome then restored.set true
    return result
  let result ← runAudit env env root #[] cancelTk? (replay? := some replay) (includeRootAxiomType := true)
  return if ← restored.get then some result.axioms else none

/-- Request-local summaries for a batch of declarations with the same audit policy. -/
structure AxiomAuditCache where
  private mk ::
  private auditedImports? : Option Environment
  private stopAt : Array Name
  private env? : Option Environment := none
  private summaries : Summaries := {}

def AxiomAuditCache.empty (auditedImports? : Option Environment) (stopAt : Array Name) :
    AxiomAuditCache :=
  { auditedImports?, stopAt }

/-- Reuse the ordered axioms of already-audited proof dependencies. A root on a cycle,
a missing dependency, or a root axiom's shortened traversal cannot supply a summary. -/
def AxiomAuditCache.audit (cache : AxiomAuditCache) (env : Environment)
    (root : Name) (cancelTk? : Option IO.CancelToken)
    (replay? : Option (Name → IO (Option ProofReplay)) := none) :
    IO (Array Name × AxiomAuditCache) := do
  checkCancellation cancelTk?
  let summaries := if cache.env?.any (retainsAuditContext · env) then cache.summaries else {}
  let result ← runAudit env (cache.auditedImports?.getD env) root cache.stopAt cancelTk?
    (if env.isExporting then none else some summaries) replay?
  -- Limit retained data when proofs accumulate many distinct assumptions across the file.
  let summaries :=
    if !env.isExporting && result.cacheable && !cache.stopAt.contains root && result.axioms.size ≤ 64
    then summaries.insert root result.axioms else summaries
  return (result.axioms, { cache with env? := some env, summaries })
