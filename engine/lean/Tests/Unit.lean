import Tests.Arguments
import Tests.Check
import Tests.Disprove
import Tests.Dispatch
import Tests.Extract
import Tests.Lemmas
import Tests.Merge
import Tests.Repair
import Tests.Transform
import Tests.Verification
import Tests.Selection
import Tests.Source
import Tests.Worker

def main (args : List String) : IO Unit := do
  if args.head? == some "--strict-request" then return ← Tests.strictPeer args
  Tests.arguments
  Tests.checkOptions
  Tests.deadlines
  Tests.selection
  Tests.sourceEdits
  Lean.initSearchPath (← Lean.findSysroot)
  unsafe Lean.enableInitializersExecution
  let env ← EurekaEngine.importModulesCompat #[{ module := `Init }] {}
  Tests.sourceTransforms env
  Tests.eraseLocalProofs env
  Tests.normalization env
  Tests.normalizationScopes env
  Tests.declarationRenames env
  let (header, _, _) ← Lean.Parser.parseHeader (Lean.Parser.mkInputContext "import Init\n" "-")
  let base : EurekaEngine.BaseEnv := { env, name := "core", headerText := "import Init", imports := Lean.Elab.headerToImports header }
  Tests.checkDiagnostics base
  Tests.importHandling base
  Tests.workerRequests base
  Tests.strictRequests base
  Tests.workerStartup base
  Tests.workerPipeFailures base
  Tests.toolDispatch env
  Tests.publishedInputErrors base
  Tests.verification env
  Tests.compareDeclarations env
  Tests.verifyOpaqueValues env
  Tests.verifyAllowedProofs env
  Tests.verifyStatementAxioms env
  Tests.verifyQuantifiedNegations env
  Tests.repairEdits env
  Tests.returnedLineEndings
  Tests.proofHoles env
  Tests.repairDecisions env
  Tests.repairPasses env
  Tests.simplifyBinders env
  Tests.suggestedProofEdits env
  Tests.simplifySelectedProofs env
  Tests.scopedProofRepairs env
  Tests.mergeComparisons env
  Tests.mergeDecisions env
  Tests.mergeScopes env
  Tests.lemmaLifting env
  Tests.extractionTypeHashes base
  Tests.extractAnonymousExamples base
  Tests.extraction env
  Tests.extractionWithoutProofs env
  Tests.disproofAttempts env
