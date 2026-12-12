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

/-- Print the test's name before entering it, including when the runner stops mid-test. -/
private def runNativeTest (name : String) (test : IO Unit) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"Running {name}"
  err.flush
  test

macro "run_test " test:term : doElem => do
  let fn := if test.raw.isOfKind ``Lean.Parser.Term.app then test.raw[0] else test.raw
  let label := Lean.quote fn.getId.toString
  `(doElem| runNativeTest $label $test)

private def runTransformTests (env : Lean.Environment) : IO Unit := do
  run_test Tests.sourceTransforms env
  run_test Tests.eraseGeneratedProofArguments env
  run_test Tests.eraseDeclarationSignatures env
  run_test Tests.eraseSectionParameters env
  run_test Tests.eraseUniverseBodyReferences env
  run_test Tests.eraseLocalProofs env
  run_test Tests.eraseInferredHaveTypes env
  run_test Tests.eraseManyInferredHaves env
  run_test Tests.eraseHaveRepeatedAcrossGoals env
  run_test Tests.eraseInferredHaveCancellation env
  run_test Tests.eraseHaveSelection env
  run_test Tests.eraseWrittenMacroHaves env
  run_test Tests.rewrittenNumeralTypes env
  run_test Tests.normalization env
  run_test Tests.normalizationNotationCancellation env
  run_test Tests.normalizationNameScopes env
  run_test Tests.normalizationScopes env
  run_test Tests.normalizationLocalSettings env
  run_test Tests.normalizationValueFailsafe env
  run_test Tests.normalizationGeneratedNames env
  run_test Tests.normalizationDiagnosticFailsafe env
  run_test Tests.commandLocalOpens env
  run_test Tests.namespaceOpens env
  run_test Tests.declarationRenames env
  run_test Tests.renameOpenSelectors env
  run_test Tests.generatedDeclarationRenames env

private def runFrontendAndWorkerTests (base : EurekaEngine.BaseEnv) : IO Unit := do
  run_test Tests.frontendDeadlines base
  run_test Tests.diagnosticDeadlines
  run_test Tests.asyncProofDiagnostics base
  run_test Tests.asyncCommandCancellation base
  run_test Tests.diagnosticTiming base
  run_test Tests.checkDiagnostics base
  run_test Tests.checkSharedGoalDiagnostics base
  run_test Tests.checkRemainingGoals base
  run_test Tests.checkSelectedDependencies base
  run_test Tests.checkSelectedWhereDeclarations base
  run_test Tests.checkPrintedAxioms base
  run_test Tests.checkGeneratedDeclarations base
  run_test Tests.checkGeneratedMutualDeclarations base
  run_test Tests.checkGeneratedSelection base
  run_test Tests.declarationAttribution base
  run_test Tests.commandConstantInventory base
  run_test Tests.scratchContexts base
  run_test Tests.importHandling base
  run_test Tests.importOrder base
  run_test Tests.workerRequests base
  run_test Tests.expiredRequestDispatch base
  run_test Tests.strictRequests base
  run_test Tests.strictReplyIsolation base
  run_test Tests.strictReaderLifetimes
  run_test Tests.workerStartup
  run_test Tests.workerPipeFailures base
  run_test Tests.toolDispatch base.env
  run_test Tests.publishedInputErrors base

private def runVerificationTests (env : Lean.Environment) : IO Unit := do
  run_test Tests.verification env
  run_test Tests.verifyComparisonCancellation env
  run_test Tests.declarationAuditCancellation env
  run_test Tests.declarationAuditOrder env
  run_test Tests.declarationAuditSnapshots env
  run_test Tests.verifyGeneratedDeclarations env
  run_test Tests.verifyStableGeneratedDiagnostics env
  run_test Tests.verifyRepairedHygienicProofs env
  run_test Tests.verifyRepairedHygienicValues env
  run_test Tests.verifyGeneratedInvocationGroups env
  run_test Tests.verifyHygienicDeclarations env
  run_test Tests.verifyHygienicTypes env
  run_test Tests.verifyReorderedGeneratedTypes env
  run_test Tests.compareDeclarations env
  run_test Tests.verifyNumeralDiagnostics env
  run_test Tests.verifyRepairedDefinition env
  run_test Tests.verifyOpaqueValues env
  run_test Tests.verifyAbstractAnswerDefinitions env
  run_test Tests.verifyAllowedProofs env
  run_test Tests.verifyDeclarationVisibility env
  run_test Tests.verifyModuleImports env
  run_test Tests.verifyModuleAxiomPolicy env
  run_test Tests.verifyStatementAxioms env
  run_test Tests.verifyQuantifiedNegations env
  run_test Tests.verifyIndexedConstructors env
  run_test Tests.verifyStructureProjections env
  run_test Tests.verifyStructureDefaults env
  run_test Tests.verifyGeneratedStructureDefaults env
  run_test Tests.verifyDependentNegation env
  run_test Tests.verifyNegationWithAnswerAliases env
  run_test Tests.verifyNegationWithUnquantifiedAnswers env
  run_test Tests.permittedMutualProofs env
  run_test Tests.permittedGeneratedProofs env
  run_test Tests.permittedHygienicProofs env

private def runRepairTests (env : Lean.Environment) : IO Unit := do
  run_test Tests.repairEdits env
  run_test Tests.simpArgumentEdits env
  run_test Tests.simplifyTacticCandidates env
  run_test Tests.returnedLineEndings
  run_test Tests.proofHoles env
  run_test Tests.repairDecisions env
  run_test Tests.repairPasses env
  run_test Tests.repairSelection env
  run_test Tests.terminalRepairBoundaries env
  run_test Tests.terminalRepairLineEndings env
  run_test Tests.terminalRepairMacroProofs env
  run_test Tests.insertWrittenMacroPlaceholders env
  run_test Tests.repairPrefixedGeneratedProof env
  run_test Tests.removeExtraneousMacroTactics env
  run_test Tests.sharedExtraneousTactics env
  run_test Tests.terminalRepairMixedGoals env
  run_test Tests.nestedOpenGoalRepairs env
  run_test Tests.batchedOpenGoalLookups env
  run_test Tests.terminalRepairElaboratedHoles env
  run_test Tests.nestedOptionRepairs env
  run_test Tests.selectedOptionRepairs env
  run_test Tests.simplifyBinders env
  run_test Tests.simplifyAlternatives env
  run_test Tests.simplifyTacticLayout env
  run_test Tests.simplifyProofDependencies env
  run_test Tests.suggestedProofEdits env
  run_test Tests.simplifySelectedProofs env
  run_test Tests.simplifyGeneratedProofs env
  run_test Tests.simplifyLinterHintTrivia env
  run_test Tests.kernelTacticRepairs env
  run_test Tests.scopedProofRepairs env

private def runMergeTests (env : Lean.Environment) : IO Unit := do
  run_test Tests.mergeHeaders
  run_test Tests.mergeComparisons env
  run_test Tests.mergeChallengeSignatures env
  run_test Tests.mergeAlternateComments env
  run_test Tests.mergeDecisions env
  run_test Tests.mergeGeneratedProofs env
  run_test Tests.mergeScopes env
  run_test Tests.mergeSimpRegistrations env
  run_test Tests.mergeSimpPatterns env

private def runLemmaTests (env : Lean.Environment) : IO Unit := do
  run_test Tests.coreLemmaLifting env
  run_test Tests.generatedLemmaLifting env
  run_test Tests.liftedImplicitArguments env
  run_test Tests.liftedSectionVariables env
  run_test Tests.quotedLiftedNames env
  run_test Tests.liftedNamespaceReferences env
  run_test Tests.reconstructedLemmaCalls env
  run_test Tests.mergedLemmaBinderStyles env
  run_test Tests.liftedNumeralTypes env
  run_test Tests.typedLocalDefinitions env
  run_test Tests.copiedTacticLocals env
  run_test Tests.inferredTacticLocals env
  run_test Tests.proofOnlyUniverses env
  run_test Tests.tacticOnlyUniverses env
  run_test Tests.liftedHoleUniverses env
  run_test Tests.recursiveLemmaBodies env
  run_test Tests.liftingSiteCancellation env
  run_test Tests.mutualLemmaSnapshots env
  run_test Tests.liftingCancellationDuringPrinting env
  run_test Tests.focusedUnsolvedGoals env
  run_test Tests.repeatedHaveBodies env
  run_test Tests.closedLemmaStatements env
  run_test Tests.lemmaLifting env
  run_test Tests.repeatedTermHoles env
  run_test Tests.proofLocalScopes env
  run_test Tests.proofLocalOptions
  run_test Tests.liftTermSnapshots env

private def runExtractionTests (base : EurekaEngine.BaseEnv) : IO Unit := do
  run_test Tests.extractionTypeHashes base
  run_test Tests.extractionSyntacticShadowing base
  run_test Tests.reportedInstanceSelection base
  run_test Tests.extractionLocalOpens base
  run_test Tests.extractionPrivateOpenItem base
  run_test Tests.extractionMacroScopes base
  run_test Tests.extractionCommandScopedNotation base
  run_test Tests.extractionCommandAttributes base
  run_test Tests.extractionCommandExports base
  run_test Tests.extractionDirectAliases base
  run_test Tests.extractionDirectSimpRules base
  run_test Tests.extractionLocalSimpOverrides base
  run_test Tests.extractionNamedSimpSet base
  run_test Tests.extractionGeneratedDeclarations base
  run_test Tests.extractionGeneratedDependencies base
  run_test Tests.extractionInferredTacticDependencies base
  run_test Tests.proofStatesAtLineEnds base
  run_test Tests.proofStatesAtEndOfFile base
  run_test Tests.proofStateLookupMatchesEditor base
  run_test Tests.proofStateRequestErrors base
  run_test Tests.proofStateSnapshotDiagnostics base
  run_test Tests.proofStatesReuseRendering base
  run_test Tests.proofStateOutputLimit base
  run_test Tests.extractionNumeralTypes base
  run_test Tests.extractAnonymousExamples base
  run_test Tests.extractAnonymousInstance base
  run_test Tests.extraction base.env
  run_test Tests.extractionWithoutProofs base.env
  run_test Tests.extractMutualWithoutProofs base.env

private def runDisproofTests (env : Lean.Environment) : IO Unit := do
  run_test Tests.disproofGeneratedDeclarations env
  run_test Tests.disproofHygienicDeclarations env
  run_test Tests.disproofModuleImports env
  run_test Tests.disproofPrintedInstances env
  run_test Tests.disproofAttempts env
  run_test Tests.disproofTacticDiagnostics env
  run_test Tests.disproofAuditsCheckedStatement env
  run_test Tests.disproofSharesDependencyAudit env
  run_test Tests.disproofTacticScripts env
  run_test Tests.disproofCancellation env
  run_test Tests.disproofUniverses env
  run_test Tests.disproofNumeralTypes env
  run_test Tests.disproofDeclarationScope env
  run_test Tests.disproofLargeMutualScopes env
  run_test Tests.disproofProofOnlyUniverses env
  run_test Tests.disproofCommandLocalUniverses env
  run_test Tests.disproofMacroUniverseScopes env

private def runTestGroup (group : String) : IO Unit := do
  if group == "transform" then
    run_test Tests.arguments
    run_test Tests.checkOptions
    run_test Tests.deadlines
    run_test Tests.warmDeadlines
    run_test Tests.selection
    run_test Tests.indexedNameSelection
    run_test Tests.sourceEdits
    run_test Tests.indexedSourceRanges
    run_test Tests.coveredDiagnosticPositions
    run_test Tests.addedPersistentMapKeys
  Lean.initSearchPath (← Lean.findSysroot)
  unsafe Lean.enableInitializersExecution
  let env ← EurekaEngine.importModulesCompat #[{ module := `Init }] {}
  match group with
  | "transform" => runTransformTests env
  | "frontend" | "extract" => do
    let (header, _, _) ← Lean.Parser.parseHeader (Lean.Parser.mkInputContext "import Init\n" "-")
    let base : EurekaEngine.BaseEnv := {
      env, name := "core", headerText := "import Init", imports := Lean.Elab.headerToImports header
    }
    if group == "frontend" then runFrontendAndWorkerTests base else runExtractionTests base
  | "verification" => runVerificationTests env
  | "repair" => runRepairTests env
  | "merge-and-lift" => do
    runMergeTests env
    runLemmaTests env
  | "disproof" => runDisproofTests env
  | _ => throw <| IO.userError s!"unknown native test group '{group}'"

/-- Exit between groups so each run releases the Lean environments it loaded. -/
private def runTestGroups (groups : List String) : IO Unit := do
  let executable ← IO.appPath
  for group in groups do
    let child ← IO.Process.spawn {
      cmd := executable.toString, args := #["--group", group], stdin := .null
    }
    let status ← child.wait
    unless status == 0 do
      throw <| IO.userError s!"native test group '{group}' exited with status {status}"

def main (args : List String) : IO Unit := do
  let sourceTests := ["transform", "frontend"]
  let proofTools := ["repair", "merge-and-lift", "extract"]
  match args with
  | "--strict-request" :: _ => Tests.strictPeer args
  | ["--group", group] => runTestGroup group
  | [] => runTestGroups (sourceTests ++ ["verification"] ++ proofTools ++ ["disproof"])
  | ["--suite", "engine"] => runTestGroups (sourceTests ++ proofTools)
  | ["--suite", "proof-checks"] => runTestGroups ["verification", "disproof"]
  | _ => throw <| IO.userError "expected --suite engine or --suite proof-checks"
