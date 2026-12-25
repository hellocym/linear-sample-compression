# Proof source index

These are research-stage folders, not Lean module import namespaces. Use the root replay entrypoint and the dependency-ordered [replay manifest](replay_manifest.json). No source contents were changed by moving the proof files.

## SC01-model

- [SampleCompression.lean](SC01-model/SampleCompression.lean)
- [SampleCompressionAudit.lean](SC01-model/SampleCompressionAudit.lean)
- [SampleCompressionCombinatorial.lean](SC01-model/SampleCompressionCombinatorial.lean)

## SC02-vc-one

- [SampleCompressionVCOne.lean](SC02-vc-one/SampleCompressionVCOne.lean)

## SC03-compactness

- [SampleCompressionCompactness.lean](SC03-compactness/SampleCompressionCompactness.lean)

## SC04-quadratic

- [SC04LocalProjectPinned.lean](SC04-quadratic/SC04LocalProjectPinned.lean)
- [SampleCompressionLiAdapterConditional.lean](SC04-quadratic/SampleCompressionLiAdapterConditional.lean)

## SC05-no-side-information

- [SampleCompressionSideInformation.lean](SC05-no-side-information/SampleCompressionSideInformation.lean)
- [SampleCompressionSideInformationPartial.lean](SC05-no-side-information/SampleCompressionSideInformationPartial.lean)
- [SampleCompressionFiniteTransport.lean](SC05-no-side-information/SampleCompressionFiniteTransport.lean)
- [SampleCompressionUpstreamAdapter.lean](SC05-no-side-information/SampleCompressionUpstreamAdapter.lean)

## SC06-seed-research/01-reductions

- [SampleCompressionSeedResearch.lean](SC06-seed-research/01-reductions/SampleCompressionSeedResearch.lean)
- [SampleCompressionDimensionHalving.lean](SC06-seed-research/01-reductions/SampleCompressionDimensionHalving.lean)
- [SampleCompressionHalvingFinite.lean](SC06-seed-research/01-reductions/SampleCompressionHalvingFinite.lean)
- [SampleCompressionAdaptivePool.lean](SC06-seed-research/01-reductions/SampleCompressionAdaptivePool.lean)
- [SampleCompressionAdaptivePoolObstruction.lean](SC06-seed-research/01-reductions/SampleCompressionAdaptivePoolObstruction.lean)
- [SampleCompressionHalvingRemainder.lean](SC06-seed-research/01-reductions/SampleCompressionHalvingRemainder.lean)

## SC06-seed-research/02-weak-trace

- [SampleCompressionWeakPool.lean](SC06-seed-research/02-weak-trace/SampleCompressionWeakPool.lean)
- [SampleCompressionLocalTrace.lean](SC06-seed-research/02-weak-trace/SampleCompressionLocalTrace.lean)
- [SampleCompressionTraceSelector.lean](SC06-seed-research/02-weak-trace/SampleCompressionTraceSelector.lean)
- [SampleCompressionVCOneWeakTrace.lean](SC06-seed-research/02-weak-trace/SampleCompressionVCOneWeakTrace.lean)
- [SampleCompressionSmallSupportWeakTrace.lean](SC06-seed-research/02-weak-trace/SampleCompressionSmallSupportWeakTrace.lean)
- [SampleCompressionGreedyWeakTrace.lean](SC06-seed-research/02-weak-trace/SampleCompressionGreedyWeakTrace.lean)
- [SampleCompressionCertifiedBlocks.lean](SC06-seed-research/02-weak-trace/SampleCompressionCertifiedBlocks.lean)
- [SampleCompressionCertifiedStarObstruction.lean](SC06-seed-research/02-weak-trace/SampleCompressionCertifiedStarObstruction.lean)
- [SampleCompressionSparseTrace.lean](SC06-seed-research/02-weak-trace/SampleCompressionSparseTrace.lean)
- [SampleCompressionDualFrequency.lean](SC06-seed-research/02-weak-trace/SampleCompressionDualFrequency.lean)
- [SampleCompressionWeightedTraceTests.lean](SC06-seed-research/02-weak-trace/SampleCompressionWeightedTraceTests.lean)
- [SampleCompressionPullbackTrace.lean](SC06-seed-research/02-weak-trace/SampleCompressionPullbackTrace.lean)
- [SampleCompressionReplicatedPrimalDualObstruction.lean](SC06-seed-research/02-weak-trace/SampleCompressionReplicatedPrimalDualObstruction.lean)
- [SampleCompressionIrredundantTrace.lean](SC06-seed-research/02-weak-trace/SampleCompressionIrredundantTrace.lean)
- [SampleCompressionSelectablePullback.lean](SC06-seed-research/02-weak-trace/SampleCompressionSelectablePullback.lean)

## SC06-seed-research/03-finite-structure

- [SampleCompressionSmallPool.lean](SC06-seed-research/03-finite-structure/SampleCompressionSmallPool.lean)
- [SampleCompressionSmallBudgetObstruction.lean](SC06-seed-research/03-finite-structure/SampleCompressionSmallBudgetObstruction.lean)
- [SampleCompressionPriorityGap.lean](SC06-seed-research/03-finite-structure/SampleCompressionPriorityGap.lean)
- [SampleCompressionProductTrace.lean](SC06-seed-research/03-finite-structure/SampleCompressionProductTrace.lean)
- [SampleCompressionSmallExactGap.lean](SC06-seed-research/03-finite-structure/SampleCompressionSmallExactGap.lean)
- [SampleCompressionListGap.lean](SC06-seed-research/03-finite-structure/SampleCompressionListGap.lean)

## SC06-seed-research/04-common-subseed

- [SampleCompressionCommonSubseed.lean](SC06-seed-research/04-common-subseed/SampleCompressionCommonSubseed.lean)
- [SampleCompressionOrientedLearner.lean](SC06-seed-research/04-common-subseed/SampleCompressionOrientedLearner.lean)
- [SampleCompressionSubseedObstruction.lean](SC06-seed-research/04-common-subseed/SampleCompressionSubseedObstruction.lean)
- [SampleCompressionProperSubseed.lean](SC06-seed-research/04-common-subseed/SampleCompressionProperSubseed.lean)
- [SampleCompressionSparseLearner.lean](SC06-seed-research/04-common-subseed/SampleCompressionSparseLearner.lean)
- [SampleCompressionPairOverlap.lean](SC06-seed-research/04-common-subseed/SampleCompressionPairOverlap.lean)
- [SampleCompressionSparseLearnerTight.lean](SC06-seed-research/04-common-subseed/SampleCompressionSparseLearnerTight.lean)
- [SampleCompressionLineLikeLearner.lean](SC06-seed-research/04-common-subseed/SampleCompressionLineLikeLearner.lean)
- [SampleCompressionProperEnsemble.lean](SC06-seed-research/04-common-subseed/SampleCompressionProperEnsemble.lean)
- [SampleCompressionStrongLaw.lean](SC06-seed-research/04-common-subseed/SampleCompressionStrongLaw.lean)
- [SampleCompressionMassObstruction.lean](SC06-seed-research/04-common-subseed/SampleCompressionMassObstruction.lean)

## SC06-seed-research/05-prior-law

- [SampleCompressionPriorLaw.lean](SC06-seed-research/05-prior-law/SampleCompressionPriorLaw.lean)
- [SampleCompressionPriorMenu.lean](SC06-seed-research/05-prior-law/SampleCompressionPriorMenu.lean)
- [SampleCompressionClonePrior.lean](SC06-seed-research/05-prior-law/SampleCompressionClonePrior.lean)
- [SampleCompressionBalancedClonePrior.lean](SC06-seed-research/05-prior-law/SampleCompressionBalancedClonePrior.lean)
- [SampleCompressionFreePriorGap.lean](SC06-seed-research/05-prior-law/SampleCompressionFreePriorGap.lean)
- [SampleCompressionPriorUnion.lean](SC06-seed-research/05-prior-law/SampleCompressionPriorUnion.lean)
- [SampleCompressionXorFactors.lean](SC06-seed-research/05-prior-law/SampleCompressionXorFactors.lean)
- [SampleCompressionBooleanComposition.lean](SC06-seed-research/05-prior-law/SampleCompressionBooleanComposition.lean)
- [SampleCompressionMeetCover.lean](SC06-seed-research/05-prior-law/SampleCompressionMeetCover.lean)
- [SampleCompressionStrictMeetObstruction.lean](SC06-seed-research/05-prior-law/SampleCompressionStrictMeetObstruction.lean)
- [SampleCompressionAmbientObstruction.lean](SC06-seed-research/05-prior-law/SampleCompressionAmbientObstruction.lean)
- [SampleCompressionOneSidedFibers.lean](SC06-seed-research/05-prior-law/SampleCompressionOneSidedFibers.lean)
- [SampleCompressionAdaptiveFiber.lean](SC06-seed-research/05-prior-law/SampleCompressionAdaptiveFiber.lean)
- [SampleCompressionFiberDimensionObstruction.lean](SC06-seed-research/05-prior-law/SampleCompressionFiberDimensionObstruction.lean)
- [SampleCompressionSubquadraticBudget.lean](SC06-seed-research/05-prior-law/SampleCompressionSubquadraticBudget.lean)
- [SampleCompressionEntropySlackObstruction.lean](SC06-seed-research/05-prior-law/SampleCompressionEntropySlackObstruction.lean)
- [SampleCompressionCommonPrice.lean](SC06-seed-research/05-prior-law/SampleCompressionCommonPrice.lean)
- [SampleCompressionMultiGateObstruction.lean](SC06-seed-research/05-prior-law/SampleCompressionMultiGateObstruction.lean)
- [SampleCompressionLinearLower.lean](SC06-seed-research/05-prior-law/SampleCompressionLinearLower.lean)
- [SampleCompressionAdaptivePrior.lean](SC06-seed-research/05-prior-law/SampleCompressionAdaptivePrior.lean)
- [SampleCompressionDistributedPrior.lean](SC06-seed-research/05-prior-law/SampleCompressionDistributedPrior.lean)
- [SampleCompressionWeightedOracle.lean](SC06-seed-research/05-prior-law/SampleCompressionWeightedOracle.lean)
- [SampleCompressionPriorTail.lean](SC06-seed-research/05-prior-law/SampleCompressionPriorTail.lean)
- [SampleCompressionWeightedTailGap.lean](SC06-seed-research/05-prior-law/SampleCompressionWeightedTailGap.lean)

### Joint descent and multiset tails

- [Slice and witness-cover descent](SC06-seed-research/05-prior-law/SampleCompressionSliceDescent.lean)
- [Minimum multiset gap](SC06-seed-research/05-prior-law/SampleCompressionMultisetGap.lean)
- [Finite multiset transfer](SC06-seed-research/05-prior-law/SampleCompressionMultisetTransfer.lean)

### Exact shared-prior tests and proper capacity

- [Exact weighted tests and capacity](SC06-seed-research/05-prior-law/SampleCompressionExactTailTests.lean)
- [Eight-hot seedless prior](SC06-seed-research/05-prior-law/SampleCompressionEightHotPrior.lean)
