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
- [Finite colors with bounded ancestor sets](SC06-seed-research/04-common-subseed/SampleCompressionAncestorColors.lean)
- [Short closed walks and the sink lemma](SC06-seed-research/04-common-subseed/SampleCompressionAncestorWalk.lean)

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

### Fixed-size tests, adaptive trees and threshold products

- [Direct compression from distinct tests of one size](SC06-seed-research/05-prior-law/SampleCompressionShell.lean)
- [Equivalence with covers by bounded-depth residual families](SC06-seed-research/05-prior-law/SampleCompressionTreeCover.lean)
- [Sharp seed lower bound and matching encoder](SC06-seed-research/05-prior-law/SampleCompressionThresholdProduct.lean)
- [Stable keys, pivot recovery, local restriction and additive conjunction](SC06-seed-research/05-prior-law/SampleCompressionStableMeet.lean)
- [No bounded query budget forces a VC drop on disagreements](SC06-seed-research/05-prior-law/SampleCompressionGridObstruction.lean)
- [Deep disagreement trees after monotone level extension](SC06-seed-research/05-prior-law/SampleCompressionGridLift.lean)

### Local matching and the number of seed domains

- [Shattered-subset matching, clique capacity and peeling](SC06-seed-research/05-prior-law/SampleCompressionShatteredHall.lean)
- [Prefix lists, exact VC dimension and ordinary compression](SC06-seed-research/05-prior-law/SampleCompressionSeedCount.lean)
- [Seed domain bounds and limitations of peeling](SC06-seed-research/05-prior-law/SampleCompressionSeedDomains.lean)
- [Recursive single-coordinate budgets are unbounded at VC two](SC06-seed-research/05-prior-law/SampleCompressionPivotDepth.lean)

### Reusing the same points along a path

- [A recursive two-point invariant and a sufficient VC certificate](SC06-seed-research/05-prior-law/SampleCompressionPathReuse.lean)
- [Dual column counts and a limit on unions of fixed layouts](SC06-seed-research/05-prior-law/SampleCompressionRoutingDual.lean)

### Hidden blocks and total extensions

- [Exact compression criterion for partial samples, with explicit obstructions](SC06-seed-research/05-prior-law/SampleCompressionHiddenBlock.lean)
- [Finite products of monochromatic triangles](SC06-seed-research/05-prior-law/SampleCompressionBlockTriangle.lean)
- [Shattering via a minimum cover and private coordinates](SC06-seed-research/05-prior-law/SampleCompressionBlockForcing.lean)
- [VC dimension of every total extension and its compression consequence](SC06-seed-research/05-prior-law/SampleCompressionBlockCompletion.lean)

### Boolean compositions with independent probes

- [VC cost of a factorial number of traces](SC06-seed-research/05-prior-law/SampleCompressionProbeCount.lean)
- [Permutation probes and simultaneous shattering on disjoint groups](SC06-seed-research/05-prior-law/SampleCompressionProbePermutation.lean)
- [Overlaps and the cost of coordinate choices](SC06-seed-research/05-prior-law/SampleCompressionProbeBudget.lean)
- [Counting unordered local subkeys inside a union](SC06-seed-research/05-prior-law/SampleCompressionProbeAlphabet.lean)
- [Linear compression for overlapping Boolean compositions](SC06-seed-research/05-prior-law/SampleCompressionProbeCompression.lean)
- [Total equality-query classes with arbitrary supports and masks](SC06-seed-research/05-prior-law/SampleCompressionProbeGate.lean)

### Worst-case VC dimension and compression for fixed input dependencies

- [Certificates for the incidence bound](SC06-seed-research/05-prior-law/SampleCompressionSupportRank.lean)
- [Local message costs after removing exceptional inputs](SC06-seed-research/05-prior-law/SampleCompressionSupportRate.lean)
- [Ordinary compression from the incidence bound](SC06-seed-research/05-prior-law/SampleCompressionSupportCompression.lean)
- [Finite averages over the rationals](SC06-seed-research/05-prior-law/SampleCompressionSupportMean.lean)
- [Agreement of thresholds in a random order](SC06-seed-research/05-prior-law/SampleCompressionSupportOrder.lean)
- [Collision probability under independent gates](SC06-seed-research/05-prior-law/SampleCompressionSupportCollision.lean)
- [Weighted counting and shattering from collisions](SC06-seed-research/05-prior-law/SampleCompressionSupportTrace.lean)
- [Worst VC dimension for VC-one factors on arbitrary domains](SC06-seed-research/05-prior-law/SampleCompressionSupportUniform.lean)
- [Assigning each input to one of r copies per factor](SC06-seed-research/05-prior-law/SampleCompressionSupportCopies.lean)
- [Realizing the copies by disjoint classes and transferring the bound](SC06-seed-research/05-prior-law/SampleCompressionSupportPartition.lean)
- [VC upper bound with no local compression assumption](SC06-seed-research/05-prior-law/SampleCompressionSupportGrowth.lean)
- [The finite parameter and the two worst-case estimates](SC06-seed-research/05-prior-law/SampleCompressionSupportExtremal.lean)
- [Essential gates with arbitrarily different VC dimensions](SC06-seed-research/05-prior-law/SampleCompressionSupportGap.lean)

### Priority compression and finite class size

- [Priority compression and the exact obstruction to the required order](SC06-seed-research/05-prior-law/SampleCompressionExchangeOrder.lean)
- [A stationary rational distribution on a finite transition system](SC06-seed-research/05-prior-law/SampleCompressionExchangeFlow.lean)
- [Resampling one point of a labeled state](SC06-seed-research/05-prior-law/SampleCompressionExchangeSlice.lean)
- [The simultaneous signed product identity](SC06-seed-research/05-prior-law/SampleCompressionExchangeTrace.lean)
- [Double sampling by independent swaps within pairs](SC06-seed-research/05-prior-law/SampleCompressionExchangePairs.lean)
- [A 32d-point net for all errors of relative size at least one quarter](SC06-seed-research/05-prior-law/SampleCompressionExchangeNet.lean)
- [Shrinking the version space and keeping arbitrary fixed points](SC06-seed-research/05-prior-law/SampleCompressionExchangeMass.lean)
- [Size bounds for finite classes and finite domains](SC06-seed-research/05-prior-law/SampleCompressionExchangeBound.lean)
- [Necessary local conditions for failure on any domain](SC06-seed-research/05-prior-law/SampleCompressionExchangeWitness.lean)
- [Counting old labelings that admit both answers](SC06-seed-research/05-prior-law/SampleCompressionExchangeSplit.lean)
- [Deletion and splitting inequalities for a projection](SC06-seed-research/05-prior-law/SampleCompressionExchangeEdges.lean)
- [Choosing an extremal set of old inputs](SC06-seed-research/05-prior-law/SampleCompressionExchangeWindow.lean)
- [Simultaneous separation of representatives and survivors](SC06-seed-research/05-prior-law/SampleCompressionExchangeFilter.lean)
- [A short filter leaving few old patterns](SC06-seed-research/05-prior-law/SampleCompressionExchangeSparse.lean)
- [Stabilizing the number of traces by fixing fewer than 3t labels](SC06-seed-research/05-prior-law/SampleCompressionExchangeChain.lean)
- [Locating all future moves in one region](SC06-seed-research/05-prior-law/SampleCompressionExchangeRegion.lean)
- [Removing outside inputs and counting local patterns](SC06-seed-research/05-prior-law/SampleCompressionExchangeLocal.lean)
- [A local trace criterion on finite domains](SC06-seed-research/05-prior-law/SampleCompressionExchangeReduction.lean)
- [Transfer to arbitrary domains](SC06-seed-research/05-prior-law/SampleCompressionExchangeApply.lean)
- [Local stars forced by a minimum version space](SC06-seed-research/05-prior-law/SampleCompressionExchangeSpokes.lean)
- [Combining stars and trace counts on the same region](SC06-seed-research/05-prior-law/SampleCompressionExchangeAlternative.lean)
- [A recursive obstruction with two answers for an entire star](SC06-seed-research/05-prior-law/SampleCompressionExchangePairStar.lean)
- [Weighted deletion tests with independent choices at each node](SC06-seed-research/05-prior-law/SampleCompressionExchangeBalance.lean)
- [A block with two replacement groups for each index](SC06-seed-research/05-prior-law/SampleCompressionExchangeSlots.lean)
- [Four indices suffice to verify every triple of columns](SC06-seed-research/05-prior-law/SampleCompressionExchangeTriples.lean)
- [Following one path preserves VC dimension at most two](SC06-seed-research/05-prior-law/SampleCompressionExchangePlant.lean)
- [Locating a full child after conditioning](SC06-seed-research/05-prior-law/SampleCompressionExchangeEmbedding.lean)
- [Whole replacement groups survive arbitrary row weights](SC06-seed-research/05-prior-law/SampleCompressionExchangeSurvival.lean)
- [Recursive weight tests imply recursive stars](SC06-seed-research/05-prior-law/SampleCompressionExchangeDepth.lean)
- [Compression by peeling a common set of active inputs](SC06-seed-research/05-prior-law/SampleCompressionExchangeActive.lean)
- [Projecting adaptive trees and counting their leaves](SC06-seed-research/05-prior-law/SampleCompressionExchangeTransfer.lean)
- [A local two-query bound for the block](SC06-seed-research/05-prior-law/SampleCompressionExchangeSmall.lean)
- [Arbitrary test depths with ordinary compression size at most four](SC06-seed-research/05-prior-law/SampleCompressionExchangePaths.lean)
- [Two independent copies after fixing any one label](SC06-seed-research/05-prior-law/SampleCompressionExchangeGap.lean)
- [Monotonicity of obstructions and disjoint sample identities](SC06-seed-research/05-prior-law/SampleCompressionExchangeFamily.lean)
- [An upper bound from the closest split of the budgets](SC06-seed-research/05-prior-law/SampleCompressionExchangeProject.lean)
- [Combining two obstructions with one extra point](SC06-seed-research/05-prior-law/SampleCompressionExchangeSum.lean)
- [The fixed-priority budget and VC dimension](SC06-seed-research/05-prior-law/SampleCompressionExchangeFaces.lean)
- [Exact additivity and removal of an additive constant](SC06-seed-research/05-prior-law/SampleCompressionExchangeAdd.lean)
- [The ten-row pentagon and its priority budget](SC06-seed-research/05-prior-law/SampleCompressionExchangePentagon.lean)
- [An ordinary two-point decoder with eight cyclic cases](SC06-seed-research/05-prior-law/SampleCompressionExchangeTable.lean)
- [Impossibility of ordinary one-point compression](SC06-seed-research/05-prior-law/SampleCompressionExchangeFiber.lean)
- [An unbounded additive gap for fixed-priority compression](SC06-seed-research/05-prior-law/SampleCompressionExchangeRatio.lean)

### From joint compression to a single copy

- [Count extensions of a small key](SC06-seed-research/05-prior-law/SampleCompressionRateCount.lean)
- [Truncate a discounted success polynomial](SC06-seed-research/05-prior-law/SampleCompressionRateTail.lean)
- [Extend keys to fixed-size messages](SC06-seed-research/05-prior-law/SampleCompressionRateExtend.lean)
- [Distributions over decoder outputs](SC06-seed-research/05-prior-law/SampleCompressionRateLaw.lean)
- [Hide the sample size by mixing the distributions](SC06-seed-research/05-prior-law/SampleCompressionRateMix.lean)
- [Select a deterministic table by a finite product calculation](SC06-seed-research/05-prior-law/SampleCompressionRateSelect.lean)
- [Sum failure bounds over nonempty samples](SC06-seed-research/05-prior-law/SampleCompressionRateRound.lean)
- [Integer estimates for the rounding budget](SC06-seed-research/05-prior-law/SampleCompressionRateLift.lean)
- [Single-copy compression from discounted covers](SC06-seed-research/05-prior-law/SampleCompressionRateBound.lean)
- [Least squared shortfall on a compact set](SC06-seed-research/05-prior-law/SampleCompressionRateProfile.lean)
- [Finite minimax and decoder marginals](SC06-seed-research/05-prior-law/SampleCompressionRateLimit.lean)
- [Convert the weighted game to a cover](SC06-seed-research/05-prior-law/SampleCompressionRateDual.lean)
- [Split and reassemble keys on independent copies](SC06-seed-research/05-prior-law/SampleCompressionRateIteration.lean)
- [Evaluate an unrestricted joint decoder under product weights](SC06-seed-research/05-prior-law/SampleCompressionRateSingle.lean)
- [Compression of one copy from any finite product scheme](SC06-seed-research/05-prior-law/SampleCompressionRateSum.lean)
- [Pass to the domain of distinct input columns](SC06-seed-research/05-prior-law/SampleCompressionRateMap.lean)
- [Bound the number of columns by dual VC dimension](SC06-seed-research/05-prior-law/SampleCompressionRateColumns.lean)
- [An arbitrary input domain and finitely many classifiers](SC06-seed-research/05-prior-law/SampleCompressionRateRows.lean)
- [Probability of decoding all blocks within budget](SC06-seed-research/05-prior-law/SampleCompressionRateObstruction.lean)
- [A single distribution can force exponential failure](SC06-seed-research/05-prior-law/SampleCompressionRateNecessity.lean)
- [A finite witness with a hard law or many rows and columns](SC06-seed-research/05-prior-law/SampleCompressionRateLocal.lean)

### Randomized decoders and weighted predictions

- [Extract a single key from a discounted cover](SC06-seed-research/05-prior-law/SampleCompressionRateKey.lean)
- [Control probability loss at each sample scale](SC06-seed-research/05-prior-law/SampleCompressionRateScale.lean)
- [A common randomized table from joint compression](SC06-seed-research/05-prior-law/SampleCompressionRateProbability.lean)
- [Weighted count of messages containing a given set](SC06-seed-research/05-prior-law/SampleCompressionRatePadding.lean)
- [A bounded number of wrong predictions](SC06-seed-research/05-prior-law/SampleCompressionRateThreshold.lean)
- [Correct every received label after guessing a submessage](SC06-seed-research/05-prior-law/SampleCompressionRateAccuracy.lean)
- [Absorb a polynomial success threshold by padding](SC06-seed-research/05-prior-law/SampleCompressionRateCorrection.lean)
- [Weighted success for every discount after correction](SC06-seed-research/05-prior-law/SampleCompressionRatePowerLaw.lean)
- [From approximate recovery to ordinary compression](SC06-seed-research/05-prior-law/SampleCompressionRateTest.lean)

### Resampling and a shared training distribution

- [Insert one observation into the training set](SC06-seed-research/05-prior-law/SampleCompressionRateTraining.lean)
- [Update the mass of inaccurate predictions](SC06-seed-research/05-prior-law/SampleCompressionRateDecay.lean)
- [Average over a single weighted observation](SC06-seed-research/05-prior-law/SampleCompressionRateExpectation.lean)
- [A small training set that controls all short messages](SC06-seed-research/05-prior-law/SampleCompressionRateSubsample.lean)
- [Estimate the number of observations for a confidence level](SC06-seed-research/05-prior-law/SampleCompressionRateConfidence.lean)
- [Recover a polynomial probability of low weighted error](SC06-seed-research/05-prior-law/SampleCompressionRateEstimates.lean)
- [One decoder law for every weighting and accuracy](SC06-seed-research/05-prior-law/SampleCompressionRateWeight.lean)
- [Uniform weights turn error rates into numbers of mistakes](SC06-seed-research/05-prior-law/SampleCompressionRateWeighted.lean)
- [Weighted approximation, joint compression and exponential failure](SC06-seed-research/05-prior-law/SampleCompressionRateUniform.lean)
- [Combine decoder tables chosen separately for each accuracy](SC06-seed-research/05-prior-law/SampleCompressionRateConversion.lean)
- [Count redundant elements in a surjection](SC06-seed-research/05-prior-law/SampleCompressionRateDouble.lean)
- [Coordinate minima in an undominated set](SC06-seed-research/05-prior-law/SampleCompressionRateCorner.lean)
- [When an additional vertex preserves a face](SC06-seed-research/05-prior-law/SampleCompressionRateStep.lean)
- [Two possible extensions at an interior face](SC06-seed-research/05-prior-law/SampleCompressionRateNeighbor.lean)
- [One possible extension on the boundary](SC06-seed-research/05-prior-law/SampleCompressionRateBoundary.lean)
- [Panels and missing colors](SC06-seed-research/05-prior-law/SampleCompressionRateFlag.lean)
- [Count incidences by toggling a vertex](SC06-seed-research/05-prior-law/SampleCompressionRateIncidence.lean)
- [A finite colorful face theorem](SC06-seed-research/05-prior-law/SampleCompressionRateColor.lean)
- [Integer probability grids and strict rankings](SC06-seed-research/05-prior-law/SampleCompressionRateLattice.lean)
- [A common lower histogram for several colors](SC06-seed-research/05-prior-law/SampleCompressionRateProximity.lean)
- [Inject tuples under increased multiplicities](SC06-seed-research/05-prior-law/SampleCompressionRateEquilibrium.lean)
- [A finite equilibrium for iid training](SC06-seed-research/05-prior-law/SampleCompressionRateLearner.lean)
- [Lower linear estimate for a test moment](SC06-seed-research/05-prior-law/SampleCompressionRateTestLoss.lean)
- [Pointwise accuracy under one distribution](SC06-seed-research/05-prior-law/SampleCompressionRateRisk.lean)
- [A distribution on the observed sample](SC06-seed-research/05-prior-law/SampleCompressionRateBalance.lean)
- [Product loss for a vote averaged over rearrangements](SC06-seed-research/05-prior-law/SampleCompressionRateBootstrap.lean)
- [Count histograms and identify equal arrangements](SC06-seed-research/05-prior-law/SampleCompressionRateTally.lean)
- [Amplification without transmitting groups](SC06-seed-research/05-prior-law/SampleCompressionRateCounts.lean)
- [List size for permutation invariant prediction](SC06-seed-research/05-prior-law/SampleCompressionRateBallot.lean)
- [Preserve correct labels when removing side data](SC06-seed-research/05-prior-law/SampleCompressionRateTrainingSet.lean)
- [An unordered message for a multiset of draws](SC06-seed-research/05-prior-law/SampleCompressionRateHistogram.lean)
- [Pointwise exponential error decay on any domain](SC06-seed-research/05-prior-law/SampleCompressionRateCommittee.lean)

### A single decoder across scales and finite tests

- [Allocate disjoint message lengths across scales](SC06-seed-research/05-prior-law/SampleCompressionRateSchedule.lean)
- [Simulate all tagged stages with one decoder](SC06-seed-research/05-prior-law/SampleCompressionRateSimulate.lean)
- [Keep arbitrary additional corrections](SC06-seed-research/05-prior-law/SampleCompressionRatePreserve.lean)
- [An ensemble at every accuracy with the same decoder](SC06-seed-research/05-prior-law/SampleCompressionRateMenus.lean)
- [From coordinatewise risk to weighted error](SC06-seed-research/05-prior-law/SampleCompressionRateCombine.lean)
- [Exact recovery for small samples and weighted accuracy in general](SC06-seed-research/05-prior-law/SampleCompressionRateFull.lean)
- [A single encoder and decoder for all sample sizes](SC06-seed-research/05-prior-law/SampleCompressionRatePrecision.lean)
- [One cover with an exponent depending on the discount](SC06-seed-research/05-prior-law/SampleCompressionRateWeightedBound.lean)
- [Aggregate correction probabilities across all submessages](SC06-seed-research/05-prior-law/SampleCompressionRateRepair.lean)
- [Transfer the contributions of accurate outputs](SC06-seed-research/05-prior-law/SampleCompressionRateAdd.lean)
- [An explicit training length at a given discount](SC06-seed-research/05-prior-law/SampleCompressionRateRadius.lean)
- [From a bounded-length test to a global cover](SC06-seed-research/05-prior-law/SampleCompressionRateTransfer.lean)
- [Relate the two discount scales](SC06-seed-research/05-prior-law/SampleCompressionRateWindow.lean)
- [Equivalence of bounded-length tests and covering up to constants](SC06-seed-research/05-prior-law/SampleCompressionRateRange.lean)
- [The row-count cutoff for small discounts](SC06-seed-research/05-prior-law/SampleCompressionRateCutoff.lean)
- [The remaining intermediate range of tests](SC06-seed-research/05-prior-law/SampleCompressionRateCap.lean)
