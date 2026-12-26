# Linear Sample Compression Conjecture / 线性样本压缩猜想

> **Research status:** The arbitrary-domain quadratic bound without auxiliary bits has been independently replayed and connected to our local Lean model. **The general linear conjecture is still open.**
> **研究状态：** 已完成二次上界及去辅助信息的严格形式化与原始证明复核；一般线性上界尚未证明。

This repository collects the mathematical reductions, reproducible Lean formalizations, counterexamples, and ongoing candidate-pool research developed for the [Goldbach conjecture proposal](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/13910). It is an independent research repository, not an official accepted Goldbach submission.

本仓库记录样本压缩猜想的独立研究，不将条件性归约或反例错误标记为母猜想的证明。

## 1. Mathematical target / 数学目标

Let H ⊆ {0,1}^X be a binary concept class of VC dimension at most d. A sample S is a finite unordered set of labeled points realized by some member of H. We seek a universal constant C such that there are fixed encoding and decoding maps satisfying

- encode(S) ⊆ S;
- |encode(S)| ≤ C d;
- decode(encode(S)) agrees with every label in S.

The decoder is allowed to output a hypothesis outside H. It receives only the unordered labeled subset: no auxiliary bits, ordering, or original sample length. The local Lean statement is `SampleCompression.LinearSampleCompression` in [SampleCompression.lean](../proofs/SC01-model/SampleCompression.lean).

## 2. Verified work / 已验证成果

| ID | Result | Status |
|---|---|---|
| SC01 | Local model, exact statement and equivalent formulations | Verified |
| SC02 | VC dimension ≤ 1: compression to a single labeled point | Verified |
| SC03 | Compactness: finite-domain restrictions suffice for arbitrary domains | Verified |
| SC04 | Arbitrary-domain O(d²) compression, connected to Li's quadratic theorem | **Verified, unconditional** |
| SC05 | Remove auxiliary information: k points and b bits become at most 9k + 3b + 3 labeled points | **Verified, unconditional** |
| SC06-A–D | Conflict-free key formulation, capacity obstruction, majority and seed-mass reductions | Verified |
| SC06-E | General linear candidate-pool construction | **Open**; several sufficient conditions and special cases verified |

SC04 is a verification and adaptation of a published preprint proof, not a new claim of priority. SC05 similarly uses the Zhou–Rong–Lin proof. Upstream author credit and exact replay details are in the references and audit records below.

### Main formalized declarations

- `SampleCompression.VCOne.compress_one` — VC≤1 one-point compression.
- `SampleCompression.Compactness.linear_iff_finite` — finite-to-arbitrary-domain reduction.
- `SampleCompression.FiniteTransport.bit_elimination` — general auxiliary-bit elimination.
- `ProjectSampleCompression.FiniteTransport.li_quadratic_no_bits` — unconditional quadratic bound, in [SC04LocalProjectPinned.lean](../proofs/SC04-quadratic/SC04LocalProjectPinned.lean), with the upstream namespace isolated.
- `SampleCompression.DimensionHalving.linear_iff_finite_halving_verified` — equivalence with an adaptive finite halving condition; its construction is still open.
- `SampleCompression.SeedResearch.linear_of_finite_selectable_trace` — a sufficient fixed trace-system construction.
- `SampleCompression.SeedResearch.finite_weak_pool_iff_linear` — unrestricted linear weak-pool existence is equivalent to the original conjecture; it is not a completed proof.

## 3. SC06-E: latest candidate-pool research / 当前主线

### 3.1 Weak trace pools

For a seed K ⊆ S, a fixed candidate pool P(K) contains one representative of each nonempty H-trace on K, hence |P(K)| ≤ 2^|K|. The weak condition asks for a distribution on P(K) under which every label in S has error at most 1/4. The pool depends only on K and H, not the original sample.

We proved the following:

1. An integer-weight candidate law with per-coordinate error ≤ 1/4 implies a 3/4-agreement witness for every subsample.
2. If |P(K)| ≤ 2^t and such a weak condition holds, an error-triggered weighted vote plus at most 8t distinct correction examples reconstructs the sample. Previously kept examples are explicitly overwritten, so no correction example needs to be repeated.
3. With |K| ≤ r, SC05 gives a no-auxiliary-information bound of 15(r + 8t) + 3. In particular, r=t=Ad gives a global linear bound (135A+3)d after treating d=0 separately.
4. A stronger local exact-test alternative suffices: every subsample of at most 4(t+1) labels can be fitted by some member of the pool. A greedy elimination argument turns failure of 3/4-agreement into a short inconsistent witness.

These are verified in [SampleCompressionWeakPool.lean](../proofs/SC06-seed-research/02-weak-trace/SampleCompressionWeakPool.lean), [SampleCompressionLocalTrace.lean](../proofs/SC06-seed-research/02-weak-trace/SampleCompressionLocalTrace.lean), and [SampleCompressionTraceSelector.lean](../proofs/SC06-seed-research/02-weak-trace/SampleCompressionTraceSelector.lean).

**Remaining precise target:** prove `FiniteSelectableWeakTrace` (or another sufficient linear construction) for arbitrary finite binary VC classes. The general theorem is not yet established.

### 3.2 Actual constructions and obstructions

- [SampleCompressionVCOneWeakTrace.lean](../proofs/SC06-seed-research/02-weak-trace/SampleCompressionVCOneWeakTrace.lean): every fixed trace system of a VC≤1 class admits a weak law selected by at most **4** labeled seed points, using laminar maximal disagreement sets.
- [SampleCompressionSmallSupportWeakTrace.lean](../proofs/SC06-seed-research/02-weak-trace/SampleCompressionSmallSupportWeakTrace.lean): bounded-support classes in every dimension admit a seed of at most **4d** points, using four saturated supports.
- [SampleCompressionGreedyWeakTrace.lean](../proofs/SC06-seed-research/02-weak-trace/SampleCompressionGreedyWeakTrace.lean): an arbitrary class with a bounded-error initial version space admits a seed of size |K₀|+4r; this includes **every subclass** of the bounded-support class (4d), without assuming downward closure.
- [SampleCompressionAdaptivePool.lean](../proofs/SC06-seed-research/01-reductions/SampleCompressionAdaptivePool.lean): an already compressible baseline class plus r sample-specific disagreements yields a candidate pool and a no-bits bound 12(r+k)+3.
- [SampleCompressionAdaptivePoolObstruction.lean](../proofs/SC06-seed-research/01-reductions/SampleCompressionAdaptivePoolObstruction.lean): a single global lower-VC approximate baseline cannot generally halve dimension, even with improper baselines.
- [SampleCompressionHalvingRemainder.lean](../proofs/SC06-seed-research/01-reductions/SampleCompressionHalvingRemainder.lean): disjoint seed/remainder composition improves the hypothetical linear halving constant to (30(A+1)+3)d.
- [SampleCompressionDimensionHalving.lean](../proofs/SC06-seed-research/01-reductions/SampleCompressionDimensionHalving.lean) and [SampleCompressionSeedResearch.lean](../proofs/SC06-seed-research/01-reductions/SampleCompressionSeedResearch.lean): raw version-space conditioning and bounded exact intersection breadth have formal counterexamples.

### 3.3 Follow-up: obstructions, quotient reduction and finite tests (25 December 2026)

- [SampleCompressionCertifiedBlocks.lean](../proofs/SC06-seed-research/02-weak-trace/SampleCompressionCertifiedBlocks.lean) proves a sufficient four-block certificate criterion even when the full error sets are arbitrarily large.
- [SampleCompressionCertifiedStarObstruction.lean](../proofs/SC06-seed-research/02-weak-trace/SampleCompressionCertifiedStarObstruction.lean) proves the universal version of that exact-disjointness condition **false already at VC dimension ≤2**. It is not a counterexample to linear sample compression.
- [SampleCompressionSparseTrace.lean](../proofs/SC06-seed-research/02-weak-trace/SampleCompressionSparseTrace.lean) proves that, after an initial seed, if each sample point is misclassified by at most q distinct full-sample traces, then at most **4q** further seed points suffice. [SampleCompressionDualFrequency.lean](../proofs/SC06-seed-research/02-weak-trace/SampleCompressionDualFrequency.lean) applies this to arbitrary star-class samples: **9** seed points suffice for every fixed trace system.
- [SampleCompressionWeightedTraceTests.lean](../proofs/SC06-seed-research/02-weak-trace/SampleCompressionWeightedTraceTests.lean) proves that failure of a 3/4 pointwise weak law for at most 2^t candidates has an explicit list witness of length **16(t+1)** on which all candidates have <7/8 agreement. This uses integer multiplicative weights rather than real-valued minimax.
- [SampleCompressionPullbackTrace.lean](../proofs/SC06-seed-research/02-weak-trace/SampleCompressionPullbackTrace.lean) proves that duplicating coordinates preserves the robust weak-trace budget. [SampleCompressionReplicatedPrimalDualObstruction.lean](../proofs/SC06-seed-research/02-weak-trace/SampleCompressionReplicatedPrimalDualObstruction.lean) shows that an arbitrary bound on both raw row error size and raw per-column error multiplicity can fail simultaneously, even at VC≤2, although the example admits an eight-point robust weak seed.
- [SampleCompressionIrredundantTrace.lean](../proofs/SC06-seed-research/02-weak-trace/SampleCompressionIrredundantTrace.lean) and [SampleCompressionSelectablePullback.lean](../proofs/SC06-seed-research/02-weak-trace/SampleCompressionSelectablePullback.lean) prove that both the robust and the original selectable finite weak-trace targets are unchanged by restricting to domains without duplicate evaluation columns. The constant does not increase.

**Updated research target:** `FiniteIrredundantSelectableTrace` is equivalent to `FiniteSelectableWeakTrace`, which is sufficient for the original conjecture. The two-sided exact block strategy has been refuted as a universal criterion. Neither the sparse-row nor sparse-column sufficient condition exhausts arbitrary VC classes. The general linear construction remains open.

### 3.4 Finite selectable-trace feasibility oracle

[trace_feasibility.py](../experiments/trace_feasibility.py) builds a finite mixed-integer model for one selector shared across **all realizable partial samples**, not merely the full labelings. A positive solver result is accepted only after independent exact rational verification of the chosen representatives, seed, and per-point errors for every sample. Numerical infeasibility is **not** reported as a formal proof.

Two exact feasible certificates were obtained:

| Instance | VC dim. | Seed budget | Realizable partial samples checked |
|---|---:|---:|---:|
| Star class on 3 vertices (6 distinct columns) | 2 | 1 | 226 |
| Thresholds on 4 points | 1 | 1 | 48 |

The certificates are [stars](../audit/SC06/certificates/stars-v3-budget1-certificate.json) and [thresholds](../audit/SC06/certificates/thresholds-n4-budget1-certificate.json); [search log](../audit/SC06/logs/SC06-finite-search.log).

```sh
# Requires SciPy (with scipy.optimize.milp).
python experiments/trace_feasibility.py --case stars --n 3 --budget 1 --output certificate.json
python experiments/trace_feasibility.py --verify certificate.json
```

The two positive finite instances do not imply a general bound or constitute a Lean proof of the open conjecture.


### 3.5 Small-budget exact characterization, strict selector gap, and product closure

- [SampleCompressionSmallPool.lean](../proofs/SC06-seed-research/03-finite-structure/SampleCompressionSmallPool.lean): for a pool of at most four candidates, a 3/4 pointwise weak law is equivalent to either an exact fitting row or four rows whose error sets are pairwise disjoint.
- [SampleCompressionSmallBudgetObstruction.lean](../proofs/SC06-seed-research/03-finite-structure/SampleCompressionSmallBudgetObstruction.lean): a four-coordinate class with six rows (bitmasks 3, 4, 9, 10, 12, 15) has no selectable one-seed weak trace system. Its 78-node finite refutation is checked by a **proved-sound Lean checker** under kernel reduction, with no solver axiom.
- [SampleCompressionPriorityGap.lean](../proofs/SC06-seed-research/03-finite-structure/SampleCompressionPriorityGap.lean) and [SampleCompressionSmallExactGap.lean](../proofs/SC06-seed-research/03-finite-structure/SampleCompressionSmallExactGap.lean): the same class has **exact VC dimension 2 and optimal selectable seed budget 2**. Every fixed global first-representative order nevertheless fails at budget 2. The per-key selector table is verified on all finite samples in Lean; the ordered failure has a direct proof using four private three-point samples. This separates the two formulations at a specified budget, not at all possible linear constants.
- [SampleCompressionProductTrace.lean](../proofs/SC06-seed-research/03-finite-structure/SampleCompressionProductTrace.lean): independent products over disjoint coordinate domains preserve selectable weak trace with **additive seed budgets**. VC upper bounds also add, and shattered sets combine. In particular, independent products of two finite VC≤1 classes have an eight-point weak trace seed.

The new [exact Boolean oracle](../experiments/trace_discrete_oracle.py) for seed budgets 0–2 uses independently checkable finite UNSAT trees, rather than a floating solver certificate. [The six-row UNSAT tree](../audit/SC06/certificates/discrete-n4-budget1-unsat.json), [two-seed SAT certificate](../audit/SC06/certificates/discrete-hardclass-budget2-sat.json), [fixed-order exhaustive checker](../experiments/trace_priority_separation.py), and [exact-fit table certificate](../audit/SC06/certificates/priority-gap-exact-fit-certificate.json) are available. See [verified log](../audit/SC06/logs/SC06-discrete-search.log). The latter independently checks all 62 realizable partial samples and all 720 global orders.

In the exploratory search, all 215 tested irredundant VC≤2 classes on three columns admitted budget 1. A four-column budget-1 obstruction was found as above. Among the tested VC≤2 classes with budget 2 on four, five, and six columns (74, 65, and 35 respectively), no obstruction was found. These latter runs are finite exploratory evidence only, not universal claims.

### 3.6 Common subseeds: strict multi-list benefit, general obstruction, and VC1 rescue

- [SampleCompressionCommonSubseed.lean](../proofs/SC06-seed-research/04-common-subseed/SampleCompressionCommonSubseed.lean) formalizes fixed lists per trace cell and the union of learner lists over all subsets of one common seed. A key of at most r points with at most 2^t outputs per training subset gives a pool of at most 2^(r+t) candidates and a no-bits bound 15(r+8(r+t))+3, provided the pool supports a 3/4 pointwise law. The unrestricted finite common-subseed assertion is equivalent to the original linear conjecture.
- [SampleCompressionOrientedLearner.lean](../proofs/SC06-seed-research/04-common-subseed/SampleCompressionOrientedLearner.lean) and [SampleCompressionSubseedObstruction.lean](../proofs/SC06-seed-research/04-common-subseed/SampleCompressionSubseedObstruction.lean) construct an explicit obstruction **for every key budget k, already with VC dimension exactly one**: a deterministic, improper one-example learner has the 3/4 guarantee for every weighted constant-label sample, but its pool over the subsets of every common key of at most k points fails even WeakOn for the full sample. This disproves the generic black-box fixed-learner sparsification implication, not the conjecture or the existence of a better learner.
- [SampleCompressionProperSubseed.lean](../proofs/SC06-seed-research/04-common-subseed/SampleCompressionProperSubseed.lean) proves a matching positive structural result: **every proper consistent learner for a finite VC≤1 class admits a common seed of at most three points**, obtaining either an exact fitting row or four outputs with disjoint errors. The single-error-blocker lemma and the greedy construction are independently formalized.
- [trace_list_oracle.py](../experiments/trace_list_oracle.py) searches for uniform per-cell lists whose candidates fit each sample exactly. [The two-per-cell certificate](../audit/SC06/certificates/list-hardclass-budget1-cap2.json) independently verifies all 62 realizable partial samples of the earlier six-row obstruction with a **one-point key**. [SampleCompressionListGap.lean](../proofs/SC06-seed-research/03-finite-structure/SampleCompressionListGap.lean) independently proves the complete table and the strict gap in Lean by kernel checking. The previous one-representative system cannot attain this budget, even weakly.

See [the construction and proofs](SC06CommonSubseedNotes.md). This narrows the direction to structured, preferably proper consistent learners, or adaptive approximate blockers, rather than arbitrary weak learner sparsification. General VC dimension ≥2 and the original linear conjecture remain open.


### 3.7 Proper learners: sharp sparse bound, pair-overlap control, and the ensemble barrier

- [SampleCompressionSparseLearner.lean](../proofs/SC06-seed-research/04-common-subseed/SampleCompressionSparseLearner.lean) improves the common key to |K0|+3r for any proper consistent learner after an initial seed with at most r remaining errors per output. For subclasses of d-sparse supports the bound is 3d.
- [SampleCompressionSparseLearnerTight.lean](../proofs/SC06-seed-research/04-common-subseed/SampleCompressionSparseLearnerTight.lean) proves **exact optimum 3d** for an explicit fixed globally proper consistent learner on a finite VC=d sparse class and a full negative sample. In particular, the common-seed lower bound is six at VC=2; it is not a lower bound for unrestricted sample compression.
- [SampleCompressionPairOverlap.lean](../proofs/SC06-seed-research/04-common-subseed/SampleCompressionPairOverlap.lean) permits two mistakes per point among eight outputs and bounds the key by |K0|+7+21r when distinct errors intersect in at most r points after K0. [SampleCompressionLineLikeLearner.lean](../proofs/SC06-seed-research/04-common-subseed/SampleCompressionLineLikeLearner.lean) derives VC≤r+1 and key≤7+21r for classes whose distinct positive supports intersect in at most r points. This gives **28 points for the line-like VC≤2 case** without bounding individual support size.
- [SampleCompressionProperEnsemble.lean](../proofs/SC06-seed-research/04-common-subseed/SampleCompressionProperEnsemble.lean) proves the exact ensemble-to-common-seed interface (the union of n training subsets of size s costs ≤ns) and the primal/dual loss-family VC bounds in the local model. [SampleCompressionStrongLaw.lean](../proofs/SC06-seed-research/04-common-subseed/SampleCompressionStrongLaw.lean) derives a 7/8 pointwise integer law from universal 15/16 weighted-multiset agreement, and proves a half-mass concentration sufficient condition.
- [SampleCompressionMassObstruction.lean](../proofs/SC06-seed-research/04-common-subseed/SampleCompressionMassObstruction.lean) proves an exponential ensemble-support obstruction for arbitrary fixed proper learners, even when each strong-law row is reachable with one training example. With VC≤2k+2, no ensemble of ≤2^k distinct rows trained on sets of ≤2^k points has a weak law in the constructed example. This does not rule out a common key of O(d), whose subsets can encode exponentially many candidates.

[proper_priority_oracle.py](../experiments/proper_priority_oracle.py) verifies exact common-key optima 6 for sparse VC2, 5 for one order-two projective plane priority, and 6 for one order-three priority; in 20 tested order-three priorities the optimum was 5 or 6. The integer certificates are in audit/. [Full proof notes and revised research plan](SC06ProperLearnerPlan.md). The classical epsilon-net/dual-approximation route yields a coarse finite bound for arbitrary proper VC2 learners; local Lean verifies its integer-law, dual-VC and ensemble interfaces, not the external sampling estimates. The general linear target remains open.


### 3.8 Decoder-known probability priors and relative-entropy correction

- [SampleCompressionPriorLaw.lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionPriorLaw.lean) proves that a 3/4 pointwise law within B bits of KL divergence of a fixed seed-dependent prior requires at most **6B correction labels**, independent of the candidate support size. A seed of r points and such a prior yield a no-side-information compression bound **15(r+6B)+3**. The unrestricted uniform finite prior formulation is equivalent to the original linear conjecture.
- [SampleCompressionPriorMenu.lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionPriorMenu.lean) proves the KL bound for a fixed mixture of at most 2^B baseline laws, and a zero-KL test for the earlier exponential-support example: its uniform row prior already fits the all-negative sample, with no correction. It also gives a necessary lower bound on the prior's mass of correct rows at every point.
- [SC06PriorLawNotes.md](SC06PriorLawNotes.md) presents the precise new target and a paper counterexample to the naive uniform raw version-space prior at VC≤2. The class construction is not claimed to be Lean-checked, but its necessary KL-mass inequality is.

The remaining task is to design fixed seed-dependent priors with linear seed and KL radius for arbitrary classes; large candidate populations alone are no longer a decoding obstacle.


### 3.9 Constructing priors: clone obstruction and repair, exact frontier, and class mixtures

- [SampleCompressionClonePrior.lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionClonePrior.lean) formalizes the arbitrary-budget counterexample to uniform raw version-space priors already at VC≤2.
- [SampleCompressionBalancedClonePrior.lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionBalancedClonePrior.lean) gives a proper group-aware repair on the same class with **one seed and KL radius two**, independently of private clone multiplicities.
- [prior_density_oracle.py](../experiments/prior_density_oracle.py) searches shared seed priors using an exact rational density cap and saves independently verifiable positive certificates. [SampleCompressionFreePriorGap.lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionFreePriorGap.lean) proves that the six-row VC2 example has a one-seed zero-radius free prior, hence an actual improper one-point compression scheme despite the one-representative obstruction.
- [SampleCompressionPriorUnion.lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionPriorUnion.lean) develops the finite class-mixture interface, with a logarithmic rather than linear cost for the number of component priors.

[Detailed prior-construction notes and finite frontier](SC06PriorConstructionNotes.md). General linear sample compression remains open.


## 4. Reproduce / 复现

### Lean 4.36.0 local proof suite (SC01–03, SC05, SC06)

Prerequisites: Git, Python 3.10+, elan, Lean 4.36.0, and the pinned Mathlib cache.

```sh
lake exe cache get
python fetch_upstream.py
python replay_sc06.py
```

The upstream downloader obtains the six original SC05 Lean modules from arXiv and checks SHA-256 before use. The replay applies only explicitly documented 4.30-to-4.36 mechanical API renames in memory and concatenates the local declarations in dependency order. The saved sources are not changed. It uses `-DwarningAsError=true`.

The complete local suite was replayed with exit code 0, no warnings and no sorryAx. See [audit/SC06-local-replay.log](../audit/SC06/logs/SC06-local-replay.log).

An existing environment can be reused:

```sh
python replay_sc06.py --lean-project /path/to/lean-project --upstream-dir /path/to/original-anc-files
```

Pinned Mathlib commit: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

### Lean 4.30.0 original proof and local quadratic adapter (SC04/SC05)

```sh
bash ReplaySC04Pinned.sh
```

The wrapper downloads and verifies the original Li archive and Zhou–Rong–Lin companion sources, then runs the original verifier and verifies our adapter against the actual compiled upstream declarations. This replay uses Lean 4.30.0 and Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f`.

See [audit/SC04ReplayProvenance.md](../audit/SC04-pinned/SC04ReplayProvenance.md), [original verifier log](../audit/SC04-pinned/SC04-original-joint-replay.log) and [local target log](../audit/SC04-pinned/SC04-local-project-pinned.log). The original 166-module joint declaration replay completed successfully; the two local unconditional target declarations use only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## 5. Sources and attribution / 参考资料

- S. Floyd and M. Warmuth, **Sample Compression, Learnability, and the Vapnik–Chervonenkis Dimension**, Machine Learning 21, 269–304 (1995), [DOI](https://doi.org/10.1007/BF00993552).
- Qiaoshu Li, **Entropy estimates for sample compression in binary concept classes**, v1.0.0, [Zenodo DOI](https://doi.org/10.5281/zenodo.25236907), [original archive](https://zenodo.org/api/records/25236907/files/Entropy-estimates-v1.0.0.zip/content). SHA-256: `a3cac690b3a56a1b30d972255b1c456996b4d048a86ab944eb2e325d369cb3d5`.
- Jianghong Zhou, Hao Rong, Chen Lin, **Length-Sensitive Sample Compression for Finite VC Classes**, [arXiv:2612.25653v1](https://arxiv.org/abs/2612.25653v1), [ancillary proof files](https://arxiv.org/src/2612.25653v1/anc). Proposition 11 is the SC05 bit-elimination input.
- [Goldbach: research proposal #13910](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/13910).

The upstream archives and third-party source files are intentionally fetched from the authors' own publication endpoints rather than republished here. The local mathematics and Lean development used AI-assisted research and proof engineering. No external submission or acceptance is implied.

**Last verified:** 2026-12-25.

## 6. Structural decomposition (2026-12-25)

See [structural research note](SC06StructuralDecompositionNotes.md). Repeated same-class XOR admits ordinary size 15k+3; a general fixed-arity Boolean composition admits size (9+6m)R+3; meet-closed classes admit exact d-point compression; ambient signed-meet covers yield a bounded prior; and strict covers require m*2^d >= n^d for the one-hot product class. Exact finite evidence separates common-factor and distinct-factor XOR at VC2. The universal structural decomposition remains open.

## 7. Ambient cover obstruction (2026-12-25)

The proposed universal signed-meet ambient cover route is false. The incidence class with k=2^d-1 has VC at most d; any cover by m signed-meet-closed superclasses of VC less than k requires n<=m*k*(k+1). The same class has ordinary compression at most 15d via one-sided small fibers. See [full proof and scope](SC06AmbientCoverObstruction.md).

## 8. Adaptive disagreement-fiber pools and exact CUDA search (2026-12-25)

The one-pivot adaptive composition adds one seed and ceil(log2(2r+3)) bits, while the multi-point unordered candidate-pool composition pays 2(a+r) bits. A selector class refutes uniform pure-VC fiber drop for every fixed baseline. The native CUDA search independently verified 128 distinct six-coordinate maximal VC2 classes with two tree-generated VC1 factors. See [proof and scope](SC06AdaptiveFiberNotes.md).

## 9. SC06-S: subquadratic terminal budget and common-price obstruction (2026-12-25)

The fixed-slack conditional terminal arithmetic yields O(d^2/log d) if the required state can be constructed. Single- and multi-gate reservoirs show that enlarging the existing entropy slack, cheaply preserving the zero law, and inferring bounded common prices from local caps cannot work in general. Sparse-price transfer and the explicit branch support/price bounds are formalized. The reservoir class is itself linearly compressible. See [full reasoning and limits](SC06SubquadraticNotes.md).

## 10. Linear information lower bound and adaptive KL composition (2026-12-25)

The full cube yields an explicit d<=6(k+b) lower bound, excluding universal little-o(d). Weighted-normal prior mixture, adaptive pivot and keyed KL composition, and a distributed-posterior mixture bound generalize the exact-pool interface. The unrestricted O(d) and o(d^2) targets remain open. See [proof notes](SC06LinearLowerAndAdaptivePrior.md).

## 11. Weighted prior tails (2026-12-25)

A fixed-prior weighted oracle with 1/8 error and KL budget B yields pointwise 3/4 weak accuracy at the same budget by fractional boosting. A tail mass >=2^(-B) suffices, and the reverse tail at error <=1/3 has mass >=2^(-4(B+1)). A nine-coordinate VC2 construction separates uniform-subset and arbitrary-weight tail tests. See [proof and scope](SC06WeightedPriorTailNotes.md).

## 12. Joint block descent and finite multiset tails (2026-12-25)

The finite 48(B+1)-tuple prior test gives all weighted tails with one extra bit; the nine-point gap has a unique shortest length-13 count vector. A joint witness-cover criterion enables rank drop, but the singleton-slice transversal can be arbitrarily expensive at VC3; even joint one-rank descent can cost r-1 in a parametric family. See [proof and scope](SC06JointDescentNotes.md).

## 13. Exact shared-prior synthesis and proper seed capacity (2026-12-26)

Exact eight/nine-point tail tests enable rational shared-key synthesis. The weighted-gap class has r=1,B=1 covering 4016 partial samples, while B=0 has a seven-sample Hall obstruction. Eight one-hot rows give a genuine r=0,B=3 tail prior versus exact B>=4. General proper sparse-support seed capacity excludes domain-independent B when r<d, even for KL weak priors. See [proof and scope](SC06SharedTailSynthesis.md).

## 14. Fixed-size tests, adaptive trees and sharp threshold products (2026-12-26)

The prior need only pass unweighted residual tests on floor(11B/5)+1 distinct examples for a bound of 12(r+floor(11B/5))+3. A 40-point VC-one example separates this test from weighted tails at fixed parameters, even with improper predictors. The separation uses a counting argument checked with integer arithmetic. Lean verifies that signed scores are equivalent to excluding deep adaptive trees per key. It also verifies that product thresholds force at least d retained points for any fixed bit budget on sufficiently large domains, and admit d-point compression. The construction of a linear tree cover for arbitrary VC classes remains open. See [proof and scope](SC06Shell.md).

## 15. Recoverable keys and disagreement grids (2026-12-26)

Stable choice removes marker bits for triggers, disagreement pivots and positive generators. Conjunction with a meet-closed VC-d factor costs at most d extra points. For every d at least four and every finite query budget, a VC-d grid admits d-point compression while the full version space on disagreements can retain VC dimension d for every baseline. Monotone levels also give arbitrary residual tree depth. Lean verifies these statements. See [proof, quantifiers and limitations](SC06StableGrid.md).

## 16. Shattered-subset matching and global seed counts (2026-12-26)

Local indicator spans yield Hall matching for every linearly independent family, ruling out the SC01 pairwise-conflict obstruction at budget d. A peeling condition suffices for global encoding. Prefix lists yield ordinary d-point compression and an alternative one-point scheme with d bits. For fixed residual depth m the constructed VC-d classes with N hypotheses require at least a constant times N^(2^d−1) distinct nonempty seed domains, even with no bound on single seed size. This rules out general peeling with the original class as reference for d at least two. It leaves general linear compression open. See [proofs and limits](SC06ShatteredHall.md).

## 17. Unbounded single-coordinate recursion at VC two (2026-12-26)

Lean verifies a recursive budget condition sufficient for ordinary compression. For each k a finite four-branch class of VC dimension at most two fails that budget at k but admits a symmetric two-point decoder for all partial samples. This separates the specified recursion from the compression objective. See [recurrence and proof](SC06PivotDepth.md).

## 18. Path reuse and dual column bounds (2026-12-26)

A recursive two-point invariant allows arbitrarily many routing decisions to share the same retained examples. Supported layouts give ordinary compression of size 2d. For t rows of cost at most k a single layout gives at most 6tk+1 column patterns. Even allowing arbitrary input maps and common input-dependent label flips per layout, m layouts covering n vertex stars must satisfy n ≤ (24k+2)m. The stars have VC dimension at most two and ordinary two-point compression. See [proof and scope](SC06PathReuse.md).

## 19. Exact compression of partial block samples and a direct VC lower bound on completions (2026-12-26)

For each finite visibility graph, sufficiently long blocks have optimal partial-sample compression size equal to the maximum domination number of an induced subgraph. The lower bound allows any fixed finite auxiliary alphabet. Explicit graphs give unbounded compression cost at partial VC dimension at most one. For all sufficiently long blocks, every total class realizing even just the one-hot rows has VC dimension at least the same graph parameter. Lean verifies the finite product Ramsey argument, private-coordinate shattering and the resulting ordinary d-point scheme for this partial family. General samples produced by the total extension remain outside this scheme. See [proof, thresholds and limitations](SC06HiddenBlock.md).

## 20. Independent probes and total Boolean compositions (2026-12-26)

Under an independent-probe hypothesis and a local candidate bound for edges wider than the probe alphabet, arbitrary overlapping Boolean compositions of r-point compressible classes admit ordinary compression of size 120rd. Here d bounds the VC dimension of the probe reference class. The proof uses permutations to generate factorially many traces on disjoint coordinate groups, then charges the logarithm of the number of local messages via a telescoping sum. In particular, full-mask equality queries over a finite alphabet of at least three symbols admit ordinary 120d compression when the gate distinguishes zero hits from each one-hit input. These are total classes. No general representation theorem is established. See [proof and exact hypotheses](SC06ProbeCompression.md).

## 21. Worst-case VC dimension and compression for fixed input dependencies (2026-12-26)

Fix any domain, a finite set of factors and the factors visible to each input. Allow arbitrary input-dependent Boolean gates. With local VC dimension at most r, the worst VC dimension lies between Dᵣ/64 and 8Dᵣ. With local ordinary compression size at most r, the worst ordinary compression size lies between Dᵣ/384 and 124Dᵣ. The parameter Dᵣ uses only the incidence relation and r. The lower bound uses randomly ordered thresholds on disjoint parts of the input and a finite rational collision estimate. All other assumptions on probes or local list sizes have been removed for this worst-case comparison. Two models with identical local classes and essential coordinates can have VC dimensions 1 and n on the same n inputs. The unrestricted conjecture remains open. See [proof and quantifiers](SC06SupportRank.md).

## 22. Priority compression and a square-root dependence on the logarithm of the class size (2026-12-26)

For a class with N binary hypotheses on an arbitrary domain, VC dimension at most d and N at most 2^(rL), ordinary labeled compression uses at most 32dr+6L points. In particular N ≤ 2^(dt²) gives 38dt points. For a finite domain of size n this also gives O(d sqrt(1+log(n/d))) when 1 ≤ d ≤ n. On a finite domain one can order the labeled k-subsets. An obstruction to the required order is closed under all deletions and both new labels. Its stationary law balances signed products, and a double-sampling argument finds a 32d-point subset that shrinks the current candidate family exponentially. Fixing that subset preserves the obstruction at the reduced budget. The size dependence remains. See [proof, local obstruction and limits](SC06Exchange.md).

## 23. Conditional compression by local splitting, two-answer stars and weighted tests (2026-12-26)

For a projection on t inputs, fewer than 3t additional labeled points suffice to stabilize its trace count against all remaining single-point restrictions in an exchange family. This confines future moves to a region with low initial splitting and high conditional splitting. A bound of 4t+s follows if no such region supports both a star of size greater than s with a common two-answer extension and more than 2^(rL) local traces, where s ≥ 32dr+6L. This gives a conditional 58d bound on arbitrary domains. A separate recursive condition recovers one-point compression for VC dimension at most one. Weighted deletion tests and finite examples show where the individual approaches stop. See [theorems, proofs and examples](SC06Zone.md).

## 24. Recursive tests and the cost of a fixed order (2026-12-26)

For every K, one finite class of VC dimension at most two passes all weighted and star tests up to K while admitting ordinary compression to four points. A sufficient criterion uses adaptive depth on a common set of inputs. Two disjoint copies fail this criterion at arbitrarily large budgets and still compress to eight points. See [construction and proof](SC06ExchangeDepth.md).

On finite domains the minimum fixed-priority budget adds exactly under independent products of nonempty classes. A ten-row pentagon has VC dimension two, ordinary labeled compression size exactly two even with improper decoding, and fixed-priority size exactly three. Its n-fold product has VC dimension 2n, ordinary compression size at most 2n and fixed-priority size exactly 3n. This rules out a universal d plus constant bound for fixed priorities. The general linear compression conjecture remains open. See [decoder, lower bounds and product proof](SC06PriorityGap.md).

## 25. Worst-case compression per copy under independent repetition (2026-12-26)

For a nonempty finite binary class on a finite domain, a discounted covering linear program computes the asymptotic number of points per copy, for either ordinary or proper decoding. The proof uses a product dual bound and constructs one deterministic decoder by a probabilistic argument over empirical frequencies of the partial samples. For the pentagon the ordinary rate lies strictly between 0.66748 and 0.66749. The proper rate lies strictly between 0.70159 and 0.70160. At 60 copies even proper decoding needs at most 54 points. The general argument is a [paper proof](SC06PowerRate.md). The [exact verifier](../experiments/pentagon_rate.py) checks 60 rational controls, the two dual polynomials, interval comparisons and the finite 60-copy estimate. These statements go beyond the current Lean replay.

## 26. From compression of independent copies to a single sample (2026-12-26)

For n positive, an ordinary scheme of total size rn on n independent copies of H gives a single-copy scheme of size 16(6r+b+10) if the input domain has at most 2^(2^b) points. On arbitrary domains with at most 2^(2^b) classifiers, the resulting budget is 16(12r+b+13), or 16(6r+b+d+13) given VC dimension at most d. No restriction on cross-block dependence of the joint decoder is needed.

The Lean proof derives discounted covers from the product scheme by a finite minimax argument. Padding a short key with observed examples and mixing over lengths enables deterministic rounding. A converse supplies a fixed distribution on partial samples on which all joint decoders limited to rn points have exponentially small success if the input-size condition holds and the stated single-copy budget fails. A compactness argument also covers possible obstructions on infinite domains. See [proof, constants and scope](SC06OneShot.md). The general linear conjecture still requires a universal bound and control of the domain-size term.

## 27. A single randomized decoder for all example weights and accuracies (2026-12-26)

On finite domains, a joint ordinary scheme averaging at most r retained points per copy gives a common table of output distributions. For every weighted realizable sample and integer D at least two, some key of at most 32r observations yields weighted error at most 1/D with probability at least D^(-256r). The decoder receives only the key. Conversely, if both the key size and the confidence exponent are at most r, and the domain size is at most 2^(2^b), one ordinary deterministic scheme needs at most 16(36r+b+10) points. These statements use positive integer r.

The Lean proofs use a training subset that tests every short key at once, and a decoder that overwrites all received labels after guessing a submessage. Tables designed separately at each accuracy also suffice after increasing the confidence exponent by two. The constant-factor comparisons to the asymptotic rate additionally use the paper proof of the rate formula. See [statements, proof and remaining questions](SC06KeyLaw.md). Neither a universal linear rate nor a domain-independent deterministic rounding bound is established.

## 28. One iid training law and bounded-length tests (2026-12-26)

For VC dimension at most d with positive d, a single ordinary scheme works on arbitrary domains. If a realizable sample has at most d times 2^t points, its message has at most K(d,t) = 16(384dt+d)+2 points, simultaneously for every positive integer t. Given any probability weights, a possibly different message of the same size bound gives weighted error at most 2^(-t) under the same deterministic decoder. A discrete colorful-face argument selects one training law for all test coordinates. Averaging the prediction scores over all permutations makes the iid training histogram sufficient, and a common decoder removes the count information across all precisions.

On finite domains the discounted agreement condition at budget r implies a family of bounded-length tests, and passing these gives the original condition at budget 3r+1. For each fixed finite class and positive r only finitely many tests remain after two automatic ranges are removed. The statements and conversions have Lean proofs. The length and precision logarithms remain, and converting the tests into a deterministic single-copy scheme still costs a domain term. See the [proof and limitations](SC06Resampling.md).
