# SC06-E: proper learners, approximate blockers, and ensemble barriers

## 1. Sparse errors: sharp 3d common-seed bound

Let A be any fixed proper consistent learner, S a realizable labeled sample, and K0 ⊆ S an initial key. Assume every proper row fitting K0 makes at most r errors on S. Starting at K0, take A(K0), then retain its entire error set; repeat three times. The four outputs A(K0), A(K1), A(K2), A(K3) have pairwise disjoint error sets: every later training set includes the earlier errors. If one output fits S exactly, use it; otherwise the four outputs are distinct and their uniform law has pointwise accuracy at least 3/4. All four are obtained from subsets of K3, so the key is at most |K0|+3r.

For any subclass of the class of positive supports of size at most d, retain all positive labels first. If their number is p≤d, every proper consistent output fitting those positives has at most d-p remaining errors; hence the total is p+3(d-p)≤3d. Lean: proper_subseed_bounded_errors and proper_subseed_smallSupport.

The bound 3d is optimal for this fixed-learner interface. On the finite domain Fin(4d), use the complete d-sparse class and the all-negative sample. For a negative training set T of size at most 3d, the learner chooses a support of exactly d points inside the initial prefix of length |T|+d, avoiding the observed points. The choice exists since at most |T| points are excluded. On other samples extend the rule to a proper consistent learner. For a key K with |K|<3d, every learner output on a subset of K makes exactly d errors inside the common prefix of length |K|+d<4d. It cannot have 3/4 accuracy on that prefix. Therefore the entire subseed pool fails WeakOn. The previous upper bound yields exact optimum 3d; at VC=2 it is six. Lean: sparseLearner_exact_seed. This is a lower bound for the specified learner, not for unrestricted sample compression.

## 2. Approximate blockers: pairwise overlap instead of disjointness

The singleton error-blocker mechanism does not generally extend past VC=1. A different sufficient condition is bounded pairwise error intersections, even with unbounded individual error sets.

Assume distinct proper hypotheses fitting K0 have overlapping errors on at most r points. Maintain a sequence of distinct outputs. After each of the first seven, add one actual error (ensuring the next output is new) and the intersection of its error set with every previous output's error set. The seventh addition completes all 21 pair intersections. No point can be misclassified by three distinct outputs, because the third would have trained on the common error of the first two. The eighth output does not need a blocker. Uniform mass over the eight outputs has accuracy at least 3/4. The common seed size is at most |K0|+7+21r. If some output is exact, stop earlier.

Lean: proper_subseed_pair_overlap.

For a class whose distinct positive supports intersect in at most r points, the VC dimension is at most r+1: a shattered set of r+2 points would yield two distinct rows agreeing positively on r+1 points. If there are more than r positive labels, any r+1 positive labels identify the target. Otherwise, with p≤r positives retained, pairwise errors of any two proper consistent rows overlap on at most r-p points. Thus the same method yields at most p+7+21(r-p)≤7+21r. In particular, the line-like VC≤2 case (r=1) has a 28-point common seed for every proper consistent learner, without any individual support-size bound. Lean: lineLike_proper_subseed.

## 3. Arbitrary VC2: a coarse, classical upper bound and the new local bridge

There is no difficulty establishing some constant bound for VC2 from classical VC sampling. The new work is about a *small* constant, and eventually a universal constant times d.

Using the explicit VC epsilon-net and epsilon-approximation estimates documented in CslibFrontier (see sources below), one can derive a very loose common-key bound for every fixed proper consistent learner. This is an application of the classical Moran–Yehudayoff route, not a novel general solution.

For d=2 choose s=2048 and t=65536. For any weighted multiset of sample points, the VC epsilon-net bound with error 1/16 and confidence 1/2 is at most 128(2 ln 768+ln 8)<2048. Thus some training subset with at most s distinct points guarantees at least 15/16 accuracy under that multiset for any proper consistent learner. The new local integer-potential lemma strongLaw_of_weighted_tests turns this guarantee into a 7/8 pointwise law on all candidates trained from subsets of size ≤s.

Map the candidate hypotheses to their distinct error subsets of the fixed labeled sample. In Lean, lossRows_vc and lossRows_dual_vc prove that this primal loss family has VC≤d and its dual has VC≤2^(d+1)-1, hence at most 7 for VC2. Push the strong law to the loss rows. The CslibFrontier uniform approximation formula for accuracy 1/8 and confidence 1/2 is 1024(14 ln 80+ln 8)<65536. Therefore the dual loss family admits a uniform multiset of t rows whose per-point error is at most 1/4. Choose one short training subset for each output. Their union has size ≤st=134217728. The new local common_seed_of_ensemble theorem verifies the last conversion without side information. The analogous general bound is O(d·2^d).

The finite VC epsilon-net and epsilon-approximation theorems are cited external results. The local Lean replay checks the integer-law argument, the loss/dual VC bound and the ensemble-to-key conversion; it does not replay the external CslibFrontier sampling development or prove an unconditional 134217728 theorem in the local Lean model. The mathematical corollary follows by the cited estimates, and is deliberately distinguished from the locally kernel-checked interfaces.

## 4. Concentrated laws: sufficient but not universally available

If a 7/8 accurate pointwise integer law assigns at least half its total weight to a subpool F, conditioning on F retains at least 3/4 accuracy. If |F|≤m and every row in F can be trained from ≤s examples, the union is a key of ≤ms points; the decoder need not receive F. Lean: weakLaw_of_concentrated_strongLaw and common_seed_of_concentration.

This criterion suggests a potential path through carefully designed learners, but one must not demand an absolute constant number of candidate rows for every fixed proper learner. The explicit incidence family in SampleCompressionMassObstruction.lean demonstrates the relevant barrier: the domain consists of all subsets of size at most s of a set of m=2n row indices, and each nonzero hypothesis is a row-membership indicator. The class includes the zero hypothesis and has VC dimension ≤log₂(m+1). On the full all-negative sample a training set of size r with rs<m cannot exclude every nonzero row. There is a globally proper consistent learner that chooses an available nonzero row on all such inputs; on singleton inputs a flip on the index pairs ensures every row is reachable. The uniform law on all nonzero rows has per-point error ≤s/m, and thus is strong when 8s≤m. But any subpool of at most s nonzero rows is simultaneously wrong on the domain point given by their own row indices. It fails even WeakOn. For n=2^(2k), s=r=2^k, k≥2, VC dimension ≤2k+2, every strong-law row is reachable from a singleton, yet no ensemble of at most 2^k distinct rows trained on at most 2^k points has a weak law.

This is an exponential candidate-support obstruction, not an exponential retained-sample obstruction: one common seed of O(d) points still has 2^{O(d)} subsets. Thus the linear strategy must exploit shared training points across exponentially many outputs, or choose a learner with additional structure. A proof cannot simply multiply an O(d) training length by an absolute constant number of rows for arbitrary learners.

## 5. Research plan to resolve the actual linear target

1. Finite low-dimensional benchmark: search finite irredundant VC2 classes with adversarial fixed proper learners. The known sharp sparse example needs six seed points. Determine whether arbitrary VC2 can be bounded by a small constant such as 6–12, or find certified larger counterexamples. Separate fixed learner from existence of a specially chosen learner.
2. Local dual complexity: avoid estimating the full dual VC of H by 2^d. Seek a sample-dependent short-trained candidate family whose loss patterns have lower effective dual complexity and whose outputs share a short training key. A constant-sized support is too restrictive, as the incidence example proves.
3. Adaptive amortized blocking: bound the total number of retained points across several error-overlap control steps by O(d), not the size of individual error sets or the number of hypotheses. The pair-overlap result is a model case; exact single-point blockers do not hold universally. Permit dense sets of outputs generated from subsets of the same K.
4. The exact final target remains: for every finite H of VC≤d, choose a fixed candidate-list generator so that for every S there exists K⊆S with |K|=O(d) and a 3/4 pointwise law supported on at most 2^{O(d)} candidates obtainable from subsets of K. Once achieved, the previously verified common-seed and no-auxiliary-information interfaces complete the original theorem. No general proof of this step has been obtained.

## Sources for the classical bound

- S. Moran and A. Yehudayoff, Sample Compression Schemes for VC Classes, https://arxiv.org/abs/1503.06960.
- CslibFrontier VC epsilon-net sample size: https://www.cslib.io/cslib-frontier/CslibFrontier/MachineLearning/PACLearning/EpsilonNet.html
- CslibFrontier uniform convergence epsilon approximation: https://www.cslib.io/cslib-frontier/CslibFrontier/MachineLearning/PACLearning/EpsilonApproximation.html
- CslibFrontier Moran–Yehudayoff compilation: https://www.cslib.io/cslib-frontier/CslibFrontier/MachineLearning/PACLearning/Compression/MoranYehudayoff.html


## 6. First VC2 fixed-priority pressure test

The new proper_priority_oracle.py computes all outputs obtainable from subsets of a common key for a fixed first-consistent proper learner, and uses exact integer Z3 constraints. Its independent verifier enumerates every subset of a given key to reconstruct the candidate pool; for a negative key it uses integer weights on sample points with error strictly greater than 1/4 for every candidate, and for a positive key it checks integer candidate weights pointwise. It verifies all keys at the lower budget (monotonicity rules out smaller ones).

- Sparse d=2 on eight points: optimum 6; all 56 five-point keys have verified negative witnesses.
- Projective plane of order two, seven points, with lines and singleton supports and zero: one typical fixed priority has optimum 5, checked all 35 four-point keys.
- Projective plane of order three, thirteen points, with lines and singleton supports and zero: seed 20261225 has optimum 6, checked all 1287 five-point keys. A scan over 20 priority seeds (0..19) gives thirteen optima of 5 and seven of 6. The hardest certificate is saved. These are finite examples, not a universal VC2 upper bound.

Reproduce: python experiments/proper_priority_oracle.py --case plane --q 3 --scan 20 --output audit/SC06/certificates/proper-plane-q3-best.json
