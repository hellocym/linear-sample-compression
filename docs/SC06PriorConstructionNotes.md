# SC06-E: constructing seed-dependent priors

This round investigates the construction left open by the decoder-known prior/KL correction interface.

## 1. A verified obstruction and a repair for the same family

For any seed budget r and KL budget B, take n=r+1 groups, D=3^(B+2), M=D(n+1)+1, and M^(i+1) private clones in group i. Each nonzero hypothesis is positive on its group point and its own private clone point; the zero function is also included. This is a subclass of the 2-sparse class, hence VC≤2. Use the all-negative sample of group points.

A key of at most r group labels leaves some group unblocked. Let i be the largest surviving group index. Its M^(i+1) rows all survive. The number of surviving rows correct at group i is at most 1+n M^i (zero plus smaller groups). Consequently D times this count is at most M^(i+1), so the uniform raw version-space prior gives prior correct mass at most 1/D. The previously verified necessary KL mass inequality rules out radius B for every such key. This confirms the earlier paper obstruction in Lean without needing to enumerate the private clones.

The repair for the very same family is decoder-known and proper: use a positive clone as the one-point key when available, thereby identifying the target row. Otherwise use a positive group point, and choose the uniform prior on the corresponding group. All remaining clone labels are negative; every clone point is misclassified by at most one row in that group. For groups of at least four rows the uniform component is already weak. For smaller groups a fitting delta law has density ratio at most four, hence KL at most two bits. If there are no positive labels, use the zero row with the empty key. Every candidate in the construction is a member of the original class.

Lean: uniform_clone_prior_fails, balancedClonePool_proper, clone_balanced_prior. Uniform raw version-space weights are not a general solution, even at VC2. A fixed group-aware prior can repair arbitrary clone multiplicities. The general quotient-aware construction problem is still open.

## 2. Finite oracle for shared priors

The exact rational density-cap oracle jointly chooses a normalized prior p(K) for every possible retained key K and a witness q(S,K) for one key of each realizable partial sample S. It imposes

    q(S,K,h) <= 2^B p(K,h),
    sum_h q(S,K,h) = 1,
    sum_{h correct at z} q(S,K,h) >= 3/4 for each z∈S.

The density cap implies a KL bound of B bits but is stronger than KL alone. A positive certificate is independently validated with exact Fractions on all realizable partial samples. An UNSAT solver status is a negative result only for this finite density-cap formulation; it is not an independently verified KL or compression lower bound.

For the VC2 six-row hard class, with all 62 realizable partial samples, the first tested feasible radii are:

| Seed budget r | Free optimized prior | Optimized version-supported prior | Uniform raw version prior |
|---:|---:|---:|---:|
| 0 | B=2 | B=2 | B=2 |
| 1 | B=0 | B=1 | B=2 |
| 2 | B=0 | B=0 | B=1 |

All displayed feasible cells have exact positive certificates. The previously tested smaller radii returned solver UNSAT (not new kernel proofs). The star class on three vertices admits a version-supported one-point zero-radius prior on all 226 samples. The clone projection with group multiplicities 1,4,16 gives r=1, B=0 with optimized version-supported prior, versus r=1, B=2 with uniform raw version prior. That experiment is explicitly the group-coordinate projection, with duplicate rows representing private-coordinate hypotheses, not the full clone-domain theorem.

The free r=1, B=0 six-row table is additionally converted to a kernel-checked Lean proof. Each key has a fixed ensemble of four (possibly repeated) proper rows; a finite Boolean checker proves the 3/4 condition for all samples. A zero-radius prior needs no correction points, so it yields an actual one-labeled-point no-side-information compression scheme, with the decoder permitted to be improper. In particular, the majority for one of the keys is the bitmask 11, outside the original six rows. This is strictly stronger on that class than a single-representative weak trace system, which was previously proved unable to use one point. It is not a statement about arbitrary VC2 classes.

Lean: indexedPrior_zero_law, compressible_of_prior_pool_zero, hardClass_prior_strict_gap.

## 3. Structural direction: mixtures of class-specific priors

A prior-dependent radius should be stable under finite unions of concept classes. If the class is a union of m subclasses each admitting seed budget r and KL budget B, one can mix their fixed priors at the same key K, on the union of their candidate sets. Each component is dominated in density by the mixed prior times m. Therefore its good law incurs at most an additional log2(m) bits, and the choice of component need not be transmitted. At unused keys, normalize each prior by a fixed fallback singleton. This gives a sufficient decomposition target: cover H by at most 2^{O(d)} subclasses each with a uniform O(d) prior construction. Lean: priorWeakLaw_dominated_extension, normal_prior_seed_pool, prior_seed_pool_iUnion. The sufficient finite decomposition assertion and its implication to the linear conjecture are formalized as FinitePriorDecomposition and linear_of_prior_decomposition. The resulting constant is 15a+90(b+c)+3 when the component seed/radius bounds are ad, bd and there are at most 2^(cd) components.

The central unresolved target remains a uniform proof for arbitrary finite VC classes. The clone repair shows that the prior must be sensitive to structural groups rather than raw hypothesis counts. The six-row strict gap shows the decoder should retain freedom to form improper votes rather than choose exactly one proper representative. The next construction should combine quotient-aware priors and adaptive decomposition with a linear retained-key budget.
