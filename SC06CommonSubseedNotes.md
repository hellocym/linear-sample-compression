# SC06-E common seed and representative lists

## 1. Uniform interface

For fixed learner lists A(T), define P(K) as the union of A(T) over all subsets T of K. If every list contains at most 2^t hypotheses, then |P(K)| ≤ 2^(|K|+t). The same bound holds for fixed lists per trace cell (the cell is a subset of the seed).

If every realizable sample S admits K ⊆ S of size at most r and P(K) supports a pointwise 3/4 law on S, the verified weak-pool and bit-removal interfaces give a no-side-information compression scheme of size 15(r+8(r+t))+3. If r=ad, t=bd, the finite-domain construction gives universal constant 135a+120b+3 (with d=0 handled separately). Arbitrary finite lists are logically equivalent to the original linear conjecture, because a linear compression decoder supplies singleton lists.

## 2. Counterexample to generic weak-learner seed sparsification

This is an explicit family for every k ≥ 0, not an asymptotic random construction. Let n=k²+1 and let the domain consist of two disjoint parts:

- right: the n coordinates [n];
- left: all subsets A of [n] of size at most k.

Direct each cross edge A→y when y is not in A, and y→A when y is in A. There are no within-part edges. A singleton learner on a labeled example (x,b) predicts b everywhere except along outgoing edges from x, where it predicts the opposite label. Its output on other training sets is the constant false classifier.

The concept class consists of the two constant functions, so its VC dimension is exactly one. For any weighted realizable constant-label sample let w(x) be its integer weights with positive total M (arbitrary rational weights can be rescaled). The total weighted directed error over a training point drawn from those same weights is exactly the product L·R of the total weights on the two parts, since every cross pair contributes once. In particular L·R≤M²/4. Hence a positive-weight sample point has outgoing error mass at most M/4, proving the one-example 3/4 weak guarantee on every weighted sample. The learner fits its singleton training example.

Now take the full positively labeled sample. Given any K of at most k retained points, the selected left vertices omit at most k² coordinates in total. A right vertex outside that union is misclassified by every selected left singleton learner. The selected right vertices form a set of size at most k, hence have a common outgoing error at the corresponding left vertex. The constant false default also misclassifies both witnesses. Thus every output obtainable from subsets of K is incorrect on at least one of these two sample points. No candidate achieves 3/4 accuracy even on that two-point subset (if the two points coincide, the one-point failure is stronger). Consequently neither WeakOn nor WeakLaw holds.

This refutes a universal implication from the ordinary weighted weak guarantee to a small common seed for a **fixed arbitrary improper learner**. It does not refute sample compression, and it does not refute existence of a suitably designed learner. The constant class itself is trivially compressible.

## 3. Positive result for proper consistent learners, VC=1

Instead suppose A(K) always belongs to H and fits the realizable training subset K. Fix a realizable sample S with target h. For VC dimension one, the sets of hypotheses disagreeing at sample points are laminar whenever they intersect (this follows from the verified VC1 comparability lemma).

For an erroneous learner output g, choose an error point p whose disagreement set has maximum cardinality among errors of g. Every disagreement set at a point misclassified by g is contained in the disagreement set at p. Any subsequent proper hypothesis fitting p therefore has an error set on S disjoint from g's error set. This is a single-point error blocker.

Starting from an empty key, take the learner output; if exact, stop. Otherwise add its blocker and repeat. After at most three additions there are four distinct proper outputs with pairwise disjoint errors, unless an exact output was reached earlier. Their uniform law has pointwise accuracy at least 3/4. Every output was trained on a subset of the same at-most-three-point key. The Lean proof works for any proper consistent learner, not only an existentially chosen one.

## 4. List benefit, finite exact instance

The previously verified six-row class on four coordinates (rows 3,4,9,10,12,15) has VC dimension two and admits no one-seed single-representative weak trace system. The new two-per-cell table permits an exact-fitting candidate with one seed on every one of its 62 realizable partial samples. The exact Boolean solver uses shared lists for all keys and all samples; the independent verifier enumerates every ternary partial labeling, checks every cell's cardinality, and requires an exact fitting candidate. The same table and strict gap are independently verified by Lean in SampleCompressionListGap.lean. This is a strict separation of the one- and two-representative formulations at budget one, not a result about all dimensions.

## 5. Remaining target

Use the proper consistent output restriction or another certified structural condition that rules out the oriented-error counterexample. Exact one-point blockers cannot simply be assumed in dimension two: the class containing the zero function, the all-one function and all point indicators has VC at most two, and an all-one output on an all-zero sample can overlap a point indicator at every coordinate. To exclude all such overlaps as a single step requires retaining every point. The next construction should control pointwise cumulative error or adaptively avoid expensive blocking steps, rather than merely assuming disjointness of arbitrary outputs. The general linear conjecture remains open.
