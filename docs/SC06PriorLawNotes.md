# SC06-E: decoder-known priors and relative entropy

The candidate population may be exponentially large without requiring exponentially many retained labels. The new sufficient condition measures how far a good probability law lies from a prior fixed by the decoder for a given seed. It does not require transmitting the law itself.

## 1. Relative-entropy correction bound

Fix a finite candidate set C and a prior p on C (nonnegative and total mass 1). Let q be a witness probability law on C satisfying:

- q is supported where p is positive;
- every sample point is predicted correctly with q-probability at least 3/4;
- D(q || p) = sum q(h) ln(q(h)/p(h)) ≤ B ln 2.

The same p must be available at decoding. On a correction point, multiply each correct candidate's weight by 3, leaving other weights unchanged. The decoder uses the weighted majority and separately restores the labels on retained correction points.

For an actual mistake, at most half of the current weight is correct, so the total weight grows by at most a factor of 2. After m distinct errors the total Z is at most 2^m. The finite variational inequality, proved directly from ln t ≤ t−1, gives

ln Z ≥ ln(3) · E_q[number of correct corrections] − D(q || p)
     ≥ (3m/4) ln(3) − B ln(2).

Because 3^9 > 2^14, m≤6B. The final weights depend only on the correction set, not its order. Hence no ordering or witness law is sent. With a retained seed of r points, the verified two-part and SC05 interfaces give a no-auxiliary-information bound 15(r+6B)+3.

Lean: finite_variational_three, prior_count_bound, prior_pool_key, compressible_of_prior_pool. If one can uniformly construct such fixed seed-dependent priors with r≤ad and B≤bd for every sample of a finite VC≤d class, the original conjecture follows with constant 15a+90b+3; the unrestricted finite prior assertion is logically equivalent to linear sample compression (a known decoder supplies a singleton prior and B=0). Neither statement asserts that such priors have been constructed generally.

## 2. Fixed menus and the old exponential candidate family

If q(h)≤2^B p(h) for every h, its KL is at most B bits (normalization and monotonicity of logarithm). In particular, average a fixed menu of M laws ahead of time, with M≤2^B. Any component that is 3/4-good for the particular sample is dominated by the average with factor M. The component ID need not be sent.

Lean: priorWeakLaw_of_domination, priorWeakLaw_of_menu.

The exponential candidate-support obstruction in SampleCompressionMassObstruction.lean has a natural test prior: uniform over all nonzero membership rows. When 8s≤2n, each point in its all-negative sample has prior error at most s/(2n)≤1/8. The prior itself is a suitable witness, KL=0, and the prior-majority decoder fits this sample without recording a correction or a seed point. This is a sample-specific example; it does not say the same prior works at radius zero for all samples of the class. It shows explicitly that a large required support and a large information radius are different things.

Lean: massRows_prior_zero, massRows_prior_predicts.

## 3. A necessary test for any proposed prior

If the KL radius is at most B, every labeled sample point must have prior probability of being correctly predicted strictly greater than 3^(-(B+2)). To see this, assign score B+2 to all correct rows and 0 to the others. If their prior mass is at most 3^(-(B+2)), the tilted total is at most 2, whereas the variational lower bound with q's success probability at least 3/4 gives a contradiction since (3/4) ln 3 > ln 2.

Lean: prior_good_mass_lower.

This gives an explicit obstruction to **uniform raw version-space priors** in general. Fix any proposed seed budget r and KL budget B, take M=3^(B+2)+1 and r+1 sample coordinates indexed by 0,...,r. Outside the sample make disjoint sets of private clone coordinates, with M^(r+1-i) coordinates for group i. The concept class consists of the all-zero function and, for each clone in group i, its two-point positive support {sample coordinate i, that private clone}. This is a subclass of the 2-sparse class, so VC≤2. Use the all-negative sample on the group coordinates. Any K with |K|≤r eliminates at most r groups. The largest surviving group has M^k distinct hypotheses for some k≥1. The uniform prior among all concepts fitting K assigns probability of correct prediction at this group's coordinate at most

(1+M+...+M^(k−1))/(M^k+1+M+...+M^(k−1))
 < 1/(M−1) = 3^(-(B+2)).

Here the denominator displayed is a convenient worst-case upper-ratio bound attained when every smaller group remains; deleting any smaller groups only decreases the ratio. Thus the necessary prior-mass test fails for every such K, although the sample is realized. The full finite-class construction was subsequently encoded and checked in SampleCompressionClonePrior.lean; see [prior-construction notes](SC06PriorConstructionNotes.md). It refutes this specific naive prior family, not the existence of a well-designed prior.

## 4. Revised target

For arbitrary finite H, choose a fixed map K ↦ (candidate family, probability prior). For every realizable S, find K⊆S with |K|≤ad and a good witness q lying at KL radius ≤bd. The prior may be a mixture or assign positive mass to entire large groups; it should not reward multiplicity of private-coordinate clones. Investigate quotient-aware priors, and entropy increments under seed refinement rather than trying to force a constant number of good candidate rows or uniform raw version-space weights.

Related literature: Cai et al., Near-Quadratic Sample Compression for All VC Classes, https://arxiv.org/html/2611.25011v1, Sections 2–4. Their fixed-order representative pool and cell-entropy increments are relevant, but the shown refinement budget has O(d log d) continuing rounds with O(d log d) points per round, and does not establish a uniform O(d) seed and KL-radius construction.

The general linear sample compression conjecture remains open.
