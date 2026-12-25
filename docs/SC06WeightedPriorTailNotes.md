# SC06: weighted prior-tail characterization and finite obstruction

Date: 2026-12-25. The universal linear and subquadratic compression targets
remain open. This round turns the weak-prior requirement into a reusable
weighted-tail criterion and tests the distinction from uniform subsets.

## 1. Weighted oracle to a global KL weak law

Let C be a finite candidate pool for a realizable sample S and p a
normalized prior on C. Suppose every probability weighting w on S admits
a posterior q supported by p such that its KL divergence from p is at
most B bits and its weighted expected prediction error is at most 1/8.

This implies a PriorWeakLaw for S with the **same** B bits: there is
one posterior whose error at each sample point is at most 1/4.

A constructive argument avoids invoking a separate minimax theorem.
For nonempty S of size m, initialize example weights W_z=1 and let R
be the zero cumulative posterior. For T=48m rounds, normalize W to a
probability weighting, invoke the oracle q, add q to R, and update

    W_z <- W_z * (1+err_q(z)/2).

The weighted mean error <=1/8 gives total example weight growth at most
17/16 per round, hence W_z <= m(17/16)^T. For e in [0,1],
log(1+e/2)>=e/3 (by log(1+y)>=y/(1+y)).
Consequently the cumulative error at z is at most
3 log W_z <=3 log m+3T/16 <=T/4. The posterior q*=R/T has pointwise error
at most 1/4.

The KL budget is preserved without paying for the number of rounds.
At round n the unnormalized mass R has total n, and its divergence
from n*p is <=n*B*log 2. Adding the next unit posterior and using the
two-term log-sum inequality at each row gives the (n+1)-round bound.
Divide by T at the end. The empty sample is handled by p itself.
The round count is an existence device; none of the rounds is transmitted
in the compression message.

[Lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionWeightedOracle.lean):
WeightedKLOracle, cumulative_kl_step, weighted_oracle_to_prior.

## 2. Sufficient weighted tail condition

For every probability weighting w on S, let E_w be the candidates of
weighted error at most 1/8. Assume p(E_w)>=2^(-B) for every w, with the
same fixed prior p.

Conditioning p on E_w produces a posterior of weighted error <=1/8
and KL exactly log(1/p(E_w)) nats. This costs at most B bits and satisfies
the oracle of section 1. Therefore the entire pointwise 3/4-accuracy
weak law follows.

For a class H, a TailSeedPool means that each sample selects a seed of
size <=r indexing a normalized prior satisfying this weighted tail.
The existing correction interface gives ordinary compression

    15(r+6B)+3.

Hence r,B=O(d) would give linear compression, and r,B=o(d^2) would give
a new universal subquadratic upper bound. The missing part is construction
of the shared seed-dependent prior, not the conversion.

[Lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionPriorTail.lean):
conditioned_prior_budget, tail_to_weighted_oracle, tail_to_prior_weak,
prior_of_tail_seed_pool.

## 3. Reverse tail bound

Suppose a 3/4-correct pointwise posterior q has KL<=B bits against p.
For any probability weighting of the sample its expected weighted error
is <=1/4. Thus the event E of weighted error <=1/3 has q(E)>=1/4,
by Markov's inequality.

For any E having posterior mass Q>=1/4 and prior mass P, a log-sum
argument gives Q log(1/P) <= KL(q||p)+log 2. To see this, P>0 by
absolute continuity. Tilt p by multiplying it by 1/P on E; the resulting
unnormalized reference has total 2-P<=2. Apply log-sum to q versus
this tilted reference and expand its log ratios. It follows that

    p(E)>=2^(-4(B+1)).

So a weak posterior forces a nontrivial prior tail for every weighting,
at the weaker threshold 1/3. This does not say that the original p
has a tail at the stricter threshold 1/8.

[Lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionPriorTail.lean):
event_mass_from_kl, prior_weak_to_weighted_tail_lower.

For clarity, the threshold gap can be bridged at the **existence** level
by a constant-size majority ensemble. Take nine independent draws from
q. Since each point has individual error <=1/4, its majority error is
at most the Binomial(9,1/4) upper tail from 5 through 9, which is <1/16.
The product posterior has KL at most 9B against the product prior;
push forward by majority. By log-sum KL does not increase. For each
weighting, Markov now gives posterior tail mass at least 1/2 at error
<=1/8. The event lemma supplies prior tail at least 2^(-4(9B+1)).
The resulting prior is on majority-vote hypotheses, independent of the
sample once the original prior is fixed. The seed size is unchanged.
This is a mathematical corollary of the preceding results and elementary
product KL/majority facts, not an additional Lean declaration here.

## 4. Finite obstruction: uniform-subset tail tests are not enough

There are nine coordinates. Take fourteen error sets: singleton sets on
coordinates 0,1,2,3 and every pair of coordinates from 4,5,6,7,8. Each
candidate predicts positive everywhere except on its error set. Add the
all-positive row to the ambient class (not to the candidate pool); the
class has VC dimension at most 2 since all error sets have size <=2.

For any nonempty uniform subset T, there is a candidate with at most
|T|/8 errors:
- If |T|<8, at least one of the four singleton coordinates is absent
  or at least two of the five pair coordinates are absent. Thus a row
  has no errors on T.
- If |T|>=8, any singleton row has at most one error on T.

Now weight the first four coordinates by 65/500 each and the last five
by 48/500 each. Every singleton error has weight 65/500>1/8, and every
pair error has weight 96/500>1/8. The weighted high-accuracy tail is empty,
regardless of how prior mass is assigned to the fourteen candidates.

In particular, a uniform prior passes every uniform-subset tail test
with mass at least 1/14, yet fails the arbitrary-weight test with mass
zero. This is not a counterexample to the general compression conjecture,
nor does it invalidate the older weaker uniform-subset compression
interfaces: only the replacement of this specific weighted tail test by
same-threshold uniform-subset tests is refuted.

[Lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionWeightedTailGap.lean)
and the [independent integer certificate](../audit/SC06/certificates/weighted-tail-gap.json)
verify the 512 uniform subsets and the empty weighted tail.

## 5. Next target

The weighted-tail form removes the need to construct a globally correct
posterior directly: it suffices to build one fixed seed-dependent prior
assigning adequate mass to good rows for *each* weighted sample. The
measure must not change with the weighting; allowing seed re-selection
per weighting would not yield a single compressed key by this argument.
The finite obstruction explains why a mere uniform-subset search is
insufficient to certify it.

A stronger next attack is to look for VC-dependent priors under which
the minimum weighted tail probability is at least exp(-O(d)) after
retaining O(d) points, or first achieve both budgets o(d^2). The present
results supply the conversion and the reverse structural test, but do
not yet build the universally adequate prior.
