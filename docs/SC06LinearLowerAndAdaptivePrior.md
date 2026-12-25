# SC06: linear information lower bound and adaptive KL composition

Date: 2026-12-25. The universal little-o(d) claim is false; O(d) remains
the intended open conjecture, and universal o(d^2) remains an intermediate goal.

## 1. Literal little-o(d) is impossible

Let H be the full Boolean cube on a domain of d points. Then VC(H)=d.
For each one of its 2^d labelings take the entire labeled domain as the
sample. Distinct labelings are incompatible, so a deterministic decoder
forces distinct compression messages. If the retained sample has size
at most k and the side alphabet has 2^b symbols, there are at most

    2^b * sum_{j=0}^k binom(d,j) 2^j

possible messages (binomial coefficients above d are zero).
If k+b=o(d), the logarithm in base 2 of this bound is o(d):
for k<=d/2, the binomial sum is at most
(k+1)*2^(d H_2(k/d)+k), where H_2 is binary entropy.
This contradicts the required 2^d messages.

This elementary obstruction is classical. Floyd and Warmuth's
[1995 paper, Theorem 14](https://mwarmuth.bitbucket.io/pubs/J30.pdf)
gives the d/5 lower bound in the ordinary labeled model. The sharp
asymptotic constant from the valid-message count on the full cube with
no bits is approximately 0.227092, the solution of H_2(c)+c=1. These
constants are not new claims of this repository.

### An explicit integer-only Lean lower bound, with bits

For convenience the formal proof permits even inconsistent candidate
subsets of the 2d labeled pairs. On a full set U of 2d pairs, give any
retained subset K the integer weight 4^(|U|-|K|). The weighted powerset
sum equals 5^(2d). With side bits the total message weight is
2^b*5^(2d). Every emitted message has weight at least 4^(2d-k).
Injectivity therefore yields, for k<=2d,

    2^d * 4^(2d-k) <= 2^b * 5^(2d),
    32^d <= 25^d * 4^(k+b).

Since 32^6 > 25^6*4, the inequality implies d<=6*(k+b) by raising
to the sixth power and comparing powers. If k>2d the conclusion is
immediate. In particular d<=6k for ordinary compression. This bound
is intentionally weaker than the sharp count but covers the fixed
side alphabet and uses only integer arithmetic.

[Lean proof](../proofs/SC06-seed-research/05-prior-law/SampleCompressionLinearLower.lean):
full_cube_weighted_count, full_cube_side_linear_lower,
full_cube_linear_lower, no_universal_sublinear_budget. The last
declaration rules out any budget eventually satisfying 12*f(d)<=d,
which every nonnegative little-o(d) budget would satisfy.

## 2. Weighted local priors: cost of component selection

Let p_i be normalized finite priors (possibly on different pools), and
w_i normalized nonnegative weights. The shared prior on the union of
the pools is the weighted mixture p=sum_i w_i p_i (each prior is zero
outside its own pool). If a component i admits a posterior of KL at
most B bits with the required weak accuracy, and 1<=2^L*w_i, then the
same posterior extended to the union has KL at most B+L against p.
This follows from the pointwise domination p_i<=2^L*p and the existing
prior extension theorem.

This is a variable-weight generalization of the prior-mixture theorem;
it allows nonuniform component costs. Uniform weights give the usual
ceil(log2(number of components)) overhead.

## 3. Adaptive KL candidates with no separate pivot symbol

Fix a baseline and let each disagreement fiber admit a prior seed pool
of seed size r and KL bound B. Keep an observed disagreement z and
the local prior's key K; set U=K union {z}. The decoder uses a uniform
mixture of the baseline prior and both local priors keyed by U or by
U minus z', for every z' in U. Normalize unused local priors using the
earlier normalization theorem. The successful component occurs among
at most 2(r+1)+1 alternatives. Thus if 2(r+1)+1<=2^L,

    PriorSeedPool H (r+1) (B+L).

The local candidate cardinality can be arbitrarily large. Only its
KL bound matters. As before, this does not show that repeated pivots
have a total linear information cost.

More generally, for a KeyedLocalCover with selection budget a and every
local family satisfying PriorSeedPool with seed r and KL B, let U
be the union of the selection and local keys. Mix the normalized
local priors for every pair of subsets of U, giving

    PriorSeedPool H (a+r) (B+2(a+r)),
    ordinary compression <=195(a+r)+90B+3.

This extends the previous exact small-pool composition to genuinely
large or nonuniform local pools.

[Lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionAdaptivePrior.lean):
weighted_normal_prior_mixture, uniform_normal_prior_mixture,
adaptive_fiber_prior_pool, keyed_cover_prior_pool,
compressible_of_keyed_prior_cover.

## 4. A genuinely distributed posterior

A further relaxation removes the requirement that some single component
already be a weak learner for the entire sample. Let q_i be local
posteriors, and choose posterior weights a_i, while the prior weights
remain w_i. Require absolute continuity at both the component and row
levels. The log-sum inequality yields

    KL(sum_i a_i q_i || sum_i w_i p_i)
      <= KL(a || w) + sum_i a_i KL(q_i || p_i).

The left is the marginal KL; the right is the joint index-and-row cost.
The required >=3/4 accuracy can hold only after averaging components,
with none individually weak on the whole sample. For example, four
singleton components which each fail at one distinct sample point
can be mixed uniformly to get 3/4 accuracy everywhere; if the prior
and posterior mixtures coincide, the KL is zero.

The new Lean theorem accepts the averaged correctness condition and the
bound on the joint KL cost as explicit premises, and concludes a
PriorWeakLaw for the marginal mixtures. This avoids selecting a
single component and replaces a worst-case component index cost by
relative entropy of the posterior mixing law.

[Lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionDistributedPrior.lean):
finite_log_sum, mixture_kl_bound, priorWeakLaw_of_distributed_posteriors.

## 5. Next target

Find a sample-dependent family of local candidate priors such that
some seed of size O(d) admits a **distributed** posterior matching all
sample labels in the weak sense with joint KL budget O(d), or first
achieve both budgets o(d^2). The previous obstructions to a fixed
global priority, pure VC dimension drop, ambient closure cover and a
single common entropy price do not refute this more flexible criterion.
No universal seed or KL construction is established here.
