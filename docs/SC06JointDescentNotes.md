# SC06: joint slice descent and finite weighted-tail tests

Status (2026-12-25): the general finite-multiset transfer and the generic
slice/descent and witness-cover interfaces are Lean theorems; the general
parametric obstruction below is a paper proof, with independent finite
regressions. Neither the linear sample compression conjecture nor a universal
subquadratic compression bound follows from these results.

## 1. Finite weighted-tail transfer

Fix a finite candidate pool C, fixed normalized prior p, labeled sample S,
and nonnegative sample weights w summing to one. For integer B >= 0,
suppose every multiset T of length 48(B+1) drawn from S has prior mass
at least 2^(-B) on candidates making at most |T|/16 errors. Then the
weighted error <= 1/8 tail has mass at least 2^(-(B+1)). No VC assumption,
and repetitions in T are essential. In particular this gives the existing
weighted prior oracle with one extra bit, using one fixed prior for all
tests. The exact same shared-seed quantifier is needed: separate priors
for different T do not suffice.

Proof: take independent w-draws. For a candidate with weighted error
e>1/8 let N be the number of errors. Then E[2^(-N)] =
(1-e/2)^n <= (15/16)^n. On empirical error <=1/16, 2^(-N) >=
2^(-n/16). Markov bounds its probability by
2^(n/16)(15/16)^n <= 2^(-(B+1)) for n=48(B+1).
Average the empirical-good prior mass over the tuple and split rows by
weighted error <=1/8. The good rows contribute at most their original
prior mass; all bad rows contribute at most 2^(-(B+1)).
The difference gives the assertion.

Lean: [SampleCompressionMultisetTransfer.lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionMultisetTransfer.lean)
(`multiset_moment`, `multiset_bad_row_bound`, `finite_multiset_tail_transfer`,
`empirical_prior_tail_to_weighted`).

A tighter paper constant follows by tilting at z=7/15:
Pr[N<=n/16] <= z^(-n/16)(14/15)^n. The exact integer inequality
2^544*7^495 <= 15^495 gives n=33(B+1). The optimum leading constant for
this general test transfer is log(2)/D(1/16||1/8) = approximately 32.45205,
where D is binary relative entropy. For the matching asymptotic obstruction,
take uniform priors on fixed-cardinality error supports of density p>1/8
over a very large finite domain. For any c below this constant, choose
p>1/8 and q<1/16 close enough that c D(q||p)<log(2). For a multiset of
length <= n=floor(cB) with t distinct coordinates and multiplicities l_i,
independent Bernoulli(q) errors have weighted count X of mean q|T|,
so Pr[X<=|T|/16]>=1-16q. The unweighted distinct error count Z has
variance <=n/4, hence simultaneously Z>=qt-eta*n with probability
bounded below for large n. The log likelihood ratio of Bernoulli(p)
to Bernoulli(q) on that event is at least
-n[D(q||p)+eta*log(p(1-q)/(q(1-p)))]. Choose eta sufficiently small
that c times this exponent coefficient is below log(2). Sampling
without replacement from a fixed-cardinality prior changes every
t-coordinate pattern probability by a factor bounded below by 1/2
when min(pN,(1-p)N)>=2n^2. This follows by dividing the falling
factorial probabilities by the independent Bernoulli(p) probabilities.
Consequently every multiset of length <=n passes with mass >=2^-B
for sufficiently large B, while uniform real sample weights have empty
good tail. This is a lower bound on test length, NOT compression size.
These optimizations and asymptotic argument are paper-only.

For the existing nine-coordinate gap, the shortest empty-tail multiset
is uniquely (2,2,2,2,1,1,1,1,1), of length 13. Each candidate error row
contains exactly two copies. Strict tail failure requires length >=13:
for lengths below 8, each singleton and every pair must be hit, which
costs >=4+4; for lengths 8..13, all singletons require >=2 copies and every
pair among the last five requires >=2, forcing >=5 copies in the last five.
At equality all five counts equal one (sum the five cycle pair constraints).
Lean: [SampleCompressionMultisetGap.lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionMultisetGap.lean).
Independent enumeration checks all 497,419 nonempty count vectors through length 13.

## 2. Slice decoder and joint block descent

Let Z be a current concept class and S a finite sample domain, labeled by
a realizer a. Let r be its restricted VC rank. For a shattered r-block U,
the correct-label slice at a point y is good if it still shatters U.
Both label slices cannot shatter U on S: that would shatter U+y. Thus the
canonical unique-slice decoder (fixed default if neither slice shatters)
is correct at every good point. The decoder depends on Z and U, not on
the labels of unretained sample points.

The binary bad-incidence matrix gives a minimax alternative: either there
is a block law with bad probability <=1/4 at each point, hence weak
accuracy, or there is a sample weighting making every maximal block's
bad set have weight >1/4. A transversal of those singleton-bad sets
strictly decreases rank. The latter condition is sufficient, not necessary.

The exact joint certificate is weaker. For every maximal block U, find
a pattern b on U such that every witness in Z for b disagrees with at
least one retained label in F. Then the version space conditioned on F
fails to shatter U, so its restricted rank is <= r-1. The converse
holds blockwise: failing to shatter U is exactly such a witness cover.
Lean: [SampleCompressionSliceDescent.lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionSliceDescent.lean).

## 3. General obstruction: single-point transversals unbounded, joint cost r-1

Let r=s+2 >=3. Take n>=2s+2 private points T, k=floor(n/2), and assume
n-k>=s+1. For each k-element subset A of T, make a disjoint base block
U_A of r points. Include the zero target; for every A include all
nonzero, non-all-one base patterns on U_A with zero private bits and zero
on other blocks. For the all-one base pattern include a row for each
s-subset J of T minus A, with private bits zero exactly on J and one on
the other private points, zero on other base blocks.

The rank is exactly r: each U_A is shattered. A shattered set cannot
contain base points from distinct blocks (never both one). If it
contains two base points plus a private point, the pattern base 01 with
private one is missing. Among private points no s+2-set is shattered:
the pattern exactly one positive requires s+1 zeros in a nonempty row,
but every nonzero-private row has exactly s zeros. Thus a shattered
set has at most r points, and maximal blocks are pure base blocks or
one base point plus s+1 private points.

For each pure U_A, its singleton-bad set is exactly A union U_A.
For a mixed maximal block, every private point is bad: inside the block
this is immediate, while outside the block a pattern consisting of
base one, exactly one positive private bit and s zero private bits
forces all other private bits to one. Uniform private weights therefore
give every maximal block bad mass at least k/n>1/4. This rules out the
bad-incidence weak law even though the actual decoder may have fewer
errors (especially when its default agrees with the target).

Any transversal of all these singleton-bad sets must hit every A union
U_A. If it uses t<=n-k private points, at least binom(n-t,k) untouched
A require separate base points. Thus total size is at least
t+binom(n-t,k)>=n-k+1. For larger t the same lower bound is immediate.
It is attained by any n-k+1 private points. In particular for r=3 the
singleton transversal minimum is unbounded in n.

But the exact joint rank-drop cost is s+1=r-1. Conditioning on s+1
private zero labels eliminates all full-pattern rows, leaving every
base block missing the all-one pattern, all private bits zero, and
rank exactly r-1. Conversely take a retained set F of size <=s and t
private points. There are binom(n-t,k)>=n-t-k+1>=s-t+2 base blocks
with A disjoint from those private points. At most s-t base points
were retained, so one such block has no retained base point. Every
non-all-one pattern there still has a witness; its all-one pattern
has a witness whose s-zero private set J contains the t retained
private points and lies outside A. Hence that block remains shattered.

This proves that replacing singleton transversals by joint certificates
is necessary, but even joint one-rank descent can cost linear in rank
on the negative side of this particular minimax alternative. It does
NOT prove that every sequence of descents costs quadratic, nor exclude
other weak decoders, simultaneous descents, or subquadratic compression.
In particular the all-zero target can be easy for a default decoder.

Solver-free [finite regression](../experiments/slice_multiset_certificate.py)
checks r=3 at n=4,5,6, VC upper by exhaustive 4-sets, all maximal
blocks and singleton slices, and every two-private-point joint drop.
See [stored certificate](../audit/SC06/certificates/slice-multiset-certificate.json).
The VC4 instance has 86 coordinates and 341 rows; every one of 3,742 seeds of size <=2 leaves a pure block shattered, and three private points drop rank. The general rank-r construction is a paper proof, not a Lean-verified
parametric construction.

## 4. Next bottleneck

To improve the quadratic bound, avoid a proof which pays O(r) for
each unit decrease of r independently. Search for a joint certificate
that kills many ranks at once, or fixes a shared decoder prior that
already meets the tail criterion in Section 1. For exact finite
experiments, the joint condition is a Boolean formula: for every
maximal U, OR over patterns b, AND over witnesses of b, OR over retained
points at which that witness disagrees. Cardinality bounds can be
checked by SAT or direct exhaustive search. This is not a proof of
a universal low-cost joint certificate.

Related source: Artem Chernikov,
[Proper sample compression schemes for VC classes, v2](https://arxiv.org/abs/2611.40502v2),
in particular the shattering-slice decoder and dimensional descent
of Section 3. The proper exponential bound is distinct from the
ordinary quadratic upper bound previously verified in this project.
