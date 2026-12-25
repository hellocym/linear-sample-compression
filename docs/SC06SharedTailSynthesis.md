# SC06: exact shared-prior synthesis and proper seed capacity

Status (2026-12-26 China time): exact weighted-tail tests for samples of
size at most nine, fixed-key rational prior synthesis, and an explicit
proper-candidate seed/bit tradeoff. The general linear and universal
subquadratic sample compression conjectures are still open.

## 1. Exact finite tests at threshold 1/8

For a labeled sample with coordinate set S of size m, let E_g be the
error subset of a candidate g. A prior p has a required tail mass tau
if for every probability weight w on S,

    p{g: sum_(x in E_g) w(x) <= 1/8} >= tau.

The prior is fixed before choosing w. Assume E_g is a subset of S,
as is the case for sample deviations.

- For 1 <= m <= 7, the condition is exactly prior mass >= tau on
  zero-error candidates. Uniform w makes every nonempty error set bad.
  For m=0 there is no normalized weighting; the exact-fit event is the
  whole probability space and the condition is trivial.
- For m=8, it is exactly the 8 linear conditions
  p{g:E_g subset {x}} >= tau, for each x in S.
  Every w has a point of weight <=1/8, so one of these events is
  contained in the good weighted event. Conversely give x weight zero
  and the other seven weight 1/7; exactly this event is good.
- For m=9, it is exactly the 36+84=120 linear conditions
  p{g:E_g subset T} >= tau for all pairs T, and
  p{g:E_g subset T and |E_g|<=1} >= tau for all triples T.
  To see sufficiency, let L be the coordinates of weight <=1/8 and H
  their complement. There are at least two low coordinates: eight high
  coordinates would have weight >1. If there are exactly two low
  coordinates, the other seven are high, so their total low mass is
  <1/8. Every error set contained in that pair is good. Otherwise choose
  any three low coordinates and every empty/singleton error subset of
  them is good. Necessity is constructive: give a pair weight zero and
  the rest 1/7, or give the three designated low coordinates 3/39 each
  and the other six 5/39 each. Each such rational weighting realizes
  exactly its specified event.

This retains the same threshold and prior mass, in contrast to the
arbitrary-size approximate multiset transfer in
[SC06JointDescentNotes.md](SC06JointDescentNotes.md).
The eight- and nine-point necessary/sufficient conditions are formalized
in [SampleCompressionExactTailTests.lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExactTailTests.lean).
They hold for arbitrary candidate pools, including improper ones.

## 2. Shared prior solver and exact finite certificates

[shared_tail_oracle.py](../experiments/shared_tail_oracle.py) uses one
rational vector p_K per labeled retained key K. For every realizable
partial sample S, it requires a single allowed K subset S, size <=r,
such that all the exact weighted-tail event constraints on p_K hold.
It is a disjunction of rational linear constraints, not independent
optimization of a prior for each S or each weight. The certificate
verifier independently enumerates all ternary partial samples and the
full rational test family, and checks priors with Python Fraction.
The algorithm is exact only up to nine sample coordinates; no claim
of universal feasibility is made.

Results (all proper candidates):

| Class | seed budget | bit budget | result |
|---|---:|---:|---|
| One-hot-plus-zero, 8 coordinates, VC1 | 0 | 3 | SAT; 1,280 partial samples |
| Same class, exact-fit rather than tail | 0 | 3 | impossible by counting 9 full rows |
| Nine-coordinate weighted-gap class, VC2 | 1 | 1 | SAT; 4,016 partial samples |
| Same class, prior supported in key version space | 1 | 1 | SAT; 4,016 partial samples |
| Same version restriction | 1 | 2 | SAT; 4,016 partial samples |
| Nine-coordinate gap class | 1 | 0 | impossible for proper candidates |

The gap class's one-bit result also has an exact-fit solution; the
weighted gap refutes a bad nominated pool/test relaxation rather than
the existence of a shared prior. The one-hot result is a genuine
separation: a uniform fixed prior on the eight singleton supports
(excluding the zero row) works for arbitrary weighted realizable
partial samples without any retained seed, whereas a fixed exact-fit
prior over the nine full rows needs at least four integer bits.
For a one-hot target choose its fitting row. For the all-zero target,
the weighted error masses of the eight one-hot rows sum to one, so one
is <=1/8. This is proved in
[SampleCompressionEightHotPrior.lean](../proofs/SC06-seed-research/05-prior-law/SampleCompressionEightHotPrior.lean).

For zero bits, prior mass one in *every* weighted good event implies
every positive-mass candidate fits S: weight a single mistaken point
with probability one. Therefore selecting one support candidate per
key yields a proper exact decoder. Conversely proper exact decoding
gives point-mass priors. The nine-coordinate lower bound has an
independently checked [42-node refutation DAG](../audit/SC06/certificates/shared-tail-gap9-r1-B0-unsat.json),
from a seven-sample conflict core. All seven samples label both points
of a pair positive, among five designated coordinates; they are seven
different pair rows, and their available union of keys comprises the
empty key and five positive singletons: six keys for seven targets.
This Hall obstruction is already a solver-free proof. The code
[shared_tail_zero_unsat.py](../experiments/shared_tail_zero_unsat.py)
verifies every branch of the refutation independently, not just
a solver's UNSAT status.

## 3. A general proper-candidate seed/bit lower bound

A shared prior for each key can give mass at least 2^-B to at most
2^B mutually distinct isolated targets. More generally, for any
collection of targets and their union of eligible keys, if each target
has an eligible key whose fixed prior places mass >=2^-B on that
target, the number of targets is at most 2^B times the number of
keys. The Lean capacity theorem actually only needs nonnegative
weights with total <=1 on the nominated targets, so other candidates
outside them are allowed.

Take the class H of all positive supports of size <=d on n points.
It has VC dimension d for n>=d. For each d-subset A, use the sample
labeling the coordinates of A positive. Its only fitting proper
candidate is the support A itself. In addition, the tail condition for
all weights on this positive sample need not imply exact fitting for
large d. **For d<=7**, uniform weights force exactly that candidate in
the <=1/8 tail, so the capacity bound is

    choose(n,d) <= 2^B * sum_(i=0)^r choose(n,i).

For general d, the same formula is a necessary bound if the interface
requires prior mass >=2^-B on exact fitting proper candidates; it is
not asserted for the weaker 1/8 weighted-tail condition when d>=8.
The total possible positive seeds is the displayed sum, independent
of how the assignment was chosen. The generic capacity inequality and
sparse-support and positive-pair specializations are Lean checked.

For the full weighted-tail interface, one can nevertheless obtain an
all-d lower bound by choosing the weights **after fixing the selected
key**, as the universal weight quantifier permits. Fix n>=d>r.
For each d-subset A use its positive sample, and assign one qualifying
key K subset A with |K|=l<=r. Give the d-l points of A minus K equal
weight, and zero weight to K. A proper support g of size <=d is good
only if it contains at least ceil(7(d-l)/8) of those residual points.
Write e_l=floor((d-l)/8). For any fixed K and g the count of residual
(d-l)-subsets that can pass is at most

    C_l = sum_(j=0)^e_l choose(d,d-l-j) * choose(n,j).

Indeed choose the d-l-j included points from g (at most d points),
and the j missing points arbitrarily from the domain; allowing
overcounting only enlarges the bound. A fixed K can therefore serve
at most 2^B C_l targets: sum the good prior mass >=2^-B over assigned
targets, exchange target and candidate sums, and bound the number
served per candidate by C_l. Summing over all positive keys of size
l<=r gives the rigorous inequality

    choose(n,d) <= 2^B * sum_(l=0)^r choose(n,l) C_l.

The abstract event-capacity inequality with key-dependent overlap
bounds is formalized in the same Lean file. The combinatorial
specialization above is a paper proof. For fixed d,r<d, the right
polynomial in n has degree at most r+floor((d-r)/8), because
l+floor((d-l)/8) is nondecreasing in l. Hence even for the weaker
weighted tail with arbitrary d,

    B >= ceil(7(d-r)/8) log2 n - O_d(1).

Thus **any domain-independent bit bound for proper shared priors
on all d-sparse classes requires at least d retained points**.
This is sharp as a seed-count obstruction: retaining the at most d
positive examples gives an exact proper decoder, zero auxiliary
bits. For d=2 the simpler exact-fit inequality
choose(n,2)<=2^B(n+1) directly yields the nine-coordinate zero-bit
impossibility from ten pair targets on five coordinates.

Scope: this is a limitation of proper candidate pools. Improper
candidates can fit many d-positive samples simultaneously, so this
does not give a bound on improper sample compression. It does not
rule out r=O(d), B=O(d), or any universal subquadratic bound.
The result is a strict structural target for the current proper
prior route: seek r>=d and B=O(d), not a seedless shortcut.

### Direct KL weak-prior bound (no tail conversion)

The same sparse family gives a direct lower bound for the project's
proper KL weak-posterior interface, even without assuming the strict
weighted-tail event. For assigned target A and key K of size l,
write m=d-l. Any weak posterior q_A with pointwise accuracy >=3/4
has E_q[|g intersect (A minus K)|]>=3m/4. The finite variational
log-sum inequality already verified in the project gives, with
lambda=log n (n>=2),

    E_p[n^|g intersect (A minus K)|] >= 2^-B * n^(3m/4)

whenever KL(q_A||p_K)<=B log 2. For a fixed proper row g, sum its
moment over all targets A containing K. Group by j=|g intersect
(A minus K)|. The number with given j is at most
choose(d,j) choose(n,m-j); multiplying by n^j and summing gives
at most 2^d n^m. The nonnegative moment-capacity theorem (Lean)
now applies with score zero off eligible targets and the above
moment divided by n^(3m/4) on eligible targets. Thus any key K
can serve at most 2^(B+d) n^(m/4) targets, regardless of its prior.
Summing over at most n^l keys of size l<=r yields

    choose(n,d) <= 2^(B+d) (r+1) n^(r+(d-r)/4),
    B >= (3/4)(d-r) log2 n - O_d(1).

This proves the same necessary r>=d for a domain-independent
proper KL weak-prior budget on d-sparse classes, not just for our
weighted-tail sufficient condition. The abstract moment capacity
and variational inequality are Lean-verified; this counting
specialization is a paper proof. It does not restrict arbitrary
improper decoder candidates or resolve linear compression.

## 4. Further exact separation beyond nine coordinates

For an arbitrary fixed sample S and candidate pool, an error-family
F of candidates can simultaneously be strictly bad (>1/8) under
one weight w iff its fractional transversal number is <8, with
infeasibility interpreted as infinity. Define that number as the
minimum sum of nonnegative x_z satisfying sum over each error set
E_g >=1 for g in F. Forward: scale w by the reciprocal of the minimum
weighted error over F; reverse: normalize a feasible x with total <8.
Thus every such family gives the exact prior cut p(F)<=1-2^-B.
This enables lazy prior-independent cuts for larger matrices, and an
LP dual can certify an infeasible nominated pool/assignment rather
than merely one bad proposed prior. These general reductions are
paper-level here; the new solver uses the simpler fully exact
eight/nine-coordinate formulas above.
