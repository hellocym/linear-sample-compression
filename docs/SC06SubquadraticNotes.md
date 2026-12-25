# SC06-S: subquadratic terminal budgets and common-price obstruction

Date: 2026-12-25. The target is a domain-independent o(d^2) compression
bound, with O(d^2/log d) as a concrete intermediate goal. No unconditional
subquadratic bound is proved in this round.

## 1. Locate both quadratic bottlenecks in Li's proof

Qiaoshu Li, [Quadratic sample compression for binary VC classes](https://doi.org/10.5281/zenodo.25236907)
(v1.0.0, 15 December 2026), uses shortening of entropy witnesses and a final
representative-row alternative. The original proof is kernel-replayed in the
project's [SC04 audit](../audit/SC04-pinned/SC04ReplayProvenance.md).

Write L=log(e^2 d). At scale R, shortening costs O(d^2/R^0.1) positions.
The geometric sum is dominated by the last constant-size scales, so the
preterminal set can already have quadratic size. A logarithmic saving in a
large-R stage alone does not improve the total.

The terminal alternative (Li's terminal.tex, lemma tm:step) has a movement
parameter D. A successful menu costs O(D log^2 D) positions; otherwise the gain
is Omega(log D) entropy, the test costs O(D log D) positions, and every error
increases by at most 1/D. The original final state gives cap O(d) but error
room only O(1/log d). Thus roughly d/log d tests with D=Theta(d) give total
cost O(d^2). Both the preterminal and terminal costs must be improved.

## 2. A precise conditional improvement

If an initial seed P of size O(d^2/log d) could provide an entropy-capacity
state with cap O(d) and a fixed positive error room (remaining below the
terminal lemma's accuracy threshold), choose D of order d/log d and perform
J of order d/log d tests. The cumulative movement J/D fits the constant
room with appropriate absolute constants, the cumulative entropy gain
exceeds the cap, and the test positions cost O(d^2/log d); the final menu
cost O(d log d) is smaller.

This uses the original parameterized stopping lemma, not a new terminal
alternative. The core new premise is availability of the fixed-slack state
at subquadratic seed cost and with sufficient capacity length.

For exact arithmetic let l be of order log d with l^2<=d, N=d/l+1 (integer
division), J=A^2 N and D=A J for a positive constant integer A. Then

    J/D = 1/A,
    J*l/A > A*d,
    J*(A*D*l)+A*D*l*l <= (2*A^6+A^4)*d*(d/l+1).

The terminal constants can be absorbed in A and log D is comparable to l
asymptotically. The Lean theorem checks these scalar inequalities without
assuming the missing capacity state. Also, for the SC06 prior interface,
seed r<=A*d*(d/l+1) and KL bits B<=A*d*l imply ordinary compression at most
105*A*d*(d/l+1)+3, provided l^2<=d. Neither input budget is asserted universally.

Lean: [SubquadraticBudget](../proofs/SC06-seed-research/05-prior-law/SampleCompressionSubquadraticBudget.lean),
constant_slack_terminal_budget, compressible_of_subquadratic_prior.

## 3. Directly increasing error room fails

One explicit class has an all-zero row plus the product of d one-hot
blocks of n coordinates, gated by an additional bit which is one exactly on
the nonzero branch. VC is at most d for d>=1: a shattered set cannot include
the gate with a block coordinate, and no block contributes more than one point.

For any row law p, let s be its total mass on the active branch.
The error at the gate relative to the all-zero target is s.
The entropy is at most h(s)+s*d*log n <= 2+s*d*log n.
The upper bound follows from the finite entropy bound log(n^d) on the
normalized active branch; a mixture of the zero row and the uniform active
branch has entropy exactly h(s)+s*d*log n. Its error at each other coordinate
is at most s. The full row trace is injective, and all projected trace
entropies are bounded by the full row entropy by entropy data processing.

Taking n=d and s<=1/log d gives cap <=d+2 for every projected table.
At fixed slack 1/64 the same class permits entropy at least d*log d/64.
Therefore the low-slack capacity statement cannot simply be reused with a
larger error room. This example is not a compression obstruction: fixing the
gate's old trace to zero forces the point mass and eliminates the reservoir.

Lean: [EntropySlackObstruction](../proofs/SC06-seed-research/05-prior-law/SampleCompressionEntropySlackObstruction.lean),
switched_slack_gap, switch_gate_fixed_entropy_zero, switchClass_vc,
switchRow_injective. The standard entropy data-processing step is also
verified in Li's pinned MenuSeed.entropy_push.

## 4. A conditional common-price workaround

Suppose that for every relevant subsequent table U its conditional entropy
under any law p preserving the old trace is bounded by

    H_U(p) <= E + E_p[c] - E_q[c],

where q is the old law and a **single** nonnegative price vector price(x)
defines c(h)=sum_x price(x)*error_h(x). Suppose we can approximate this cost
uniformly on rows by a sparse price cost c' to error eta:

    |c(h)-c'(h)|<=eta for all h.

If p and q agree on the marginal predictions at each support coordinate of
the sparse price, E_p[c']=E_q[c']. The original entropy is then at most
E+2*eta, independent of the size of the new error room. Additional conditioning
cannot increase conditional trace entropy.

When total price weight is O(d log d), the standard finite VC
uniform-convergence bound for sampling columns supplies a rowwise cost
approximation to eta=O(d) using O(d log^2 d) observations (normalized
accuracy of order 1/log d). Thus a genuinely common price of bounded total
weight would solve the terminal error-room problem at low cost, subject to
the remaining preterminal seed premise. This particular sampling estimate is
a mathematical application of uniform convergence; the Lean transfer lemma
takes the rowwise approximation as its explicit premise.

Lean: [CommonPrice](../proofs/SC06-seed-research/05-prior-law/SampleCompressionCommonPrice.lean),
approximate_price_transfer, sparse_price_mean_eq, common_price_cap_transfer.

## 5. A many-branch obstruction to deriving common prices from local entropy caps

The common-price hypothesis cannot be deduced from a small-slack capacity
condition alone. Here is a stronger separate construction.

Choose d sufficiently large, n=d, k=2^(d-1), and a branch count m which can
be arbitrarily large. The domain has two kinds of columns:
- Gates: one column for every subset of at most k branch indices.
- Features: for each branch b, d blocks with n locations each.

The all-zero row is present. A nonzero row selects one branch b and one
location in each of its d feature blocks. It is positive exactly on gates
containing b and on its d chosen local features.

**VC bound.** A gate-only shattered set has size <=d: if t gates shatter,
a fixed one of them must contain at least 2^(t-1) distinct branch indices,
since those positive traces differ on the other t-1 gates. Its size is <=k,
so t<=d. If a shattered set contains a feature, a positive value on that
feature fixes its branch; it then cannot independently shatter a gate.
All feature coordinates must be in the same branch and at most one per
block, since all-positive must be realizable. Thus VC<=d. VC=d holds when
m>0,n>=2 by choosing one coordinate per block in one branch.

**Small-slack cap at the zero law.** Fix a table U of size at most M=d^2,
and assume M<=k. Every probability law with error <=delta at all columns
has mass <=delta on every subset of at most k branches, because each such
subset is a gate. Its gate trace has at most 1+kM possible values (only
branches in the union of selected gates can have nonzero trace). Its
feature trace is zero outside the at most M touched branches, whose mass
is <=delta. Within those branches there are at most M*n^d possible feature
traces. By entropy subadditivity and the same mixture bound as in section 3,

    H(trace U) <= log(1+kM)+2+delta*log(1+M*n^d).

For delta=1/log d this is O(d), uniformly in m and U. This is the small-slack
cap with empty old key and point-mass zero law.

**Common price lower bound.** Under the uniform product law in a fixed
branch b, the trace on its complete d*n feature columns has entropy d*log n.
A common price inequality valid for every law and table at the zero law,
even in the weaker uncentered form H_U(p)<=E+E_p[c], must give each branch
expected price charge >=d*log n-E. Each gate charges at most k branches;
each feature has expected charge 1/n for its own branch only. Summing over
branches gives

    m*(d*log n-E) <= k*sum_x price(x).

For E=O(d), n=d, m arbitrary, the common price mass is unbounded as a
function of d alone. This also refutes the stronger centered-price form.
There is no contradiction with the existence of separate dual prices for
each U.

**Fixed point-mass key obstruction.** If a retained key P has fewer than
m/k positions, the union of their branch supports has size at most k|P|<m.
An untouched branch agrees with the zero law on every position of P.
Mixing its uniform product law with the zero row at any fixed positive
weight delta preserves the entire zero old trace while generating entropy
at least delta*d*log n on its internal features (which are outside P).
All errors are <=delta. Therefore no bounded-size extension relying on
the *unchanged point-mass old trace* can guarantee fixed-slack linear
entropy capacity for this family as m grows.

These are obstructions to two specific proof premises, not to an adaptive
change of the old law and not to ordinary compression itself. Indeed a
positive sample column identifies at most k branches. Keep it and the
at most d positive feature points. A decoder can try each branch indicated
by a retained point and all-zero as a fallback; the correct branch predicts
every gate exactly and the positive feature points determine all feature
labels in the sample. This gives a one-key adaptive pool and O(d)
ordinary compression of at most 30d despite the entropy/price obstructions.

Lean: [MultiGateObstruction](../proofs/SC06-seed-research/05-prior-law/SampleCompressionMultiGateObstruction.lean).
The combinatorial VC bound, untouched-branch result, summed common-price
lower bound and direct small-seed compression are formalized there.
The gate/feature entropy subadditivity argument above is the mathematical
component of the counterexample; it is not claimed as a new Lean declaration.

For the price-only LP with unit required charge per branch, the bound m/k is actually tight: give every k-subset gate weight 1/binom(m-1,k-1), and every branch dual weight 1/k. The [exact rational checker](../experiments/common_price_certificate.py) independently verifies four finite examples: m/k=2,4,8,15/4. The certificate is [common-price-multigate.json](../audit/SC06/certificates/common-price-multigate.json). This does not itself assert an entropy lower bound.

## 6. Next direction

Retire the attempt to infer a bounded common price from the bare capacity
predicate, or to force the fixed-slack state while retaining a zero old law.
Instead investigate an **adaptive law-or-decoder alternative**: either
construct a genuinely new old trace law that localizes the entropy reservoir,
or obtain a short weak candidate menu from its diffuse structure. The
multi-gate counterexample illustrates why a price-only argument misses
already-compressible classes. The conditional subquadratic budget gives
a concrete benchmark for a successful replacement. The original linear
and the weaker universal subquadratic conjectures remain open.
