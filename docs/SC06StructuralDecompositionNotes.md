# SC06 structural decomposition: XOR factors and ambient closure covers

Date: 2026-12-25. The unrestricted linear conjecture and a general structural
decomposition theorem remain open. The following are sufficient conditions
and two explicit limitations of candidate decompositions, not a proof for all VC classes.

## 1. Repeated XOR factors: no factor indices needed

For a binary class A with a one-point, no-side-information compression scheme,
let XOR_k(A) consist of the pointwise XOR of k members of A, allowing repetition.
Then XOR_k(A) has an ordinary no-side-information compression scheme of size
at most 15k+3. In particular this applies whenever VC(A) <= 1.

For each realizable sample, choose a decomposition into k factors, induce a
latent labelled sample for each factor, and compress it with A's common decoder D.
Each key is empty or a singleton. In the group Z/2Z, set

    delta_(x,b) = D({(x,b)}) XOR D(empty).

The XOR of all k decoded functions is k mod 2 times D(empty), with delta terms
for singleton keys of odd multiplicity. Equal keys cancel; storing their actual
observed sample points plus the two latent-label mark sets has total mark
cardinality at most k. The two-part-to-ordinary compression result gives
15k+3. This is an existence result: the latent labels need not be observable
by the decoder. The constants are not claimed optimal.

Lean: [XorFactors](../proofs/SC06-seed-research/05-prior-law/SampleCompressionXorFactors.lean),
declarations xor_two_part, xor_repeated_compressible, xor_vc_one_compressible.

## 2. Different factors: fixed Boolean composition

Let H_i have ordinary compression size r_i, i in {1,...,m}, and take any
fixed pointwise Boolean operation on their m labels. If R=sum_i r_i, retain
at most R observed sample points and use two mark sets per factor. The
marks specify its latent label and key membership, hence at most 2mR bits.
SC05 yields ordinary size (9+6m)R+3. This is linear in R when arity m is
fixed, not when m is proportional to the target VC dimension. In particular
two different VC1 factors give bound 45 (R=2, m=2).
The Lean result applies to arbitrary domains and any such Boolean operation.

Lean: [BooleanComposition](../proofs/SC06-seed-research/05-prior-law/SampleCompressionBooleanComposition.lean).

### Same-factor affine obstruction on five coordinates

Let H be the class represented by the integer bit masks

    0,1,3,7,8,9,11,12,13,14,15,23,24,28,30,31.

It has VC dimension exactly 2 (the triple-projection test gives <=2,
and Sauer's bound for VC1 on five coordinates gives at most six rows).
It is not contained in b XOR A XOR A for any fixed b and any VC<=1 class A
on the same five coordinates. Indeed |A|<=6 and |A XOR A|<=1+C(6,2)=16.
If containment held, equality would force |A|=6, b in H, and after translating
A by one of its rows we would have A' containing zero with A' subset H XOR b.
The remaining five distinct rows are a clique: the XOR of every pair belongs to
H XOR b. The independent checker exhausts every five-subset of the fifteen
nonzero rows for each of the sixteen possible shifts, and finds no such clique.
This is an exact finite certificate plus a cardinality argument, not a Lean theorem.

By contrast H is contained in A XOR B with distinct VC1 factors:

    A = {0,4,12,14,30,31}
    B = {0,1,3,7,15,23}.

Thus the distinction between repeated/common and different factors is genuine.
This does not exclude same-factor constructions with more than two factors.

[Obstruction certificate](../audit/SC06/certificates/xor-vc2-same-unsat.json)
and [positive certificate](../audit/SC06/certificates/xor-vc2-distinct-gap.json).
Additional exploratory random maximal-VC2 searches with two different factors:
n=6: 20 SAT / 0 unknown; n=7: 50 SAT / 0 unknown; n=8: 12 SAT / 18 unknown.
No UNSAT was observed; timeouts are not evidence of noncontainment.
Only the selected successful models for each n are persisted and independently
verified; these experiments do not establish a universal factorization.

## 3. Meet closure: exact d-point compression

A conjunction-closed binary class of VC dimension at most d has ordinary
compression size d, with no side information. Given a realizable sample,
take its positive set P. Choose a minimum K subset P such that matching
positive labels on K forces positivity on P for every hypothesis. Every
point of K has an indispensability witness positive on K minus that point
and negative at the point. Combining the witnesses by conjunction realizes
every trace on K, so K is shattered and |K|<=d. Decode using the conjunction
of all hypotheses positive on K (as a pointwise universal predicate).
The target hypothesis is among them and prevents a false positive on any
sampled negative point. This decoder is allowed to be improper.

The same bound holds after a fixed coordinatewise label flip (signed meet).
As a consequence, a class contained in a union of m ambient signed-meet-closed
classes of VC <= r admits a prior seed pool of seed size r and KL bound
ceil(log2 m). Thus if r=O(d) and m<=2^O(d), the earlier prior theorem gives
the conjectured linear compression for that class. The ambient superclasses
need not be contained in the original class.

Lean: [MeetCover](../proofs/SC06-seed-research/05-prior-law/SampleCompressionMeetCover.lean),
declarations meetClosed_compressible, signedMeetClosed_compressible,
prior_of_ambient_signedMeet_cover.

## 4. Strict subclass covers fail even in VC1

For d blocks of n>=2 coordinates, take the class of rows selecting exactly
one positive location per block, so there are n^d rows and VC dimension d.
In any signed-meet-closed subclass, the vector of signs at the d selected
locations is injective: if two rows choose different locations in a block
but both have the same sign there, their signed meet has zero or at least
two positives in that block. Consequently each strict piece has <=2^d rows
and any strict cover of m such pieces obeys n^d<=m*2^d.
No bound depending only on d can hold for strict covers, even at d=1.
This does not obstruct ambient covers: the entire class is contained in
the meet-closed d-sparse class and has a zero-KL seed pool of size d.

Lean: [StrictMeetObstruction](../proofs/SC06-seed-research/05-prior-law/SampleCompressionStrictMeetObstruction.lean),
declarations oneHot_vc, oneHot_shatters, strict_oneHot_cover_lower,
strict_cover_unbounded_vc_one, oneHot_ambient_zero_prior.

## 5. Next target (historical; first route refuted)

**Update:** the universal ambient-cover direction in item 1 has since been disproved. See [the follow-up obstruction and adaptive-fiber repair](SC06AmbientCoverObstruction.md).

1. Seek a general ambient cover with at most 2^(Cd) signed-meet-closed classes,
   each of VC <= C'd, or give a genuine obstruction to that relaxed cover.
   The strict subclass obstruction cannot settle this.
2. Test and attempt to prove the different-factor VC2 decomposition on
   arbitrary domains; if true, find a representation for general d whose
   latent factor label information costs O(d), rather than the fixed-arity
   construction's O(mR). Neither hypothesis is established.
3. Use the two independent structural mechanisms as a source of explicit
   candidate priors/decoders and continue searching for universally bounded
   seed and KL budgets. The original unrestricted conjecture remains open.
