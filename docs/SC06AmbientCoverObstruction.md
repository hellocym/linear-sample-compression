# SC06: ambient signed-meet covers are not a universal linear route

Date: 2026-12-25. This note settles a **proposed sufficient structural route in the negative**.
It is not a counterexample to the linear sample compression conjecture.

## 1. Statement

Let n,k be positive integers. The domain X consists of all subsets of [n] of
size at most k. For each i in [n], define h_i(A)=1 exactly when i belongs to A.
Write H(n,k)={h_i : i in [n]}.

- If k<2^d, then VC(H(n,k)) <= d.
- If a signed-meet-closed class G of VC at most r<k contains h_i for i in S,
  then |S| <= k(k+1). No assumption G subset H is made.
- Consequently if H(n,k) is covered by m ambient classes G_j of VC <= r<k,
  each with its own arbitrary coordinatewise signs, then

      n <= m*k*(k+1).

Take k=2^d-1. The original VC bound is d, yet any cover of bounded size
must permit dimension at least k on some piece, as soon as n exceeds
the displayed threshold. For any proposed linear dimension factor C,
one can choose d with C*d<2^d-1, and then for every proposed M choose
n>M*k*(k+1). No cover by at most M signed-meet-closed ambient classes of
dimension <= C*d is possible. In particular, even 2^(O(d)) pieces do not
repair the linear signed-meet embedding route.

## 2. Primal VC bound

If t>=1 coordinates are shattered, fix one of them, A. The 2^(t-1) patterns
on the remaining coordinates extend to distinct full traces positive at A.
Each such trace is represented by an index i in A; distinct traces require
distinct row indices. Thus 2^(t-1)<=|A|<=k. If k<2^d, then t<=d.

For n>=2^d and k>=2^d-1 the bound d is attained: inject all Boolean patterns
on d coordinates into the n rows. For each coordinate j form the set of rows
whose pattern has bit j equal to 1. It omits the all-zero pattern and hence
has at most 2^d-1 members. These d columns reproduce all traces and are distinct.

## 3. Hereditary star obstruction

Use the convention that the preferred (top) label for a coordinate A is
1 minus b(A): if b(A)=0 the signed meet is AND at A, while if b(A)=1 it
is OR at A. For any signed-meet-closed class, a preferred-label center and
one single-defect spoke per coordinate force shattering of the star
coordinates by combining the desired spokes using the signed meet. The
center provides the empty combination. This is the signed version of the
standard centered-star characterization of meet closure.

Suppose S has at least k(k+1)+1 distinct row indices. Pick k disjoint groups
B_i of k+1 indices from S, and a spare index z outside all groups. Consider the
k-subsets C(i,j)=B_i minus {j}, one for every j in B_i.

Case I. Some group B_i has all its co-singleton columns oriented with preferred
label 1. Choose one index c in that group as center and the other k indices
as satellites. Use the k columns B_i minus {j} for the satellites j.
The row h_c is positive at each such column; row h_j is negative at precisely
its own column and positive at the other k-1. This is a k-star.

Case II. Every group has a co-singleton column with preferred label 0.
Choose one such column C_i from each group and one satellite j_i in C_i
(which exists since k>0). The columns C_i are pairwise disjoint. Row h_z is
zero on every C_i; row h_(j_i) is one on exactly its own C_i, and zero on
all the other columns. This is again a k-star in the appropriate signs.

Thus the same row subset, regardless of signs chosen by G, forces k shattered
coordinates. If VC(G)<k this is impossible. Each cover piece contains at most
k(k+1) original rows; counting a cover of all n indices proves the bound.

There is no need for Ramsey theory, and signs can vary arbitrarily from one
cover piece to another.

## 4. Positive result: one-sided small-fiber seed pools

The obstruction is to ambient closure, not to adaptive candidate pools.

Let H be any binary class on X and fix a baseline f. Suppose, for every x,
all hypotheses h in H disagreeing with f at x lie in a finite candidate
family C_x of cardinality at most 2^t. The families can vary with x; f and
the C_x need not be proper subsets of H.

For any realizable sample S:
- If f fits S, use the empty seed and the singleton candidate pool {f}.
- Otherwise retain a single observed disagreement (x,y). Every target
  realizing S lies in C_x. Use this key-dependent pool and select a fitting
  candidate with t bits.

This proves SmallSeedPool H 1 t, hence SideCompressible H 1 t. The verified
SC05 bit-elimination theorem gives ordinary size at most 3t+12.
There is no dependence on |H| or |X|.

For H(n,k), the all-zero function is a baseline; at a column A the
disagreement family is {h_i : i in A}, of size at most k. For k<=2^d and
d>=1 the construction gives compression size 3d+12<=15d. Thus the exact
class obstructing every bounded-number linear-dimensional meet cover is
itself linearly compressible. The earlier prior/pool strategy survives.

## 5. Lean and scope

- [AmbientObstruction](../proofs/SC06-seed-research/05-prior-law/SampleCompressionAmbientObstruction.lean):
  topStar_shatters, signed_indexed_star_lower, incidence_vc,
  incidence_shatters, incidence_piece_star, ambient_incidence_cover_lower,
  no_linear_ambient_signedMeet_cover.
- [OneSidedFibers](../proofs/SC06-seed-research/05-prior-law/SampleCompressionOneSidedFibers.lean):
  small_pool_of_one_sided_fibers, compressible_of_one_sided_fibers,
  incidence_small_seed_pool, incidence_compressible, incidence_linear_separation.

The argument is an explicit sufficient-condition obstruction; it makes no
claim to refute compression or to rule out embedding into other classes,
other decompositions, or arbitrary seed-dependent priors.

Related literature: Steve Hanneke, [The Star Number and Eluder Dimension: Elementary Observations About the Dimensions of Disagreement](https://proceedings.mlr.press/v247/hanneke24a.html) (COLT 2024), Appendix B, Theorem 19, characterizes the VC dimension of the ordinary intersection closure by the all-ones-centered star number. Zachary Chase, Bogdan Chornomaz, Steve Hanneke, Shay Moran, and Amir Yehudayoff, [Dual VC Dimension Obstructs Sample Compression by Embeddings](https://proceedings.mlr.press/v247/chase24a.html) (COLT 2024), establishes an exponential obstruction for single extremal embeddings. The proof here addresses the specific multiple signed ambient cover interface; we do not claim literature priority.

## 6. Next direction

Retire the universal signed-meet-cover conjecture. Develop adaptive one-sided
fiber decompositions instead: allow a small seed to locate a local family
with a much smaller candidate budget or its own small prior. The new theorem
only handles fibers that are already finite and small; general VC classes can
have both label fibers large and so need an additional structural mechanism.
