# SC06: adaptive fibers, unordered composition, and exact CUDA search

Date: 2026-12-25. The unrestricted conjecture remains open. This round gives
two useful candidate-pool interfaces and rules out one proposed rank argument.

## 1. One-pivot adaptive fiber composition

For fixed H and baseline f, define the disagreement fiber at x by
H_x={g in H : g(x) differs from f(x)}. Assume every H_x has a SmallSeedPool
with seed budget r and log-cardinality budget t, meaning a local seed
selects at most 2^t candidates and at least one fits the entire sample.

For a realizable sample S:
- If f fits S, encode the empty key, and include f in the decoder's pool.
- Otherwise retain a disagreeing observed labelled point z=(x,y). A target
  of S belongs to H_x. Select its local key K of size <=r and set U=K union {z}.

The decoder receives only U, without the pivot's identity. For every z'
in U, include both local pools keyed by U and by U minus {z'} (provided
the respective local-key size is <=r). The correct pivot z occurs in U,
and its original key is one of those two possibilities. Include {f} as well.

For |U|<=r+1, this menu has size <=(2(r+1)+1)*2^t.
Writing L=ceil(log2(2r+3)), this yields SmallSeedPool H (r+1) (t+L).
SC05 gives ordinary compression size 9(r+1)+3(t+L)+3.
If each local fiber already has an ordinary compression of size r,
its candidate pool is a singleton (t=0). No global finite cover is
required; the local family's identity depends on the observed pivot.

This is a single-step additive pool composition, not a proof that repeated
d such steps incur only O(d) bits. A naive sum of logarithmic overheads can
be O(d log d).

## 2. Multi-point local cover, one-shot unordered packing

Let an arbitrary fixed family F_K of local classes be indexed by labeled
finite keys K. Assume every sample from H admits a key K subset S of size
<=a such that S is realizable by F_K. Assume every F_K has a small seed pool
with seed r and log-cardinality t. After retaining the local key V, send
U=K union V, with |U|<=a+r.

The decoder considers all pairs of subsets of U as candidate pairs (K,V);
there are at most 2^(2|U|) pairs. For each pair include the local candidate
pool when its size budget is met. This gives:

    SmallSeedPool H (a+r) (t+2(a+r)).
    Ordinary compression <=15(a+r)+3t+3.

In particular, when the local families have ordinary size r, the bound
is 15(a+r)+3. This is the candidate-pool formulation of the existing
SC06 dimension-halving side-information composition, and it preserves
an explicit finite menu for later prior-law arguments. It does not supply
the required structural cover for arbitrary VC classes.

Lean: [AdaptiveFiber](../proofs/SC06-seed-research/05-prior-law/SampleCompressionAdaptiveFiber.lean).
Key declarations: adaptive_fiber_small_pool, adaptive_fiber_compressible,
adaptive_fiber_of_local_compression, keyed_cover_small_pool,
keyed_cover_of_local_compression.

## 3. A full-dimensional fiber for every baseline

Pure primal VC dimension cannot be required to drop at every disagreement
fiber. For d>=1 take two disjoint d-coordinate blocks and one selector
coordinate. A row chooses a selector bit b, takes an arbitrary Boolean
pattern on block b, and is identically zero on the opposite block.

The class has VC exactly d. Each block shatters its d coordinates. A
shattered set cannot contain the selector and a block coordinate, since
one choice of selector forces that coordinate to zero. Nor can it contain
coordinates from both blocks, since they cannot be simultaneously positive.
Thus no larger set is shattered.

For every baseline f, whether proper or improper, consider the selector
coordinate. Its disagreement fiber is exactly the branch whose selector
bit is opposite f at that coordinate. It shatters its entire d-coordinate
block, so its VC dimension is d. Therefore there is no single baseline
with all disagreement fibers of VC <=d-1, even for this simple class.

This refutes a uniform rank-drop premise, not sample-dependent choices of
pivots, multi-point keyed covers, or alternative ranks. The class itself
is easy to compress as a union of two d-dimensional subcubes.

Lean: [FiberDimensionObstruction](../proofs/SC06-seed-research/05-prior-law/SampleCompressionFiberDimensionObstruction.lean).
Declarations selectorClass_vc, selectorFiber_shatters, no_uniform_fiber_vc_drop.

## 4. Native CUDA finite XOR search

Each normalized tree-generated VC<=1 family on n coordinates contains
n+1 rows as root-to-vertex path masks of a rooted tree with coordinate
labels on its incoming edges. We enumerate Prüfer sequences and independently
test every generated family for VC<=1. The search does not rely on a claim
that these factors exhaust all possible VC1 subfamilies.

For n<=6 one 64-bit integer represents the entire XOR hull. The native CUDA
kernel assigns a factor pair to each thread, ORs the corresponding XOR bits,
and tests inclusion of the target mask. It counts matching pairs and returns
one witness index. The CPU checker independently checks the witness's VC1
and XOR containment; the NumPy bitset implementation also independently
checks pair counts for the benchmark cases.

Exact benchmark results:

| Domain | Ordered pairs | Matching pairs | CPU scan (s) | Native GPU scan, including process overhead (s) |
|---|---:|---:|---:|---:|
| n=5 | 1,679,616 | 3,660 | 0.318 | 0.193 |
| n=6 | 282,475,249 | 3,804 | 73.320 | 0.175 |

Times exclude the common generation and validation of tree factors. They
are local measurements, not universal speed claims. A PyTorch tensor
implementation was considerably slower than the NumPy bitset version in these
small integer scans; the effective improvement came from a dedicated kernel.

A follow-up deterministic batch generated **128 distinct maximal VC2 classes
on six coordinates** (74 have the Sauer-maximum 22 rows, others have 18–21).
For each class, all 282,475,249 ordered tree-factor pairs were screened
(36,156,831,872 pair tests overall); all 128 yielded a fitting factor pair.
Each positive witness was independently checked. The batch ran in about
16.7 seconds excluding tree generation. The programmatic count of matching
pairs is exploratory for each random target; the saved certificate checker
validates the target generator and positive containment, not every raw GPU
count. This does not establish universal distinct-factor decomposability.

[Batch certificate](../audit/SC06/certificates/xor-vc2-tree-batch-n6.json).
[Native kernel](../experiments/xor_cuda_bitset.cu),
[benchmark runner](../experiments/xor_cuda_tree_scan.py),
[batch runner](../experiments/xor_cuda_random_scan.py).

## 5. What remains

- A structural theorem that finds a sample-dependent key of size O(d) whose
  local family has O(d) seed and log-cardinality (or KL) budget. General
  fixed-baseline VC-drop and bounded ambient signed-meet cover are both false.
- Avoid repeatedly eliminating bits or paying O(d log d) order information.
  The multi-point composition gives the relevant one-shot interface.
- For finite distinct-factor experiments, support 7+ coordinates with a
  multiword mask and bounded launch sizes, then test for genuinely UNSAT
  instances with independent solver/proof evidence. The observed positive
  cases are evidence for investigation, not a universal result.
