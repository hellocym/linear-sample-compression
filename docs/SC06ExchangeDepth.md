# SC06 递归带权测试的局限与四点压缩

[带权测试](SC06Zone.md)是压缩失败的必要条件之一。本节说明，即使可以在每个节点重新指定权重，再把测试递归到任意预定深度，也不足以证明压缩失败。关键在于下一层能否保留上一层的替换关系。

**定理一**　对每个 $K\ge0$，存在有限输入域上的一个类 $H_K$，其 VC 维至多为 2，可普通压缩到 4 点。同一个 $H_K$ 对每个 $0\le j\le K$ 都通过带权测试 $\mathrm{Tests}(j)$ 和递归星形测试 $\mathrm{ForkTree}(j)$。

**定理二**　取这样的两个类独立相乘，得到 VC 维至多为 4、可普通压缩到 8 点的类。固定任意一个输入及任意一个标签后，剩余类仍通过所有上述深度的带权测试。该乘积类还会使下文的 $\mathrm{Peels}(K+1)$ 失效。

两条定理都允许 $K$ 任意增大，类随 $K$ 改变。4 和 8 都是上界。见 [separation](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangePaths.lean) 和 [two_copies](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeGap.lean)。

## 1. 测试保留了什么

用 $H|_p$ 表示只固定一个标记点 $p$ 后的子类。给每个分类器赋非负整数权重 $w$，把符合样本 $V$ 的所有分类器的权重之和记为 $M_w(V)$。

在深度参数 $j$ 上，对任意 $w$，要求能选一个可实现的 $j$ 点样本 $V$ 和一个未出现的输入 $x$，满足两种扩展 $V+xb$ 都可实现，且对所有 $p\in V$ 和 $b\in\{0,1\}$ 有

$$
M_w(V-p)\ge 2M_w(V),\qquad M_w(V-p+xb)\ge M_w(V).
$$

当 $j>0$ 时，另要求每个 $H|_p$ 以及两个 $H|_{xb}$ 都通过 $j-1$ 的测试。每个子问题都可以选择新权重、新样本和新输入。参数 0 时只要求某个输入能得到两种答案。详见 [Tests 与 Core.tests](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeBalance.lean)。

取所有权重为 1。固定 $x$ 的任一答案后，$V$ 的两个分支均非空，故其中每一支的行数都严格小于原来的总行数。替换任一 $p$ 后，该支至少有原来的总行数，因而必有实现把 $p$ 的标签翻转。这样得到一个中心及每个单点翻转都支持两种答案的星形结构。对 $x$ 的两个分支递归即为 [Tests.forks](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeDepth.lean)。

真正的[替换族](SC06Exchange.md)要求每次替换后的**具体样本**仍在同一个族中。上面的测试只传递单个标记点，允许下一层重新寻找中心。下面的类利用了该区别。

## 2. 单层构造

取 $n\ge1$，组集合为 $G=\{*\}\cup\{(i,t):1\le i\le n,\ t\in\{0,1\}\}$。每组两行 $(g,c)$，其中 $c$ 为 0 或 1。每个位置 $i$ 有六列。

| 列 | 取值规则 |
|---|---|
| $P_i$ | 恰在 $(i,0),(i,1)$ 两组为 0 |
| $Q_i^a$，$a=0,1$ | 恰在 $*$ 和 $(i,1-a)$ 两组为 0 |
| $X_{(i,a)}$，$a=0,1$ | 自己组返回 $c$，其他普通组 $(j,t)$ 返回 $t$，组 $*$ 返回 $a$ |
| $X_*$ | 自己组返回 $c$，普通组 $(j,t)$ 返回 $t$。每个位置都放一份 |

令 $V_*$ 要求全部 $P_i$ 为 1。令 $V_{(i,a)}$ 把其中的 $P_i$ 换成 $Q_i^a$，仍要求全部为 1。于是每个 $V_g$ 选中且仅选中组 $g$。新输入 $X_g$ 恰将这两行分开。

删除位置 $j$ 的观测，再加上 $X_g=b$。如果 $g=(j,b)$，整个 $*$ 组都满足新样本。否则整个 $(j,b)$ 组都满足。只要选择权重总和最小的组 $g$，两种替换的质量都至少为原质量。两种答案把删点后的实现分成两部分，所以删点至少令质量翻倍。见[列与替换的定义](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeSlots.lean)。

## 3. 递归构造与 VC 维

$H_0$ 在单个输入上允许两种答案。$H_n$ 的根为上述 $n$ 个位置的块，并给每一行 $r$ 接上独立坐标上的一份 $H_{n-1}$。一个分类器在根选择一行 $r$，在对应子树任选一个分类器，其余所有子树取零。再加入整棵树全零的分类器。

- 根上的全零行不满足任何 $V_g$。用组的所有完整分类器计算权重，单层论证仍成立。
- 固定 $V_g$ 的任一正观测，仍有一整棵对应子树可选。固定 $X_g=b$，行 $(g,b)$ 的子树也完整保留。其他行在这棵子树上只贡献零函数，零函数本已在子类中。故投影恰是 $H_{n-1}$。
- 递归证明使用更强命题，即任何含有这个精确投影的有限域类都能通过测试。这样即便大量不同分类器投影到同一行，带权选择仍成立。投影到更低层也给出了所有较小参数的测试。

见[精确投影 Shows](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeEmbedding.lean)、[带权归纳 plant_passes](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeSurvival.lean) 与 [joint_examples](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangePaths.lean)。

根块加上全零行不能打散三列。三列最多引用三个位置，把这些位置重新编号为 0、1、2，其余位置合并为 3，就可归约为一个有限表。Lean 对[四位置表](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeTriples.lean)做了穷举核验。若三列跨越一棵子树及其外部，子树内某列为 1 就决定了外部所有列的值，无法打散。若都在同一子树中，应用归纳假设。见 [plant_thin](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangePlant.lean)。

## 4. 为什么四点就够

称类 $J$ 在 $Z$ 上支持深度 $k$ 的完整自适应二叉树，如果能逐步选择 $Z$ 中的输入，让每条长为 $k$ 的答案路径都可实现。每次可依赖前面的答案选择输入。深度 0 表示 $J$ 非空。

定义 $\mathrm{Peels}(H,k)$ 为对每个非空有限输入集 $Z$，总有 $x\in Z$ 和一个标签 $b$，使 $H|_{xb}$ 在 $Z$ 上不支持深度 $k$ 的树。若 $k>0$，则

$$
\mathrm{Peels}(H,k)\ \Longrightarrow\ H\text{ 可普通压缩到 }k\text{ 点} .
$$

若压缩失败，在某个有限限制上就有宽度 $k$ 的替换族。令 $Z$ 为在族中出现过两种标签的所有输入。因 $k>0$，每个新输入的两个答案都能经替换进入族中，故新输入总在 $Z$ 中。对任意 $x\in Z$ 及任一标签 $b$，从包含 $xb$ 的样本出发，先做 $k-1$ 次替换，每次只删去另一个初始点，保留 $xb$ 及所有新观测。最后一步只需两种扩展可实现。这样在同一 $Z$ 上得到深度 $k$ 的树，矛盾。见 [peel_bound](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeActive.lean)。

对 $H_n$ 可以始终选 $b=1$。先看根块。固定一个正观测就排除了全零行。对任意第一个查询 $p$，可选答案 $a$，使得对任意第二个查询 $q$，总有答案 $b$ 让满足 $p=a,q=b$ 的局部行至多三行。两个查询最多涉及两个位置，Lean 的[有限表与 top_peels](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeSmall.lean)同时检查了行数以及这些行不会来自未涉及的普通位置。三行不足以支撑剩余两层的四个叶子，因此不可能有深度 4 的完整树。

若 $Z$ 与某棵子树相交，就在交集中按归纳假设选一个正观测。此后子树外坐标全部确定，任何有两种答案的查询都只能来自这棵子树。把树[投影到子树](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeTransfer.lean)就得到矛盾。若 $Z$ 只含根坐标，用根块结论。因此[接子树](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangePaths.lean)不会使四点上界随递归层数增长。

## 5. 做两个独立副本

两个副本输入互不相交。任意固定一个标记点，另一侧的完整投影仍在，故带权测试可以从另一侧重新开始。沿着新输入的两种答案递归，参数 $K$ 的测试保证深度 $K+1$ 的树。取全输入域为 $Z$，这就否定了乘积上的 $\mathrm{Peels}(K+1)$。然而分别压缩再取并集，至多发送 8 点，接收方按输入所属的一侧拆开即可。见 [product_bound 与 two_copies](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeGap.lean)。

这说明连固定输入集的树深度判据也可能失效。后续若继续研究替换族，需要保留不同替换结果之间的共同约束。关于直接保留这种约束时的局限，见[五边形与固定优先级预算](SC06PriorityGap.md)。
