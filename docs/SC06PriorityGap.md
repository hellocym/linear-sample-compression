# SC06 五边形例子与固定优先级的精确代价

设 $H$ 是有限输入域上的非空二元分类器类，$k(H)$ 表示普通标记样本压缩的最小点数。消息是原样本中无序的带标签子集，无附加信息，允许类外解码。

**主要结果**　有一个只有五个输入的类，其 VC 维和普通压缩大小恰为 2，而固定优先级方案恰需 3 点。对任意 $n\ge1$，有

$$
\boxed{\operatorname{VC}(H_n)=2n,\qquad k(H_n)\le 2n,\qquad p(H_n)=3n.}
$$

$p$ 表示下文定义的固定优先级预算。这里的 $3n$ 没有给普通压缩大小提供下界。这个例子是线性猜想的正例，限制了借助固定优先级证明该猜想时能够得到的常数。线性猜想仍未解决。本文记录本地推导与验证，不作首创性判断。

## 1. 预算的定义

对所有可实现的 $k$ 点带标签样本固定一个全序。收到至少 $k$ 点的样本后，只能保留其中顺序最高的 $k$ 点子样本。更短的样本全部保留。存在使解码总能成功的全序时，称预算 $k$ 可行。记最小可行预算为 $p(H)$。普通编码器可以依据整份样本选取子集，毋须遵守这个顺序。

[替换引理](SC06Exchange.md)给出等价判定。若有一个非空的可实现 $k$ 点样本族 $\mathcal F$，每个 $T\in\mathcal F$ 都有一个新输入 $x$ 满足

- 两份扩展 $T+x0$ 与 $T+x1$ 均可实现，
- 对任意 $q\in T$ 和 $b\in\{0,1\}$，都有 $T-q+xb\in\mathcal F$，

则预算 $k$ 不可行。反之，若没有这样的族，依次把不能继续替换的样本排到前面，即得可行全序。Lean 用可比较的分数表示优先级，允许同分，要求最高分的所有选择都安全。任意细化同分的次序仍然安全。

若宽度 $m$ 存在这样的族，则把所有成员的全部 $k$ 点子样本收集起来，就得到任意 $k\le m$ 的替换族。由此预算可行性随点数单调。且

$$
k(H)\le p(H),\qquad \operatorname{VC}(H)\le p(H).
$$

后一式的证明是在任何大小超过 $k$ 的打散集中取全部 $k$ 点标记，每次任意添加一个未用输入即可。见 [Clear.mono](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeFamily.lean)、[size_iff、size_vc 与 size_compress](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeFaces.lean)。

## 2. 五边形上的十行

输入是按顺时针编号 $0,1,2,3,4$ 的五个顶点，编号按模 5 计算。用正例集合表示一行。取五条边 $\{i,i+1\}$ 和五条对角线的补集 $X\setminus\{i,i+2\}$，共十行。若第 $i$ 位表示输入 $i$，按整数递增列出的二进制掩码为

$$
3,\ 6,\ 11,\ 12,\ 13,\ 17,\ 21,\ 22,\ 24,\ 26.
$$

每对输入都能见到四种标记，每个三点投影都只有七种标记，所以 VC 维为 2。

### 固定优先级恰需三点

每个可实现的二点样本都有至少两行实现。取两行不相同的实现，在它们答案不同的输入上，两种扩展都可实现。删除任一旧点就又得到一个可实现的二点样本。因此全部 40 个二点样本构成替换族。

若有宽度 3 的替换族，先按允许的输入分叉。前三次各删掉一个最初的样本点，保留所有新点，第四次只要求两种扩展都可实现。得到深度 4 的完整自适应二叉树。两个不同叶子在首次分叉处冲突，所以至少需要 16 行实现，而这里只有 10 行。Lean 见 [core 与 exact_priority](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangePentagon.lean)。

### 普通压缩只需两个点

样本至多一点时原样保留。两个不同顶点总可以唯一地写成从 $i$ 出发顺时针走 $s$ 步到 $i+s$，其中 $s\in\{1,2\}$。读出两点的标签 $a,b$，查表得到掩码，再把正例集合整体顺时针旋转 $i$ 步。

| 顺时针距离 $s$ | $00$ | $01$ | $10$ | $11$ |
|---|---:|---:|---:|---:|
| 1 | 12 | 6 | 13 | 3 |
| 2 | 24 | 6 | 17 | 13 |

例如保留顶点 0 的正标签和顶点 2 的负标签时，用第 2 行的 $10$ 列，掩码为 17，正例集合为 $\{0,4\}$。顺时针顺序由顶点本身恢复，不传方向位。

编码器检查原样本中的点对，选择一个使表中输出与整个样本相符的点对。其存在性在 Lean 中对每一行与每个输入子集穷举。解码器只接收所选点对。见 [unique_pair、table 与 two](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeTable.lean)。

### 即使允许类外解码，一点仍不够

一点方案总共只有 11 个可用消息，即空消息及十个带标签的单点。每次去掉一个输入，剩下四点上有九种可实现标记，而可用消息恰好也有九个。因此这九个消息的输出投影必须互异，并且恰好是这九种标记。

任意两个消息都可同时用于某个四点域，故全部 11 个消息的全域输出两两不同。另一方面，固定消息 $u$，输出在每个允许 $u$ 的四点域上都必须是可实现标记。对该例，满足这些约束的全域函数恰好只有原来的十行。这一步对 32 个二元函数与 11 个消息进行了有限核验。于是需要把 11 个互异输出放入十行，矛盾。见 [forced 与 not_one](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeFiber.lean)。

## 3. 固定优先级预算精确相加

对各自定义在不同输入块上的非空类 $H,J$，构造 $H\times J$，两个块可独立选行。对有限输入域有

$$
\boxed{p(H\times J)=p(H)+p(J).}
$$

**上界。** 记两侧预算为 $u,v$。假设有宽度 $u+v$ 的替换族。把每个成员写成 $(A,B)$，选使 $|m-u|$ 最小的可取左侧点数 $m$。

- 若 $m<u$，每个左侧大小为 $m$ 的状态都只能在右侧选择新输入。否则删去一个右侧点就能使左侧大小更接近 $u$。
- 若 $m\ge u$，收集该层全部左侧投影。它们不能构成宽度 $m$ 的左侧替换族。所以其中有一个 $A$，对所有与之配对的 $B$，均无法在左侧选择新输入。否则保留 $B$ 并只删左侧点，就给出了投影中的合法替换。
- 此时若 $m>u$，对这个 $A$ 的任意配对在右侧加点并删左侧点，再次违反最接近条件。

故总能固定一个 $|A|\le u$ 的左侧样本，使所有配对只能在右侧加点。只删除右侧点，所有配对的右侧部分就构成宽度至少 $v$ 的替换族，矛盾。见 [choose_slice 与 Clear.product](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeProject.lean)。

**下界。** 两侧预算都为正时，取宽度 $u-1,v-1$ 的替换族 $\mathcal F,\mathcal G$。用 $\mathcal F^+$ 表示从 $\mathcal F$ 的某个成员按允许的输入及任一标签加一个点而不删除旧点得到的所有样本。它们删去任一点必回到 $\mathcal F$。右侧同理。于是

$$
(\mathcal F\times\mathcal G^+)\ \cup\ (\mathcal F^+\times\mathcal G)
$$

构成宽度 $u+v-1$ 的替换族。每次在没有额外点的那一侧加点，删除时若删到另一侧，额外点就转到了刚加点的一侧。若有一个预算为零，另一侧的替换族可直接嵌入乘积，零预算侧用空样本。见 [Core.product](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeSum.lean) 和 [priority_add](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeAdd.lean)。非空条件保证另一侧可选定一个实现。

## 4. 推论与边界

取五边形的 $n$ 份独立副本。各块打散两个点，任一打散集在每块至多取两个点，故 VC 维为 $2n$。普通压缩对每块使用上表，把结果取并集即可，块标识由输入本身提供。固定优先级的最小预算则为 $3n$。

1. 固定优先级途径无法对所有类保证 $d+C$ 点，甚至不能保证 $cd+O(1)$ 中 $c<3/2$。见 [gap_family 与 no_additive_repair](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeRatio.lean)。
2. 若将来证明对每个非空有限类有 $p(H)\le a d+c$，其中 $a,c$ 是固定非负整数，则独立乘积可消去加法常数 $c$。见 [copies 与 remove_constant](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeAdd.lean)。
3. 这些推论针对 $p$。普通压缩只用了[乘积上界](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeGap.lean)，没有假设其最小大小精确相加，也没有证明 $k(H_n)=2n$。

[独立复核程序](../experiments/exchange_examples.py)检查所有 176 份不同的可实现部分样本，包括空样本。它还从全部可实现二点、三点样本开始迭代删除不满足替换条件的状态，最后分别留下 40 个和 0 个。关于任意 $n$ 的推论已由 Lean 证明。
