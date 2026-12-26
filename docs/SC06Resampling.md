# SC06 一份训练分布、无序重采样与有界长度检验

## 1. 已经得到的上界

令 $H$ 为任意输入域 $X$ 上 VC 维至多为 $d$ 的二元分类器类，$d\ge1$。样本 $S$ 是可实现的有限无序带标签点集。解码器可以输出类外预测函数。本轮主要的有限陈述均有 Lean 证明。这里没有检索优先权，也没有证明一般线性猜想。

**同一套编码和解码规则。** 令 $m=|S|$，对任意正整数 $t$ 记

$$
K(d,t)=16(384dt+d)+2.
$$

有固定的编码器 $E$ 和解码器 $R$，使每份样本都满足 $E(S)\subseteq S$、$R(E(S))$ 在 $S$ 上全对，并且同时满足所有下述上界。

$$
m\le d\,2^t \quad\Longrightarrow\quad |E(S)|\le K(d,t).
\tag{1}
$$

对同一个 $R$，如果编码器还可利用 $S$ 上的概率权重 $\mu$，则每个 $t\ge1$ 都存在 $T\subseteq S$，满足

$$
|T|\le K(d,t),\qquad
\mu\{(x,b)\in S:R(T)(x)\ne b\}\le 2^{-t}.
\tag{2}
$$

解码器只接收无序子集。它不用知道 $m,t,\mu$，也不接收顺序、重复次数、辅助比特或随机种子。式 (1) 的编码器在所有能精确恢复的子集中选点数最小者，式 (2) 可以按权重另选子集。证明给出存在性，计算量可能很大。见 [flexible](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRatePrecision.lean)、[Series.approx、Series.accuracy 与 Series.exact](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateFull.lean)。当 $d=0$ 时直接使用[零点方案](../proofs/SC01-model/SampleCompression.lean)。

式 (1) 给出 $O(d\log(2+m/d))$ 点的精确恢复，任意大甚至无限的输入域都适用。与此前的[有限类上界](SC06Exchange.md)相比，这里使用的是实际观测的点数。特别是当 $m/d$ 有统一上界时得到线性点数。常数较大，小样本直接照抄也有 $m$ 点保证。

式 (2) 对应[上一轮加权问题](SC06KeyLaw.md)的一项无条件结果。对任意整数 $D\ge2$，取 $t=\lceil\log_2 D\rceil$，成功概率为 1，但是点数为 $O(d\log D)$。我们希望用允许的 $D^{-O(d)}$ 成功概率换掉点数里的 $\log D$。目前这一交换尚未做到。

**逐点概率保证。** 另有一个常数稍小的形式。给定正整数 $L$，有固定的确定性解码表 $R_L$，使每份样本都有一个合法消息上的概率分布，消息一律至多 $960dL+3$ 点，并且

$$
\forall(x,b)\in S,\qquad
\Pr_T[R_L(T)(x)\ne b]\le(7/8)^L .
\tag{3}
$$

这里同一分布同时用于所有样本点，随机性只在选消息时使用。逐点错误概率小，不能直接推断所有点同时正确。见 [pointwise_rate](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateCommittee.lean)。

## 2. 选择一份独立同分布的训练来源

固定非空样本 $S$。把其中的观测编号为 $I$。令 $m_0=64d$。取任意固定的有序训练规则，要求其在可实现的训练元组上输出类中一个完全符合训练标签的函数。设 $F_i(u)$ 表示从 $u\in I^{m_0}$ 训练后在第 $i$ 点正确的指示函数。

**结论。** 有非负整数 $p_i$，总和为 $32m_0|I|$。每次按 $p_i/\sum p_j$ 独立抽取一个观测，训练 $m_0$ 次抽取所得的元组，则对每个 $i\in I$，有

$$
\mathbb E F_i(u)\ge3/4.
\tag{4}
$$

可以任意指定对训练数据一致的类内学习规则。依赖于整份样本的部分是分布 $p$，只用于编码。见 [all_tests](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateRisk.lean) 与 [reservoir](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateBalance.lean)。

### 2.1 随便给一份整数权重，至少一个正权点容易预测

按权重复制观测，得到有限非空训练位置集 $Y$，对它均匀抽样。拉回分类器到这些位置不会增大 VC 维。记 $e(u)$ 为训练输出在 $Y$ 上的平均错误率。由此前的[配对交换估计](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeNet.lean)，

$$
\mathbb E_u(1+e(u))^{64d}
\le16^d(17/16)^{128d} < (6/5)^{64d}.
$$

若 $\mathbb E e\ge1/5$，凸性将给出相反的不等式。Lean 用幂函数在 $6/5$ 处的线性下界证明这一点。因此至少一个有正权重的观测 $i$ 有 $\mathbb E F_i\ge4/5$。见 [lower_moment 与 test_score](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateTestLoss.lean)。

### 2.2 从一个容易预测的点到全部点

这里给出一个离散论证，避免把连续不动点定理作为外部假设。取 $N=32m_0|I|$。若 (4) 失败，就能为每个总质量为 $N$ 的整数权重向量 $p$ 选择一个颜色 $c(p)$，使该点在这份分布下正确率小于 $3/4$。

用下节的网格引理找出一份公共子多重集 $b$，总数 $M=\sum_i b_i>N-|I|$。每个 $b_i>0$ 的坐标都有一个颜色为 $i$ 的向量 $p$，满足 $b\le p$。对 $b$ 用第 2.1 节，得到一个正确率至少为 $4/5$ 的正权点 $i$。取对应的 $p$。将 $b$ 的所有训练位置注入 $p$ 的训练位置，每个训练元组保留它的预测。于是

$$
\mathbb E_{p} F_i\ \ge\ (M/N)^{m_0}\,\mathbb E_b F_i
\ \ge\ (1-1/(32m_0))^{m_0}\,4/5
\ \ge\ (31/32)\,4/5 > 3/4 .
$$

这与选择颜色的规则冲突。见 [increase](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateEquilibrium.lean) 和 [equilibrium](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateLearner.lean)。

### 2.3 网格引理的计数证明

将整数权重向量看成实顶点，再为每个坐标 $i$ 加入一个颜色为 $i$ 的辅助顶点 $d_i$。在坐标 $i$ 上，$d_i$ 的高度为 0，实顶点 $p$ 的高度为 $p_i+1$，其他辅助顶点的高度为 $N+2$。同高度按固定编号打破平局，各轴均得到严格全序。

称一组顶点是一个面，如果没有任何顶点能在所有轴上严格超过该组的各轴最小值。每个面上的顶点至少在一条轴上取到最小值，否则它自己就违反定义。因此面至多有 $s=|I|$ 个顶点。下面说明存在拥有全部 $s$ 种颜色的面。

固定要暂时缺少的颜色 $a$。考察具有其余 $s-1$ 种颜色的 $s-1$ 点面，计数它们与包含它们的 $s$ 点面的关联。

- 当小面只有辅助顶点时，它恰为 $\{d_j:j\ne a\}$。它只可增加在轴 $a$ 排名最高的实顶点。
- 当小面包含实顶点时，恰有一个顶点在两条轴上取最小值，其他各取一条。新增顶点必须取代那两条轴之一的最小值。在所选轴 $i$ 以外，每一轴都要严格超过原最小值。满足这些要求的候选非空，因为 $d_i$ 可作候选。取其中在轴 $i$ 排名最高的一个，恰好给出唯一扩展。两个方向各有一个扩展。
- 假设没有全色面。从大面一侧计数，每个涉及的 $s$ 点面只有那 $s-1$ 种颜色。恰有一种颜色重复，删去两个同色顶点中的任意一个都给出对应的小面，故计数为偶数。小面一侧的计数为奇数，矛盾。

形式化入口为[重复项计数](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateDouble.lean)、[极小值](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateCorner.lean)、[扩展条件](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateStep.lean)、[两个内部扩展](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateNeighbor.lean)、[唯一边界扩展](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateBoundary.lean)、[缺色](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateFlag.lean)、[双计数](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateIncidence.lean)、[全色面](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateColor.lean)。

在全色面中，将每条轴上的最小高度减一并截到非负，得 $b_i$。若 $\sum b_i+|I|\le N$，就能给每个坐标至少分配 $b_i+1$，剩余质量随意分配。得到的实顶点在每条轴上都严格超过最小值，矛盾。若 $b_i>0$，辅助顶点 $d_i$ 没有入选，颜色 $i$ 必由一个实顶点提供。所有入选实顶点都逐坐标支配 $b$。见 [fill 与严格排序](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateLattice.lean)、[common](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateProximity.lean)。

## 3. 重采样时不用发送分组

从 (4) 的分布独立抽 $n=64dL$ 次，分成 $L$ 组，每组 $64d$ 个点。对待预测的输入 $x$ 和假定标签 $b$，若某组预测 $b$ 就记损失 $1/2$，否则记 2。定义总损失为各组损失的乘积。

假如 $b$ 为真实标签，单组的期望损失不超过 $(3/4)(1/2)+(1/4)2=7/8$。独立性给出总损失的期望至多 $(7/8)^L$。现在固定抽到的多重集，对全部排列的总损失取平均，预测平均损失较小的标签。每个排列下，两个标签的总损失相乘等于 1，故相加至少为 2。若预测错，真实标签的平均损失至少为 1。由于独立同分布抽样在重排下保持分布，最终预测的逐点错误概率仍至多为 $(7/8)^L$。

这一步解释了第 2 节为何要找一份共同的训练分布。若各组来自不同的自适应分布，重排后不一定有相同的损失估计。见 [debt](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateBootstrap.lean)、[hist_perm](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateTally.lean)、[permute_vote 和 error_bound](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateCounts.lean)。

给定至多 $k$ 个不同的点，在这些点上总数为 $n\le k$ 的多重集至多有 $\binom{k+n-1}{n}\le 2^{2k}$ 个，允许某些点的次数为零。故预留 $2k$ 比特足以指定相应的预测函数。见 [menu_at](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateBallot.lean)。

先取 $k=n$。要去掉比特，考虑原样本中所有预测正确的点与保留点的并集。在保留点上直接写回标签，预测就能精确恢复这个并集。于是可以对所有这种可恢复的部分样本统一使用 [SC05 所接入的 Zhou–Rong–Lin 转换](../proofs/SC05-no-side-information/SampleCompressionUpstreamAdapter.lean)。对原来预测正确的每个点，新预测仍然正确。点数为 $9n+3(2n)+3=15n+3$，得到 (3)。见 [keep_correct](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateTrainingSet.lean) 和 [erase_counts](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateHistogram.lean)。

## 4. 所有精度共用一个解码器

为说明 (1) 和 (2) 同时成立，取 $L=6t$，$n=384dt$。允许在抽样后追加任意至多 $d$ 个指定的纠错点。不同点的总数至多 $k=n+d$。登记次数时可以把新增点记为零次，最后在整个保留集上写回标签。

对每个 $k$，同时模拟一个允许 $2k$ 比特的解码表。采用 SC05 上游证明中的 Hall 编码和标签扫描引理，安排两种预留长度 $8k+1$ 与 $16k+2$。前者为奇数且可恢复 $k$，后者为偶数，各精度统一使用同一扫描规则。若要恢复的部分样本本身够短，就完整发送并写回标签。其余两种情形按固定顺序下的标签变化次数选择，Hall 编码所需的不等式为 $3(3k+2k)\le 2(8k+1)$。

这给出一个与 $t$ 无关的解码器。给定一次抽样输出和任选的纠错集，保留长度不超过 $16k+2$ 的某条消息就能同时保证原来正确的点及纠错集上的点都正确。见 [route_hit](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateSchedule.lean)、[simulate](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateSimulate.lean)、[parallel](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRatePreserve.lean) 和 [series](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateMenus.lean)。

由于 $(7/8)^6<1/2$，每个点的错误概率至多为 $2^{-t}$。对任意非负权重加权平均，至少一次抽样输出的错误总权重不超过总权重的 $2^{-t}$ 倍，得 (2)。给所有点相同权重，若 $m\le d\,2^t$，就能找到至多错 $d$ 个点的输出。现在追加这组错点，得到 (1)。最后从所有精确成功的消息中取最短者，就能同时兑现各个 $t$ 的长度保证。见 [average_error](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateCombine.lean)、[Series.exact](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateFull.lean) 和 [flexible](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRatePrecision.lean)。

## 5. 联合压缩问题可以只检验有界长度样本

本节起固定有限域 $X$，允许类外输出。沿用[随机解码表](SC06KeyLaw.md)的记号，对每个子消息 $T$ 预先指定一个预测函数分布 $q_T$，用 $q_T(S)$ 表示准确还原整份样本的概率。写

$$
F_S(q,z)=\sum_{T\subseteq S} z^{|T|}q_T(S).
$$

记 $B(r)$ 为对每个整数 $u\ge16$、$z=(4u)^{-2}$，存在一张表使每份可实现样本都满足 $F_S(q,z)\ge z^r$。表可随 $u$ 变化。

给定整数 $u\ge16$，设

$$
a=\lceil\log_2 u\rceil,\qquad
N=4096u^4,\qquad w=1/N=z^2/16,\qquad M=N(12+4a)(r+1).
$$

**有界长度检验 $J(r)$** 要求每个这样的 $u$ 都有一张表 $q$，使得所有 $|S|\le M$ 的可实现样本都满足 $F_S(q,w)\ge w^r$。同一个 $u$ 下，所有这些样本必须共用一张表。表仍定义于原来的整个输入域，不能让每个至多 $M$ 点的输入限制单独选表。

Lean 已验证

$$
\boxed{B(r)\ \Longrightarrow\ J(r)\ \Longrightarrow\ B(3r+1).}
\tag{5}
$$

第一个箭头取 $B$ 的参数 $16u^2$ 即可。以下说明第二个箭头。

### 5.1 把大样本缩到一次检验的范围

固定非空 $S$，在 $S$ 上用均匀权重，令 $D=N/2$。对每条消息将 $q_T$ 中错误率至多 $1/D$ 的输出标为好，其余标为坏。用[上一轮的训练子集引理](SC06KeyLaw.md)处理坏质量。存在 $R\subseteq S$，大小至多为 $M$，使

$$
\sum_{T\subseteq R} w^{|T|}
\Pr_{f\sim q_T}[f\text{ 坏且符合 }R]
\le (1-1/D+w)^M=(1-w)^M\le w^{r+1}.
$$

最后一步用 $(1-1/N)^N\le1/2$ 与 $N\le2^{12+4a}$。因为 $F_R(q,w)\ge w^r$，好质量的总贡献至少为 $w^r-w^{r+1}\ge w^r/2$。在好质量的下界中，接下来可以去掉符合 $R$ 这一要求。

### 5.2 一次保留所有子消息的好质量

从 $q$ 构造 $q'$。收到 $U$ 时均匀猜一个 $T\subseteq U$，按 $q_T$ 抽取预测函数，再把 $U$ 中的标签写回。对固定的 $T$ 和好输出 $f$，设 $e$ 是 $f$ 在 $S$ 上的错误数。每个包含 $T$ 及全部错点的 $U$ 都有贡献。按[纠错计数公式](SC06KeyLaw.md)求和，除去输出本身的点质量后，该贡献至少为

$$
(z/3)^{|T|+e}(1+z/2)^{|S|}.
$$

这里 $De\le |S|$，并且 $Dz^2=8\ge6$。由 $(z/3)(1+z/2)^D\ge(z/3)(1+Dz/2)\ge1$，这个下界至少为 $(z/3)^{|T|}\ge w^{|T|}$。对同一条消息 $U$，不同子集猜测互斥，所以能对全部 $T\subseteq R$ 的贡献相加。得到

$$
F_S(q',z)\ge w^r/2\ge z^{3r+1}.
$$

空样本总是成功。以上只构造了一张 $q'$，分析中选择的 $R$ 不发送。见 [joint_correction](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateRepair.lean)、[all_messages](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateAdd.lean)、[decay_cut](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateRadius.lean)、[short_transfer](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateTransfer.lean)、[test_all](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateWindow.lean) 和 [Tests.covered](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateRange.lean)。

## 6. 哪些参数还需要检验

令 $r\ge1$。对固定有限类，有两种一定通过的情形。

1. **类的大小满足 $|H|\le N^r$。** 直接给每个分类器至少 $N^{-r}$ 的概率，使用空消息即可。见 [small_population](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateCutoff.lean)。
2. **预算满足 $r\ge2K(d,27+8a)$。** 由 (2) 用均匀权重取一条消息，至多错 $|S|/2^t$ 个点。按第 5.2 节的纠错计数方式，若 $2^t w^2\ge6$，就有 $F_S(q,w)\ge(w/3)^{K(d,t)}$。这里可对所有 $w$ 共用同一张表，因为 (2) 的解码器已经统一。取 $t=27+8a$ 足够，且 $w/3\ge w^2$，故满足检验。见 [universal_cover](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateWeightedBound.lean) 和 [enough_steps](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateCap.lean)。

所以 $J(r)$ 恰好等价于仅要求下面区间内的检验通过。

$$
r < 2K(d,27+8a),\qquad (4096u^4)^r < |H|.
\tag{6}
$$

由 [middle_iff、middle_size](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateCap.lean)、[joint_tests、test_or_hard](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateRange.lean) 得到以下结果。

- 如果某个正整数 $n$ 的联合方案一共只需 $rn$ 点，就一定通过全部检验。
- 任一检验失败，便有固定的部分样本分布使全部预算为 $rn$ 的联合解码器的成功概率随 $n$ 指数衰减。此处没有断言该分布的支撑也受 $M$ 限制。
- 若全部检验通过且 $|X|\le 2^{2^b}$，则单份确定性精确压缩至多需要 $16(18r+b+16)$ 点。

对于每个固定有限类和正整数 $r$，(6) 只留下有限多个 $u$。其中每个检验都是有限线性规划。规模仍可能非常大，本轮没有声称能实际枚举所有类，也没有给出与类无关的检验数上界。

**还差什么。** 要用这条路线解决一般猜想，仍需对任意类在 $r=O(d)$ 下证明 (6) 范围内的检验，并消除单份转换中的 $b$。式 (1) 的界随样本长度增长，式 (2) 的界随精度增长。它们与此前复验的无条件二次上界可以分别使用，本轮没有得到一般的次二次或线性上界。
