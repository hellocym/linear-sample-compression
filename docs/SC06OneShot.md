# SC06 从联合压缩回到单份样本

本文沿用[联合压缩极限](SC06PowerRate.md)的模型，但下面的有限定理不需要先证明极限公式。单份样本是可实现的无序带标签集合，解码器可以输出类外函数。每个发送点必须来自原样本，不另传比特、顺序、样本长度或随机种子。

## 1. 本轮主定理

令 $k_n(H)$ 表示在 $n$ 个互不相交、带编号的输入块上分别独立选取一个 $H$ 中的分类器时，联合压缩所需的最小最坏点数。各块可观测任意子集，允许空块。联合编码器和解码器都可以同时使用全部块的信息，预算只限制总点数。

**单份压缩定理**　设 $n\ge1$，$r,b$ 为非负整数。任意一个 $n$ 的联合方案都足以给出以下推论。

$$
\boxed{\quad |X|\le 2^{2^b},\quad k_n(H)\le rn
\quad\Longrightarrow\quad k_1(H)\le 16(6r+b+10).\quad}
\tag{1}
$$

若 $H$ 有限，输入域 $X$ 可以任意大，甚至无限。此时另有

$$
\boxed{\quad |H|\le 2^{2^b},\quad k_n(H)\le rn
\quad\Longrightarrow\quad k_1(H)\le 16(12r+b+13).\quad}
\tag{2}
$$

若另知 $\operatorname{VC}(H)\le d$，式 (2) 右侧还可换成 $16(6r+b+d+13)$。常数未优化。

Lean 入口为 [from_power、from_power_linear](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateSum.lean) 和 [row_bound、power_vc、row_size](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateRows.lean)。**这两项有限推论已在 Lean 中完成**，不依赖任何未形式化的渐近结论。

对正整数 $M$ 记 $L(M)=\min\{b\in\mathbb N:M\le 2^{2^b}\}$。有限非空类在有限非空域上，令 $\rho=\inf_{n\ge1} k_n(H)/n$。取 $r=\lfloor\rho\rfloor+1$，按下确界的定义必有某个 $n$ 符合假设。因此

$$
k_1(H)=O\!\left(1+\rho+\min\{L(|X|),L(|H|)\}\right).
$$

这是对 (1) 和 (2) 的直接推论。独立分块压缩给出次可加性，所以下确界也等于极限。精确计算极限的[单副本优化公式](SC06PowerRate.md)仍有纸面证明部分。

若 $d\ge1$、$k_n(H)\le cdn$，且 $|X|\le 2^{2^{ad}}$，则 $k_1(H)\le16(6c+a+10)d$，其中 $a,c$ 是固定非负整数。对行数有同样规模限制时也得到线性界。**尚未证明所有 VC 类都满足线性联合预算，也没有消除双对数项。一般线性猜想仍开放。**

## 2. 用单份样本上的加权问题测试联合压缩

先令 $X$ 有限。令 $\mathcal A$ 为全部可实现样本的集合。对 $T\subseteq S$ 和函数 $f$，写 $f\models S$ 表示该函数符合 $S$ 的全部标签。固定 $0<z\le1$，对每个单份解码表 $D$ 定义

$$
P_z(S,D)=\sum_{T\subseteq S} z^{|T|}[D(T)\models S].
$$

### 2.1 联合解码器的上界

对任意非负权重 $w$，令

$$
B_w(z)=\max_D\sum_{S\in\mathcal A} w_S P_z(S,D)
=\sum_T z^{|T|}\max_f\sum_{\substack{S\supseteq T\\ f\models S}} w_S .
$$

最后一个等式只用到各个消息可以分别选输出。若 $n$ 份用权重乘积，则任意联合表的对应加权总量至多为 $B_w(z)^n$。证明时先固定整条联合消息 $(T_1,\ldots,T_n)$，此时联合表已经确定了每个块的预测函数。对各块的样本分别求和，就得到 $n$ 个单块加权量的乘积。把每一项换成该块在指定消息上的最大值，再对全部消息求和即可。这里没有假设联合表会逐块解码。

若所有样本序列都能用至多 $rn$ 点恢复，每一序列至少贡献 $z^{rn}$。故

$$
z^{rn}\Big(\sum_S w_S\Big)^n\le B_w(z)^n .
$$

取 $n$ 次根，得到 $B_w(z)\ge z^r\sum_S w_S$。见 [pack、cut 与 reward_full](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateIteration.lean)、[variable_bill 与 joint_bill](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateSingle.lean)、[weighted_lower 与 power_wins](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateSum.lean)。

### 2.2 从全部权重得到同时适用的分布

有限极小极大给出一族概率分布 $q_T$，使每份 $S$ 都有

$$
\sum_{T\subseteq S}z^{|T|} q_T(S)\ge z^r .
\tag{3}
$$

其中 $q_T(S)$ 是从消息 $T$ 的分布抽出一个函数时，该函数符合 $S$ 的概率。对同一个 $T$，所有 $S$ 共用该分布。

Lean 中直接证明了需要的极小极大引理。在所有混合解码表上，使每份样本距离门槛的正缺口平方和最小。若最小值 $A>0$，就按这些正缺口赋权。根据上节存在纯解码表，使加权得分至少达到加权门槛。令 $B$ 为这张纯表的所有得分与门槛之差的平方和。把新表按比例 $A/(A+B)$ 混入，展开平方，正缺口平方和至多 $AB/(A+B)<A$，矛盾。最后取各消息的边缘分布。

见 [least_loss](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateProfile.lean)、[finite_game 与 marginal_hit](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateLimit.lean)、[Wins.cover](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateDual.lean)。所需的[折扣覆盖条件 Covered](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateLaw.lean)只在 $z=(4u)^{-2}$、整数 $u\ge16$ 时要求 (3)。以下证明也直接适用于已知这组覆盖条件的类。

## 3. 怎样把分散的成功概率用到同一张表上

令 $k=6r+b+10$。对于点数 $m>16k$ 的样本，令 $u=\lfloor m/k\rfloor$，$z=(4u)^{-2}$。有 $uk\le m$、$m+2\le 2uk$。暂时用这个 $z$ 对应的分布。

### 3.1 去掉过长的候选消息

令 $p=1/(2u)$，则 $z/p=1/(8u)$。式 (3) 中超过 $k$ 点的消息总贡献最多为

$$
(8u)^{-k}\sum_{T\subseteq S}p^{|T|}
=(8u)^{-k}(1+p)^m
\le(8u)^{-k}4^k
\le z^r/2.
$$

这里 $m\le2uk$ 且 $k\ge4r+1$。所以至多 $k$ 点的项保留了至少 $z^r/2$。见 [short_mass](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateTail.lean)。

### 3.2 用样本中其余点补足固定长度

对每个大小恰为 $k$ 的 $U\subseteq S$，在其 $2^k$ 个子集里均匀选一个 $T$，按 $q_T$ 生成预测。给定一个大小 $t\le k$ 的 $T$，有

$$
\binom{m-t}{k-t}\ge u^{k-t}\ge u^k z^t
$$

个 $U$ 包含它。第一步可把 $m-t$ 个点分成 $k-t$ 组，每组至少 $u$ 个，每组任取一个。$t=k$ 时有一个扩展。交换求和得到

$$
\sum_{\substack{U\subseteq S\\|U|=k}}\ \sum_{T\subseteq U} q_T(S)
\ge u^k z^r/2 .
$$

这一步让一条短消息借助许多不同的真实样本点组合获得多次尝试。编码结果只有整个 $U$，内部的 $T$ 由事先固定的表决定。见 [extension_count](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateCount.lean) 和 [extend](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateExtend.lean)。

### 3.3 解码器不需要知道 $m$

对每个可能的样本长度 $i$，预留权重

$$
\frac1{i+1}-\frac1{i+2}\ge\frac1{(i+2)^2}.
$$

总和至多 1。生成每个表项时先选一个长度，再按它对应的分布及上节方法生成输出，剩余概率任意分配。小长度可采用 $u=16$ 的分布。对于长度 $m$ 的样本，仅考虑抽到正确长度的贡献，就有

$$
\sum_{\substack{U\subseteq S\\ |U|=k}}
\Pr[D(U)\models S]
\ \ge\ \frac{u^k}{2^{k+1}(m+2)^2(4u)^{2r}}
\ \ge\ m\,2^{b+4}.
\tag{4}
$$

末步用到 $k^3\le2^k$、$(4u)^2\le u^3$ 和 $2^{b+8+2k}\le u^{k-3-3r}$。见 [many_hits](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateMix.lean)、[room 与 enough](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateLift.lean)、[scaled](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateBound.lean)。

### 3.4 固定一张对全部样本有效的表

不同 $U$ 独立生成输出。由 $1-x\le e^{-x}$，每份大样本失败的概率至多 $p_0^m$，其中 $p_0=\exp(-2^{b+4})$。令 $N=|X|$。当 $N\le2^{2^b}$ 时，$2Np_0\le1/4$。把所有非空带标签子集计入，连不一致的也一起数，失败概率和仍至多

$$
(1+p_0)^{2N}-1 \le e^{1/4}-1<1 .
$$

因此有一张固定表同时成功。最后在每个消息上把保留下来的标签写回输出。对大样本，已成功的预测不会受影响。对至多 $16k$ 点的样本，直接发送自身就能正确解码。这样连区分两种情况的一个比特也省去了。见 [select_table](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateSelect.lean)、[round](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateRound.lean) 和 [one_shot](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateBound.lean)。

## 4. 用不同列数或分类器总数代替输入域大小

若两个输入在每个分类器上答案都一样，就把它们视作同一列。在每一列中预先取一个代表，原类的联合方案立刻给出代表集上的联合方案。反过来，对任意原样本先取它在列上的像。压缩后把每个保留列换回原样本中该列的一个实际点，解码时重新映射到列。点数不会增加。见 [pull、copies_columns 与 column_bound](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateMap.lean)。

若 $|H|$ 有限且 $\operatorname{VC}(H)\le d$，把列看成定义在 $H$ 上的函数。列类的 VC 维小于 $2^{d+1}$。若能打散这么多行，把它们用全部 $d+1$ 位二进制串编号，对每个位选择一列读出该位，就会在原类上打散 $d+1$ 列。Lean 使用稍宽的上界 $2^{d+1}$。结合[已有的标记数界](SC06Exchange.md)，当 $|H|\le2^{2^b}$ 时，不同列数至多为

$$
2^{(2^b+2)2^{d+1}}\le 2^{2^{b+d+3}} .
$$

见 [dual_vc 和 column_count](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateColumns.lean)。若没有给出 VC 维，原类每个大小 $t$ 的打散集在 $n$ 份上都会产生 $nt$ 点的完整二元立方体。由[之前的整数量计数下界](SC06LinearLowerAndAdaptivePrior.md)，$nt\le6rn$，故 $t\le6r$。再用 (1) 就给出 (2)。

## 5. 一个更弱的联合成功要求也足够

假设 $|X|\le 2^{2^b}$ 且 $k_1(H)>16(6r+b+10)$。则有**同一份**可实现部分样本上的概率分布 $w$，以及 $0\le\alpha<1$，对每个 $n\ge1$ 和任意联合解码表 $D_n$ 都有

$$
\Pr_{(S_i)\sim w^{\otimes n}}
\left[\begin{array}{c}
\text{存在总点数至多 }rn\text{ 的合法消息，}\\
D_n\text{ 由它还原全部观测标签}
\end{array}\right]\le\alpha^n .
\tag{5}
$$

该事件已允许编码器在知道整张解码表后寻找最有利的消息。对独立于样本预选的随机表也可条件化再取平均。

证明如下。若每个测试折扣的加权下界都成立，第 2 至 3 节会给出单份方案。因此有一个 $z=(4u)^{-2}$ 和一组非负权重使得 $B_w(z)<z^r\sum_S w_S$。权重之和必须为正，归一化后令 $\alpha=B_w(z)/z^r$。每个成功序列对联合加权总量至少贡献自己的概率乘以 $z^{rn}$。上界则是 $B_w(z)^n$，相除即得 (5)。见 [success_bound](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateObstruction.lean) 和 [hard_of_loss、strong_converse](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateNecessity.lean)。

所以要推出 (1) 的结论，还可以对每个 $w$ 和每个 $\alpha<1$（$\alpha\ge0$），分别找到某个 $n$ 和一张表，让联合成功率严格高于 $\alpha^n$。这个版本允许方案依赖输入分布。见 [subexponential](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateLocal.lean)。

## 6. 一般反例必须满足的条件

对任意输入域、VC 维至多 $d$ 的类，若普通压缩到 $16(6r+b+d+13)$ 点失败，则有一份同样失败的有限输入限制。对这份限制，至少有以下一种现象。

1. 合并重复列后，有一个样本分布满足 (5)，对全部副本数和全部联合表都成立。
2. 不同列数和不同行数都超过 $2^{2^b}$。

证明先用[有限限制紧致性](../proofs/SC03-compactness/SampleCompressionCompactness.lean)。若第一项不成立，则不同列数必须超过 $2^{2^{b+d+3}}$，否则按第 5 节可以压缩。第 4 节又迫使不同行数也超过 $2^{2^b}$。见 [obstruction 与 local_witness](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateLocal.lean)。

取 $r,b$ 都为 $d$ 的固定倍数，第一项给出了寻找联合下界的目标。第二项解释了为什么只检查小规模实例仍可能遗漏困难情形。第 3 节中唯一使用全域点数的步骤是把所有失败事件的概率相加。去掉这次求和造成的损失，以及控制第 2 节的加权下界，是两项尚未完成的工作。
