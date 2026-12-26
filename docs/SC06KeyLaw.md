# SC06 随机解码、加权预测与联合压缩率

## 1. 目前能把问题化到哪一步

给定有限域 $X$ 上的非空二元分类器类 $H$。样本 $S$ 是与某个分类器相容的无序标记点集，记 $m=|S|$。允许空样本，允许解码到类外函数。记 $k_n(H)$ 为独立的 $n$ 份样本联合压缩所需的最小最坏点数，$\rho(H)=\inf_{n\ge1} k_n(H)/n$。详见[联合压缩模型](SC06PowerRate.md)。

本轮把控制 $\rho$ 的问题化为一份样本上的预测问题。取正整数 $k$。预先为每个消息 $T$ 指定一个全域预测函数的分布 $q_T$。编码器可选择 $T\subseteq S$，解码器仅看到 $T$。解码器的随机性与编码器独立。记 $q_T(S)=\Pr_{f\sim q_T}[f\models S]$，其中 $f\models S$ 表示整份样本上没有错误。

| 条件 | 对同一张分布表的要求 |
|---|---|
| $K(k)$ | 每份 $S$ 都有 $T\subseteq S$，$\lvert T\rvert\le k$，且 $q_T(S)\ge (2+\lfloor m/k\rfloor)^{-k}$ |
| $A(k,e)$ | 同一成功概率门槛，成功改为至多错 $e$ 个点 |
| $W(k,l)$ | 对每份非空 $S$、其上任意概率权重 $\mu$、每个整数 $D\ge2$，有 $T\subseteq S$，$\lvert T\rvert\le k$，使 $q_T$ 以至少 $D^{-l}$ 的概率输出加权错误率至多 $1/D$ 的函数 |

每一行分别要求存在一张表。$W$ 中选择消息时可以利用 $\mu,D$，解码器的输入始终只有收到的点。三个条件都只要求存在一条合适的消息，成功概率可能很小。$K(k)$ 是 $A(k,0)$。

**下列有限结论已由 Lean 验证。** 假设 $r,k\ge1$，$b,e,l$ 为非负整数。

$$
\begin{aligned}
n\ge1,\quad k_n(H)\le rn &\Longrightarrow K(32r),\\
K(k)&\Longrightarrow W(k,8k),\\
W(k,l),\quad k,l\le r &\Longrightarrow A(r,r)\Longrightarrow K(192r),\\
A(k,e),\quad |X|\le2^{2^b} &\Longrightarrow k_1(H)\le16(24k+12e+b+10).
\end{aligned}
\tag{1}
$$

所以当 $|X|\le2^{2^b}$ 时，$W(r,r)$ 足以推出 **确定性、无辅助信息** 的 $16(36r+b+10)$ 点方案。反过来，若 $W(32r,256r)$ 失败，则存在同一份样本分布 $w$ 和 $0\le\alpha<1$，使所有 $n$、所有预算 $rn$ 的联合解码表在 $w^{\otimes n}$ 上的成功率都至多是 $\alpha^n$。这对看到解码表后最优选消息的编码器仍成立。

Lean 入口见 [power_key_law](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateProbability.lean)、[KeyLaw.weighted](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateWeight.lean)、[Relaxed.size](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateTest.lean)、[Weighted.exact、Weighted.size、joint_weighted、weighted_or_hard](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateUniform.lean)。

结合[联合压缩极限公式](SC06PowerRate.md)还有一项**纸面推论**。取满足 $K(k)$ 的最小正整数 $k_*$，取满足 $W(r,r)$ 的最小正整数 $r_*$。则

$$
\rho\le 6k_*,\qquad k_*\le 32(\lfloor\rho\rfloor+1),\qquad
\rho\le9r_*,\qquad r_*\le8k_*.
\tag{2}
$$

这些比较没有域大小项。第 6 节说明哪一步用到了尚未全部形式化的极限论证。由此，一致地证明 $W(Cd,Cd)$ 与证明线性**联合压缩率**等价到常数倍，适用于 $d\ge1$。一般类是否满足它，以及能否无损于量级地回到单份确定性压缩，仍未解决。

## 2. 从联合压缩提取一条消息

写 $F_S(q,z)=\sum_{T\subseteq S} z^{|T|}q_T(S)$。称 $B(r)$ 成立，如果对每个整数 $u\ge16$，都有一张表 $q$ 使所有 $S$ 满足 $F_S(q,z)\ge z^r$，其中 $z=(4u)^{-2}$。这里表可以随 $u$ 变化。前一轮[单份压缩定理](SC06OneShot.md)已从 $k_n\le rn$ 推出 $B(r)$。

对给定样本，取 $i=\lfloor m/(32r)\rfloor$ 和 $u=16+4i$。于是 $m\le 2u(5r)$。取 $B(r)$ 在该尺度上的表 $q^{(i)}$。由[截断估计](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateTail.lean)，只看 $|T|\le5r$ 时仍有至少 $z^r/2$ 的加权成功量。所有候选的权重总和至多为 $(1+1/(2u))^m\le4^{5r}$。取其中成功率最高的一条，得到

$$
|T|\le5r,\qquad q^{(i)}_T(S)\ge \frac{z^r}{2\cdot4^{5r}}.
$$

为使解码器不依赖样本大小，提前混合各表。给第 $i$ 张表的质量为 $1/(i+1)-1/(i+2)\ge(i+2)^{-2}$。只需保留从 $0$ 到 $2|X|$ 的项，把剩余质量加给第零张表。因 $4u\le32(i+2)$，有

$$
2\cdot4^{5r}(4u)^{2r}(i+2)^2\le(i+2)^{32r}.
$$

这张混合表满足 $K(32r)$。见 [good_key 和 pool_le](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateKey.lean)、[scaled_hit](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateScale.lean) 和 [Covered.key_law](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateProbability.lean)。

## 3. 从精确命中到任意加权预测

这是 $K(k)\Rightarrow W(k,8k)$ 的证明。**直接沿用原表，保留的点数不增加。**

固定 $S,\mu,D$，令 $a=1-1/D$。对每个 $T$，把 $q_T$ 中加权正确率达到 $a$ 的输出删去，留下非负质量 $Q_T(f)$。每一行总质量至多为 1，所有仍有质量的函数的加权正确率至多为 $a$。对训练子集 $R\subseteq S$ 记

$$
L(Q,R)=\sum_{T\subseteq R} z^{|T|}\sum_{f\models R}Q_T(f).
$$

**训练子集引理。** 允许每行总质量至多为 $c$，设 $a,z\ge0$。对任意整数 $M\ge0$，存在 $R\subseteq S$，满足 $|R|\le M$ 和

$$
L(Q,R)\le (a+z)^M c.
\tag{3}
$$

证明时把多取一个点 $x\sim\mu$ 的影响拆开。旧消息要求输出还得预测对 $x$。新消息带上 $x$，多付一个因子 $z$，并可上界为不要求预测对 $x$。当 $x$ 已在 $R$ 里，第二部分只是非负松弛项。令

$$
Q'_T(f)=aQ_T(f)+z\sum_{x\in S}\mu(x)Q_{T\cup\{x\}}(f).
$$

则 $Q'$ 仍只含低正确率函数，每行总质量至多 $(a+z)c$，且

$$
\sum_{x\in S}\mu(x)L(Q,R\cup\{x\})\le L(Q',R).
$$

对 $M$ 归纳。零步取空集。要做 $M+1$ 步，先对 $Q'$ 用 $M$ 步归纳假设，得到 $R$。再选一个使左边被平均的量不超过平均值的 $x$，返回 $R\cup\{x\}$。这里可以根据整个解码表选择 $R$，无须预先固定最后的消息。

见 [train_insert](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateTraining.lean)、[Restricted.next 与 limited_agreement](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateDecay.lean)、[train_average](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateExpectation.lean) 和 [Restricted.subsample 与 Restricted.all_keys](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateSubsample.lean)。

现在取 $z=1/(2D),\ M=16D^2k,\ c=1$。由 (3)，对同一份 $R$ 上的**每个** $T\subseteq R$，只要 $\lvert T\rvert\le k$，就有

$$
\sum_{f\models R}Q_T(f)
\le (2D)^k(1-1/(2D))^{16D^2k}
\le \frac{1}{2D^{7k}}.
$$

最后一步可用 $(1+1/(2D))^{D^2}\ge1+D/2$ 和 $(1+D/2)^2\ge2D$ 推出。另一方面，在 $R$ 上用 $K(k)$，某个这样的 $T$ 满足

$$
q_T(R)\ge(2+\lfloor |R|/k\rfloor)^{-k}
\ge(2+16D^2)^{-k}\ge D^{-7k}.
$$

扣掉全部符合 $R$ 却不够准确的函数，剩下至少 $1/(2D^{7k})\ge D^{-8k}$ 的质量。这些函数在原始权重上的错误率都至多是 $1/D$。详见[尺度估计](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateConfidence.lean)、[概率差估计](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateEstimates.lean) 和 [KeyLaw.weighted](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateWeight.lean)。

反向考虑 $W(k,l)$ 且 $k,l\le r$。对非空 $S$ 用均匀权重，取 $D=2+\lfloor m/r\rfloor$。错误率至多 $1/D$ 时，错误个数至多 $m/D\le r$。成功率至少 $D^{-l}\ge D^{-r}$。空样本用空消息即可。这就得到 $A(r,r)$。见 [few_errors](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateWeighted.lean)、[Weighted.relaxed](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateUniform.lean)。

## 4. 纠错时如何不暴露错误位置

给定满足 $A(k,e)$ 的表 $q$。构造另一张解码表 $q'$。解码器收到 $U$ 后，先从 $U$ 的全部子集中均匀抽一个 $T'$，再按 $q_{T'}$ 抽一个 $f$，最后把 $U$ 中的真实标签全部写回预测。这个过程只用 $U$，每个 $U$ 都对应一个固定输出分布。

对某个 $S$，分析时固定 $A(k,e)$ 保证的好消息 $T$。对任意 $f$ 令 $E_f$ 为它在 $S$ 上的错误集。设 $A_f=T\cup E_f$，$t=|A_f|$。只要 $U\supseteq A_f$ 且抽中了 $T'=T$ 和这个 $f$，整份样本就能恢复。因此 $f$ 对折扣总量的贡献至少为

$$
q_T(f)\sum_{A_f\subseteq U\subseteq S}(z/2)^{|U|}
=q_T(f)(z/2)^t(1+z/2)^{m-t}.
$$

这里 $q_T(f)$ 表示一个输出函数的点质量。每个 $f$ 单独计数后再求和，完全不要求不同输出犯相同的错误。对 $0<z\le1$ 和 $t\le k+e$，由 $(z/3)(1+z/2)\le z/2$ 可把后面的因子下界为 $(z/3)^{k+e}(1+z/2)^m$。于是

$$
F_S(q',z)\ge(z/3)^{k+e}(1+z/2)^m\Pr_{q_T}(|E_f|\le e).
\tag{4}
$$

令 $j=\lfloor m/k\rfloor$。因 $(z/3)(j+2)\le1+jz/2\le(1+z/2)^j$ 且 $jk\le m$，式 (4) 至少为 $(z/3)^{2k+e}$。这一张 $q'$ 对所有折扣同时有效。见[子集求和](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRatePadding.lean)、[错误事件](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateThreshold.lean)、[corrected_hit](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateAccuracy.lean)、[boosted](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateCorrection.lean) 和 [Relaxed.uniform](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRatePowerLaw.lean)。

在 $B$ 的测试折扣上，$z\le1/3$，故 $z/3\ge z^2$。得到 $B(4k+2e)$，再用[单份压缩定理](SC06OneShot.md)即得 (1)。将第 2 节再用一次就有 $A(k,e)\Rightarrow K(64(2k+e))$。见 [Relaxed.covered、Relaxed.exact、Relaxed.size](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateTest.lean)。

## 5. 构造时可以固定精度

在 $W(k,l)$ 中，把量词顺序改成对每个整数 $D\ge2$ 分别存在一张表 $q^{(D)}$，记为 $W_{\rm sep}(k,l)$。对固定的 $D$，表仍须同时服务所有样本和所有权重。令 $r\ge\max(k,l+2)$，则

$$
W_{\rm sep}(k,l)\Longrightarrow A(r,r).
$$

用第 2 节的方式混合各表，令 $i=D-2$。第 $D$ 张表的份额至少是 $D^{-2}$。只需保留 $i\le2|X|$ 的项。给定非空 $S$ 后，在证明中选 $D=2+\lfloor m/r\rfloor$，使用均匀权重。这样一条消息的混合成功率至少为 $D^{-l-2}\ge D^{-r}$，至多错 $r$ 个点。混合表只接收消息。对任意样本，证明选用的尺度一定落在保留范围内。见 [pool_near、Tunable.relaxed、Tunable.size](../proofs/SC06-seed-research/05-prior-law/SampleCompressionRateConversion.lean)。

因此可以对每个固定精度分别给出构造，点数和概率指数的上界须对所有精度一致。通过 $A(r,r)$ 还能得到 $K(192r)$，从而得到统一的 $W(192r,1536r)$。如果只关心单份压缩，在 $|X|\le2^{2^b}$ 时直接得到 $16(36r+b+10)$，无需经历后两次转换。

## 6. 联合压缩率与剩下的两步

这节对 $\rho$ 的上界使用[纸面极限公式](SC06PowerRate.md)。记 $C(z)=\max_q\min_S F_S(q,z)$。若 $A(k,e)$ 成立，第 4 节给出 $C(z)\ge(z/3)^{2k+e}$。在 $0<z\le1/2$ 时，$z/3\ge z^3$。在 $1/2\le z<1$ 时，可在消息上的点照抄，其余输入各自独立抛公平硬币。这样每份样本的折扣量为 $(z+1/2)^m\ge1$，空样本给出 $C(z)=1$。这里用到了允许类外解码。

所以 $\rho=\sup_{0<z<1}\log C(z)/\log z\le3(2k+e)$。分别取 $e=0$ 和 $e=k$ 得 (2) 的两个上界。令 $r=\lfloor\rho\rfloor+1$，按下确界的定义存在正整数 $n$ 使 $k_n\le rn$。结合 (1) 就有 $k_*\le32r$，且 $W(k_*,8k_*)$ 直接给出 $W(8k_*,8k_*)$。

**下一步有两个独立问题。**

1. 对任意 VC 维不超过 $d$ 的有限类，能否在给定任意整数 $D\ge2$ 后，构造一张表，使每份加权样本都能用 $O(d)$ 个点，让错误率至多 $1/D$ 的函数占到 $D^{-O(d)}$ 的质量？表可依赖于 $D$，常数必须独立于 $D$ 和类的大小。只解决某一个固定精度仍不够。
2. 即使有这样的概率保证，如何把单份确定性压缩上界中的域大小项去掉？现有证明同时处理所有样本时付出了这一项。之前的[固定先验方法](SC06WeightedPriorTailNotes.md)允许用一个更强的条件解决单份问题。它要求对给定样本有一个固定种子可应对所有权重，而本篇的 $W$ 允许种子随权重改变。这两层量词不能直接交换。

以上结果仅限所列模型和范围，不对首创性作判断。
