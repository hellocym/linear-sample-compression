# SC06 用子样本替换证明有限类的压缩上界

## 1. 结果

设 $H$ 为任意输入域 $X$ 上由 $N$ 个二元分类器组成的类，$\operatorname{VC}(H)\le d$。记 $k(H)$ 为普通标记样本压缩所需的最少点数。编码器只可保留原样本中的无序带标签子集，解码器可以输出类外预测。下文的整数参数均非负。

**定理**　对任意 $r,L$，

$$
N\le 2^{rL}\quad\Longrightarrow\quad k(H)\le 32dr+6L.
$$

特别地，取 $r=t,\ L=dt$ 得

$$
\boxed{N\le 2^{dt^2}\quad\Longrightarrow\quad k(H)\le 38dt.}
$$

当 $N\ge2,d\ge1$ 时可取 $t=\lceil\sqrt{\log_2(N)/d}\rceil$，从而上界为 $O(d+\sqrt{d\log N})$。当 $N\le 2^{d^2}$ 时得到 $38d\lceil\sqrt d\rceil$，即这个规模范围内的 $O(d^{3/2})$ 界。若 $N\le1$ 或 $d=0$，零点压缩即可。常数未优化。

对于有限输入域，设 $n=|X|$。若 $n\le d2^a$ 且 $a+2\le t^2$，则也有 $k(H)\le38dt$。当 $1\le d\le n$ 时可取 $a=\lceil\log_2(n/d)\rceil$，上界为 $O(d\sqrt{1+\log(n/d)})$。所用的计数为

$$
N\le m^d(1+1/m)^n\le (4m)^d,\qquad m=2^a.
$$

第一步是加权 Sauer 计数，第二步用 $n\le md$ 与 $(1+1/m)^m\le4$。

Lean 入口为 [size_bound、root_bound、domain_bound](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeBound.lean)。形式化使用整数参数，渐近式由上面的取整得到。没有假定分类器分解、封闭性或独立测试。**结论尚未消除类大小或输入域大小，因而一般线性猜想仍开放。** 这里报告本地推导与验证结果，未作文献优先权判断。

## 2. 把优先级方案的失败转化为封闭条件

先在有限域上工作。固定 $k$，将全部可实现的 $k$ 点样本赋予优先级。原样本若不足 $k$ 点，就全部保留。否则保留一个优先级最高的 $k$ 点子样本 $T$。只要任意两份让同一个 $T$ 达到最高优先级的样本不会在公共输入上给出相反标签，就能解码。

写 $T-p+xb$ 表示删去一个带标签的点 $p$，再加入新输入 $x$ 及标签 $b$。令 $\mathcal F$ 是非空的可实现 $k$ 点样本族。称它满足替换条件，如果对每个 $T\in\mathcal F$，存在一个尚未出现的输入 $x$，使得

1. $T+x0$ 和 $T+x1$ 都可实现。
2. 对每个 $p\in T$ 和 $b\in\{0,1\}$，均有 $T-p+xb\in\mathcal F$。

**没有这样的族就能构造压缩器。** 从全部可实现的 $k$ 点样本开始，每次选一个无法在当前族内执行上述替换的 $T$，将它排为当前最高优先级并移出。若两份原样本让同一个 $T$ 获胜，却在某个输入 $x$ 上给出不同标签，则 $x$ 不在 $T$，而且所有 $T-p+xb$ 都是其中一份原样本的子样本。它们没有一个排在 $T$ 前面，因此移出 $T$ 时仍全都在场，矛盾。解码时只需检查是否有让 $T$ 获胜的样本在待预测点上标真。

反过来，在满足替换条件的族里选优先级最高的 $T$。两份扩展 $T+x0,T+x1$ 都让它达到最高优先级，无法满足上述要求。这里精确刻画的是要求所有最高优先级候选都可安全使用的方案。其他压缩方法仍可能成功。Lean 见 [priority_iff 与 compress](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeOrder.lean)。

## 3. 同一个分布同时平衡全部乘积

假设存在满足替换条件的族。对每个状态 $T$ 固定一个允许的新输入 $x(T)$。当 $k>0$ 时，均匀随机删除一个旧点，再给 $x(T)$ 均匀随机赋予新标签。这个过程存在有理数值的稳定分布 $w$，无需假设从给定起点出发会收敛。

具体地，令 $P$ 为转移次数矩阵，行和为 $2k$。因为 $v\mapsto vP-2kv$ 的像落在坐标和为零的子空间，存在非零有理行向量 $v$ 使 $vP=2kv$。逐坐标取绝对值得 $|v|P\ge2k|v|$，两侧总和相等，故处处取等。归一化即可。Lean 见 [stationary](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeFlow.lean) 与 [Core.flow](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeSlice.lean)。

对任意函数 $f:X\times\{0,1\}\to\mathbb Q$，若每个输入满足 $f(x,0)+f(x,1)=2$，则对任意输入子集 $D$ 有

$$
Z_D(T)=\prod_{(x,b)\in T,\ x\in D}f(x,b),\qquad
\mathbb E_{T\sim w} Z_D(T)=1.
\tag{1}
$$

新点因子在两种标签下的均值为 1，稳定性给出 $\mathbb E\sum_{p\in T}(Z_D(T-p)-Z_D(T))=0$。每个输入最多出现一次，因此将求和改写为对 $x\in D$ 删除对应的因子，得到

$$
|D|\mathbb E Z_D=\sum_{x\in D}\mathbb E Z_{D\setminus\{x\}}.
$$

从 $D=\varnothing$ 归纳即得 (1)。Lean 见 [Core.law](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeTrace.lean)。

仅为得到 (1) 的某个分布，还有一个简短的纸面证明。从任意状态出发，按固定顺序逐一删除起初的 $k$ 个点，每次插入一个带独立公平标签的新点，始终保留已经插入的点。最终的乘积恰好来自这 $k$ 次插入。逐步条件期望为 1。这个证明无须稳定性，形式化的版本还保留了转移方程。

对于任意固定预测函数 $g$，取正确时因子为 2、错误时为 0，就得到完全答对的概率为 $2^{-k}$。更一般地，设 $e_g(T)$ 为错误数，对有理数 $z\ge0$ 取两种因子 $2/(1+z)$ 和 $2z/(1+z)$，则

$$
\mathbb E z^{e_g(T)}=((1+z)/2)^k.
$$

比较多项式系数可知错误数服从二项分布。这是 (1) 的纸面推论，后续形式化只需固定的一对因子。上述结论对固定预测函数成立，不要求给定全部输入后标签仍然独立。

## 4. 只花 32d 点就能排除大部分分类器

### 4.1 先找出一个难以预测的状态

为每个 $g\in H$ 定义

$$
W_g(T)=(3/2)^{k-e_g(T)}(1/2)^{e_g(T)}.
$$

由 (1)，每个 $W_g$ 的均值都是 1。于是可以固定一个 $T\in\mathcal F$，满足 $\sum_{g\in H}W_g(T)\le N$。若 $4e_g(T)\le k$ 且 $6L\le k$，就有

$$
W_g(T)^4\ge(27/16)^k\ge(9/8)^{4k},\qquad W_g(T)\ge2^L.
$$

因此在 $T$ 上错误率至多四分之一的分类器总数至多为 $N/2^L$。

### 4.2 消除所有高错误率的分类器

**筛选引理**　设 $d\ge1$，$T$ 非空。可取 $B\subseteq T$，$|B|\le32d$，使每个在 $B$ 上正确的分类器在 $T$ 上的错误率都严格小于四分之一。

证明如下。令 $m=32d$，从 $T$ 独立均匀有放回地抽取两组各 $m$ 个点，分别记为 $u,v$。若结论不成立，对每个 $u$ 都能选一个在 $u$ 上完全正确且总体错误率至少为四分之一的分类器 $g_u$。记它在 $v$ 上的错误次数为 $e_v$，重复抽到的点重复计数，则 $\mathbb E 2^{e_v}\ge (5/4)^m$。

把两组对应位置配对，每对独立以一半概率交换。联合分布不变。先固定交换前的全部点和一种可实现的标记。若交换后的第一组有错，则这份标记得分为零。否则设第二组错误次数为 $e$，得分为 $2^e$。每对中有零个、一个、两个错误时，该对贡献的期望分别为 1、1、0。故一份固定标记的期望得分至多为 1。交换后选出的分类器虽然依赖新第一组，它的得分仍至多为所有不同标记的总得分。

把分类器沿抽样映射拉回到 $2m$ 个位置，VC 维仍至多为 $d$。由加权 Sauer 计数，标记数至多为 $16^d(17/16)^{2m}$。但

$$
(5/4)^{32}>16(17/16)^{64}.
$$

矛盾。将抽到的第一组去重就得到 $B$。Lean 见 [swapped](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangePairs.lean) 和 [net](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeNet.lean)。

合并两步得到 $|H_B|\le N/2^L$，其中 $H_B=\{g\in H:g\text{ 在 }B\text{ 上正确}\}$。这是 [shrink](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeMass.lean)。

## 5. 固定任意部分标签后递推

取任意 $T\in\mathcal F$ 和任意 $B\subseteq T$。定义

$$
\mathcal F_B=\{U\setminus B: U\in\mathcal F,\ B\subseteq U\}.
$$

这是 $H_B$ 上满足替换条件的非空族，状态大小为 $k-|B|$。沿用原状态的新输入，只删除 $B$ 外的点，两种标签仍可实现，所有后继仍保留 $B$。特别是第 4 节找到的 $B$ 可以直接用于下一轮。见 [lock](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeMass.lean)。

若 $k\ge32dr+6L$ 且 $d\ge1$，就能做 $r$ 轮。每轮最多固定 $32d$ 点，候选数至多变为原来的 $2^{-L}$ 倍。最后仍有满足替换条件的状态，因而至少有两个分类器实现两种不同的新标签。这就给出 $N>2^{rL}$。取逆否命题得到第 1 节的上界。

递推只用于证明排除阻碍。压缩器直接使用第 2 节的优先级，不需要传送选中了哪些轮次或筛选点。无限域上，将类限制到任意有限输入集，分类器数量和 VC 维都不会增加。由 [SC03 有限限制紧致性](../proofs/SC03-compactness/SampleCompressionCompactness.lean) 提升为全域方案。该提升保证存在固定的编码器和解码器，不保证无限域上存在同样的有限枚举算法。

## 6. 一个关于一般反例的必要条件

如果任意域上的某个类确实无法压缩到 $k$ 点，则存在有限输入集及其上的替换族 $\mathcal F$。对每个 $T\in\mathcal F$ 和每个 $B\subseteq T$，考虑一个有限候选表 $G$。表中允许使用类外函数。只要求对每个残余状态 $U\in\mathcal F_B$，能选一个尚未在 $U$ 出现的输入，使得两种标签的扩展分别被表中某个函数实现，并且删去 $U$ 的任意一点再加入新标签后仍在 $\mathcal F_B$。输入可以随状态和候选表变化。

设该表的 VC 维至多为 $d'\ge1$，则必须满足

$$
|B|+32d'r+6L\le k\quad\Longrightarrow\quad |G|>2^{rL}.
$$

理由是 $\mathcal F_B$ 本身构成候选表的替换族。取 $G=H_B$ 是一个特例。Lean 见 [Replies 与 reply_core](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeMass.lean) 和 [witness](../proofs/SC06-seed-research/05-prior-law/SampleCompressionExchangeWitness.lean)。

若能证明每个足够大的替换族都存在一组固定标签和一张违反上式的候选表，就能推出线性界。目前没有从 VC 维推出这种候选表的通用构造。仅凭有限类定理，仍然允许固定 VC 维而分类器数量任意增长。
