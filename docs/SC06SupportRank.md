# SC06 固定依赖关系下的最坏 VC 维与压缩大小

## 1. 结果与量词

设输入域 $X$ 任意，因子集 $I$ 有限，每个输入 $x$ 只允许读取 $E_x\subseteq I$ 中的标签。给定局部二元类 $G_i$ 和每个输入上的布尔门 $g_x$，得到一个全定义概念类

$$
\mathcal M(E,g,G)=
\left\{x\mapsto g_x\big((f_i(x))_{i\in E_x}\big)\ \middle|\ f_i\in G_i\right\}.
$$

每个 $f_i$ 在整个输入域上固定。门也预先固定，同一模型内的不同假设共用它们。Lean 将不活动的坐标填为 false，与只读取活动坐标等价。

固定 $X,I,E$ 和整数 $r\ge1$。记 $k(H)$ 为普通标记样本压缩所需的最少点数。解码器只接收原样本的无序带标签子集，允许输出类外预测。定义两个最坏值，每一行都对满足该行条件的所有局部类与所有门取最大值。

| 量 | 对每个局部类的要求 | 上下界 |
|---|---|---|
| $V_r=\max \operatorname{VC}(\mathcal M)$ | $\operatorname{VC}(G_i)\le r$ | $D_r/64\le V_r\le8D_r$ |
| $K_r=\max k(\mathcal M)$ | $k(G_i)\le r$ | $D_r/384\le K_r\le124D_r$ |

下界甚至在局部类同时满足两种条件时成立。两种最大值分别取，压缩器可以依赖具体的模型。结论也可写成

$$
V_r\le3072K_r,\qquad K_r\le7936V_r.
$$

这里的 $D_r$ 只取决于 $E$ 和 $r$。它允许不同输入读取任意重叠的因子，无需额外查询，也无需假设局部类有限。对于一个具体模型 $H$，不能直接将上式的 $V_r$ 换成 $\operatorname{VC}(H)$。第 6 节给出差距任意大的例子。

Lean 入口为 [extremal](../proofs/SC06-seed-research/05-prior-law/SampleCompressionSupportExtremal.lean) 和 [transfer](../proofs/SC06-seed-research/05-prior-law/SampleCompressionSupportPartition.lean)。命名空间为 SampleCompression.SeedResearch.Support。形式化用“对所有模型的共同上界”表示最坏值。两个目标量都有有限上界，常数类给出非空的候选集。

## 2. 怎样从输入关系计算参数

每个因子 $i$ 拆出 $r$ 个副本。对每对 $x,i$ 选一个编号 $a(x,i)\in[r]$，使输入 $x$ 读取

$$
B_x=\{(i,a(x,i)):i\in E_x\}.
$$

编号可以随输入变化，一个分配必须同时用于下面的所有子集。对有限集 $T$ 和副本 $j$，写 $n_j(T)=|\{x\in T:j\in B_x\}|$。若 $S$ 满足

$$
\forall T\subseteq S,\qquad 2^{|T|}\le\prod_j(1+2n_j(T)),
\tag{1}
$$

就称 $S$ 对这个分配满足计数条件。$D_r$ 是在所有分配和所有满足条件的有限集上取到的最大 $|S|$。有限域可以直接枚举，证明无需高效计算这个参数。

即使 $X$ 无限，令 $m=r|I|$，仍有 $D_r\le(2m+3)^2$。若能取到大小 $t^2$ 的子集，其中 $t=2m+3$，则由 (1) 得 $2^{t^2}\le(1+2t^2)^m\le2^{(2+2t)m}$，与 $t^2>(2+2t)m$ 矛盾。Lean 用所有共同上界中的最小自然数定义 rank。空集满足 (1)。

当 $r=1$ 时，每个输入的选择唯一。局部 VC 维至多为 1 时，在 $n$ 个点上只有至多 $n+1$ 种标记。若组合打散 $S$，对每个 $T\subseteq S$，各因子的标记数相乘至少是 $2^{|T|}$。因此这时有更强的 $V_1\le D_1$。同一情形还有 $K_1\le64D_1$，见 [upper](../proofs/SC06-seed-research/05-prior-law/SampleCompressionSupportUniform.lean) 和 [compress](../proofs/SC06-seed-research/05-prior-law/SampleCompressionSupportCompression.lean)。

## 3. 从一个计数条件构造高 VC 维的模型

先在有限域上固定满足 (1) 的 $S$ 和一个分配。记 $s=|S|$，取 $q=4(s+2)$。对每个副本独立地将输入点和 $q$ 个标记放进一个均匀随机排列。每个标记给出一个阈值分类器，点在标记之前时输出 1。同一副本的所有阈值构成 VC 维至多为 1 的类。

在一个副本上独立抽取两个标记，允许重复。它们在指定的 $t$ 个点上完全一致的概率记为 $\alpha_t$，概率同时对排列与标记选择取平均。两个标记若不同，则它们在保留这些点与两个标记的相对顺序中必须相邻。由对称性，

$$
\alpha_t\le \frac1q+\frac2{t+2},\qquad
\alpha_t^4(1+2t)\le1.
$$

第二式在 $t=0$ 时用 $\alpha_0=1$。在 $t\ge1$ 时用 $\alpha_t(t+2)\le9/4$，将 $t=1$ 单独处理。证明见 [moment_le](../proofs/SC06-seed-research/05-prior-law/SampleCompressionSupportOrder.lean)。

现在给每个输入独立均匀地抽取一张布尔真值表。两个局部标签向量相同时门的输出一定相同，不同时相同概率为 $1/2$。将两组独立阈值选择在整个 $S$ 上得到相同输出的概率记为 $P$，此处先固定排列和布尔门。展开各点乘积，再对排列和门取平均，得到

$$
\mathbb E P
=2^{-s}\sum_{T\subseteq S}\prod_j \alpha_{n_j(T)}
\le 2^{-s}\sum_{T\subseteq S}(27/32)^{|T|}
=(59/64)^s.
$$

不等式使用 (1) 与 $(27/32)^4\ge1/2$。因此能固定一组排列和门，使 $P\le(59/64)^s$。证明见 [formula 与 collision_witness](../proofs/SC06-seed-research/05-prior-law/SampleCompressionSupportCollision.lean)。

若输出有 $M$ 种不同的标记，各自概率为 $p_\ell$，则 $1=(\sum p_\ell)^2\le M\sum p_\ell^2=MP$。另一方面，VC 维至多为 $d$ 时，Sauer 计数给出

$$
M\,64^s\le 65^s\,64^d.
$$

具体地，标记数至多为打散子集的个数。对每个打散子集 $U$，有 $64^s\le64^{s-|U|}64^d$。再把求和范围扩大到所有子集即可。合并得到 $4096^s\le3835^s64^d$。因为 $4096^{64}>64\cdot3835^{64}$，所以 $s\le64d$。证明见 [collision_vc](../proofs/SC06-seed-research/05-prior-law/SampleCompressionSupportTrace.lean)。

每个因子依据编号 $a(x,i)$ 把输入分成 $r$ 份，每份使用对应副本的阈值。局部 VC 维至多为 $r$，因为每份最多打散一点。每份也最多保留一点，解码时可从输入本身读出所属部分。给定 $x$，原布尔门可以把各标签放回指定副本再计算。于是上述模型同时满足局部 VC 与局部压缩限制。无限域的情形可先在 $S$ 上构造，再把局部函数在域外补为 0。

最后，任何能普通压缩到 $k$ 点的类都有 VC 维至多 $6k$。将解码器限制在打散集上，重编号后使用[完整立方体下界](../proofs/SC06-seed-research/05-prior-law/SampleCompressionLinearLower.lean) 即可。因此 $D_r\le64V_r$ 且 $D_r\le384K_r$。

## 4. 从副本得到对所有样本通用的权重

写 $D=D_r$。取有限集 $F$，另取副本分配和权重 $z_j\ge1$，要求

$$
\prod_j z_j\le4^{|F|},\qquad
2^{|T|}\le\prod_j\min(z_j,1+2n_j(T))
\quad (T\subseteq F).
\tag{2}
$$

空集和全 1 权重可行。由 (1) 有 $|F|\le D$，故可取基数最大的可行 $F$。对每个因子定义 $w_i=\min_b z_{(i,b)}$。于是

$$
\left(\prod_i w_i\right)^r\le4^D,
\qquad \sum_{i\in E_x}\frac1{w_i}<\frac12\quad(x\notin F).
\tag{3}
$$

第二式是关键。若某个新点 $x$ 的和为 $c\ge1/2$，只把它的活动坐标分配给各自权重最小的副本，原有各点的分配保持不变。对这批副本令 $u_j=1/(cz_j)$，其余取 0。现在 $\sum_j u_j=1$，新权重 $z'_j=z_j(1+u_j)$ 每项最多增加 2，且

$$
2\le\prod_j(1+u_j)\le4.
$$

左侧由展开得到。右侧由 $(1+u)(1-u/2)^2\le1$ 和 $\prod_j(1-u_j/2)\ge1-\sum_j u_j/2=1/2$ 得到。对旧子集，(2) 仍成立。对包含新点的子集，相应的 $1+2n_j$ 增加了 2，所以每个截断因子至少变为原值的 $1+u_j$ 倍。乘积至少翻倍，仍满足 (2)，与最大性矛盾。详见 [Certificate.extend](../proofs/SC06-seed-research/05-prior-law/SampleCompressionSupportRank.lean) 与 [prices](../proofs/SC06-seed-research/05-prior-law/SampleCompressionSupportCopies.lean)。

## 5. 从同一组权重推出两种上界

### 5.1 只假设局部 VC 维至多为 r

若组合打散 $S$，令 $T=S\setminus F$。记 $n_i$ 为 $T$ 中读取 $i$ 的点数。与第 3 节的加权 Sauer 计数相同，取权重 $w_i^2$，局部标记数至多为

$$
w_i^{2r}(1+w_i^{-2})^{n_i}.
$$

对 $x\in T$，由 (3) 知每个活动因子有 $w_i>2$，所以 $\sum_{i\in E_x}w_i^{-2}\le1/4$。对非负 $a_i$，归纳可得 $\big(\prod_i(1+a_i)\big)(1-\sum_i a_i)\le1$。从而每个输入贡献的乘积至多为 $4/3$。交换乘积顺序得到

$$
2^{|T|}\le16^D(4/3)^{|T|}.
$$

因 $(3/2)^7>16$，有 $|T|\le7D$。加上 $F$ 中至多 $D$ 个点，得到 $V_r\le8D$。证明见 [copies_upper](../proofs/SC06-seed-research/05-prior-law/SampleCompressionSupportGrowth.lean)。

### 5.2 只假设局部有普通 r 点压缩

置 $b=\lfloor2D/r\rfloor$。由 (3) 得 $\prod_i w_i<2^{b+1}$。若 $b=0$，剩余输入不可能有活动因子，可以直接使用全 1 权重。若 $b\ge1$，则 $\prod_i w_i\le4^b$。两种情形都可使用如下同一估计。

1. 每个剩余活动因子的权重至少为 2，所以一共至多有 $2b$ 个。对每个局部分类器，在它读取的样本点上使用局部标签进行压缩。保留各局部方案使用过的输入的并集 $K$，配上原样本的最终标签。并集至多有 $2rb$ 个点。
2. 解码器暂时还不知道哪些局部标签属于哪个因子。在 $K$ 内，第 $i$ 个因子有 $n_i$ 个可读点。枚举至多 $r$ 个元素的局部带标签子集，候选集来自 $2n_i$ 个点标签对。允许枚举多余候选。记局部解码候选数为 $A_i$，令 $m_i=\lfloor w_i\rfloor$，$L_i=1+\lfloor\log_2 m_i\rfloor$。由[子集计数](../proofs/SC06-seed-research/05-prior-law/SampleCompressionProbeAlphabet.lean) 得

$$
\lceil\log_2 A_i\rceil
\le(2L_i+1)r+1+2n_i/m_i^2.
$$

3. 对活动因子有 $\sum_i L_i\le4b$。又因 $m_i^2\ge w_i$，由 (3) 交换求和得 $\sum_i2n_i/m_i^2\le |K|$。合计至多 $14rb$ 比特就能选出相容的局部候选组合。没有出现在 $K$ 上的因子至多有一个候选。
4. 由 SC05 消除比特，剩余样本需要至多 $9(2rb)+3(14rb)+3=60rb+3$ 点。再将原样本中落在固定 $F$ 内的点直接传送。由 $rb\le2D$，当 $D\ge1$ 时总数至多 $124D$。$D=0$ 时无需传任何点或比特。

见 [Cheap.pay](../proofs/SC06-seed-research/05-prior-law/SampleCompressionSupportRate.lean)、[restore](../proofs/SC06-seed-research/05-prior-law/SampleCompressionSupportCompression.lean) 和 [compress_copies](../proofs/SC06-seed-research/05-prior-law/SampleCompressionSupportCopies.lean)。

## 6. 为什么还不能推出一般线性猜想

取 $n\ge1$ 个输入。设因子有 $n+1$ 个，编号为 $\star,1,\ldots,n$。每个输入都读取所有因子，每个局部类都是常零和常一这两个函数。于是每个假设对应一个固定向量 $z$。

- 第一种门在每个输入上都输出所有位的合取。整个类恰好包含两个常数函数，VC 维为 1。
- 第二种门在 $z_\star=0$ 时输出 $z_x$，在 $z_\star=1$ 时输出 $\neg\bigwedge_{i=1}^n z_i$。固定 $z_\star=0$ 就能打散所有 $n$ 个输入。

两种门在每个输入处都真正依赖每个坐标。将全 1 向量的任意一位改为 0，两个门的输出各自都会翻转。相同的局部类和依赖关系在这里给出 $D_1=n$，具体模型的 VC 维却可以相差 $n$ 倍。Lean 证明见 [gates 与 gap](../proofs/SC06-seed-research/05-prior-law/SampleCompressionSupportGap.lean)。

这排除了只凭活动坐标和局部预算，就为每个模型证明 $D_r=O(\operatorname{VC}(\mathcal M))$ 的路线。第一种门只需保留一个样本点。这个例子并未给出线性样本压缩猜想的反例。

要用本结果解决一般猜想，一个充分条件是对任意 VC 维为 $d$ 的类，找到一个包含它的组合模型，其局部类可压缩到 $r$ 点且 $D_r=O(d)$。直接把原类当作唯一局部类会重新遇到原问题。另一条可能的路线是利用具体布尔门，只计入能在同一批输入上区分的局部候选组合。两条路线目前都缺少一般证明。
