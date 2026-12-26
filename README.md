# Linear Sample Compression / 线性样本压缩猜想

**一般线性猜想仍然开放。** 本仓库复验了任意定义域上的二次上界与辅助信息消除定理，并研究有限类压缩、联合编码和弱候选池。

**The general linear conjecture remains open.** This independent research project contains Lean proofs, finite certificates and mathematical notes on labeled sample compression.

[研究记录](docs/RESEARCH_LOG.md) · [Lean 证明索引](proofs/README.md) · [有限实验](experiments/README.md) · [核验范围](audit/README.md)

本项目与 [Goldbach 研究提案 #13910](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/13910) 有关。数学证明、形式化代码、精确有限反例及实验均按研究阶段整理。

## 研究目标 / Problem

设 H 是 VC 维数不超过 d 的二元概念类。对任意可实现的有限无序标记样本 S，寻找固定编码器和解码器，使编码器保留 S 的至多 C·d 个标记点，解码器仅使用该子集即可恢复 S 的全部标签。不允许额外的比特、顺序或原样本长度；允许解码器输出 H 之外的假设。

The universal target is the Lean declaration [LinearSampleCompression](proofs/SC01-model/SampleCompression.lean).

## 从哪里开始 / Reading guide

| 研究问题 | 已得到的结果 | 适用范围 |
|---|---|---|
| [选点顺序会影响压缩吗？](docs/SC06PriorityGap.md) | 在五个输入的例子上，普通方案恰需两点，固定优先级恰需三点。 | 该差距针对固定优先级规则。 |
| [有限类能压到多少点？](docs/SC06Exchange.md) | 当分类器数 $N\le 2^{dt^2}$ 时，至多保留 $38dt$ 个点。 | 预算依赖分类器数。 |
| [多份样本一起编码有什么帮助？](docs/SC06OneShot.md) | 从任意有限份联合方案得到单份方案。 | 转换开销仍含规模的双对数项。 |
| [能否只检查有限种样本长度？](docs/SC06Resampling.md) | 对固定有限类和正整数预算，剩余的加权检验可化为有限组线性规划。 | 检验数依赖给定的类和预算。 |

## 阶段进度 / Status

| 阶段 | 内容 | 状态 |
|---|---|---|
| [SC01](proofs/SC01-model/) | 问题的 Lean 模型与组合等价形式 | 已验证 |
| [SC02](proofs/SC02-vc-one/) | VC≤1 的单点压缩 | 已验证 |
| [SC03](proofs/SC03-compactness/) | 有限域到任意域的紧致性 | 已验证 |
| [SC04](proofs/SC04-quadratic/) | 任意域 O(d²) 上界，接入 Li 的原始证明 | **已验证，无条件** |
| [SC05](proofs/SC05-no-side-information/) | k 个样本点 + b 比特转换为 ≤9k+3b+3 个点 | **已验证，无条件** |
| [SC06](proofs/SC06-seed-research/) | 线性种子构造、固定学习器与先验分布 | **一般情形仍开放** |

SC04–05 是对已发布工作的复现与模型适配，不主张新颖性或优先权。原始联合复验记录与作者归属见 [SC04/05 审计](audit/SC04-pinned/SC04ReplayProvenance.md)。

## SC06 研究笔记

### 联合压缩、加权预测与重采样

- [一份训练分布、无序重采样与有界长度检验](docs/SC06Resampling.md) 已由 Lean 验证。对任意输入域、$d\ge1$，一对固定的编码器与解码器可精确恢复每份可实现样本。只要 $|S|\le d\,2^t$，就至多发送 $16(384dt+d)+2$ 个点，对所有正整数 $t$ 同时有效。对任意概率权重，另选同样长度上界的消息，同一个解码器还能把加权错误率降至 $2^{-t}$ 以下或恰好等于该值。它只接收无序子集。另给出固定有限类上联合压缩的有限组线性规划检验及转换界。一般线性猜想仍未解决。

- [随机解码、加权预测与联合压缩率](docs/SC06KeyLaw.md) 给出一组由 Lean 验证的有限转换。若某个联合方案每份平均至多用 $r\ge1$ 个点，则有一张固定随机解码表，对每份非空样本、任意权重、每个整数 $D\ge2$，都能选出至多 $32r$ 个点，使加权错误率以至少 $D^{-256r}$ 的概率不超过 $1/D$。反过来，若点数和概率指数均至多 $r$，且 $|X|\le2^{2^b}$，则有 $16(36r+b+10)$ 点单份确定性压缩。即便按精度分别构造解码表，也只需给概率指数加 2 再取上界。联合压缩率的常数倍比较还用到了纸面极限公式。

- [从联合压缩回到单份样本](docs/SC06OneShot.md) 已由 Lean 验证。若某个正整数 $n$ 满足 $n$ 份独立样本可联合压缩到 $rn$ 点，且输入域大小不超过 $2^{2^b}$，则单份样本可压缩到 $16(6r+b+10)$ 点。若限制的是分类器总数，则允许任意输入域，单份上界为 $16(12r+b+13)$。反向得到一份能使联合成功率指数下降的固定样本分布。

- [多份样本联合压缩的极限与五边形例子](docs/SC06PowerRate.md) 给出有限类独立重复后每份平均最坏点数的极限公式。五边形的普通压缩极限在 $(0.66748,0.66749)$，要求输出属于原类时在 $(0.70159,0.70160)$。60 份一起编码至多 54 点。此项为纸面推导及精确有理数证书，尚未全程形式化。

### 固定优先级、局部障碍与有限类上界

- [五边形与固定优先级预算](docs/SC06PriorityGap.md) 给出一个 VC 维为 2、普通压缩恰需 2 点、固定优先级恰需 3 点的十行例子。固定优先级的最小预算对独立乘积精确相加。因此对任意 $n\ge1$，存在 VC 维为 $2n$、普通压缩至多 $2n$ 点、固定优先级恰需 $3n$ 点的类。

- [递归带权测试的局限与四点压缩](docs/SC06ExchangeDepth.md) 对任意预定深度，构造 VC 维至多为 2、可压缩到 4 点的类，同时通过该深度及以下的全部递归带权与星形测试。另给出基于同一输入集上自适应树深度的压缩充分条件。

- [局部分裂、递归星形与带权删点](docs/SC06Zone.md) 给出任意输入域上的条件性 $58d$ 点上界。压缩失败要求同一区域同时出现大星形和大量标记，且另有递归与带权必要条件。VC 维为 2 的例子说明局部充分条件有额外限制。

- [有限类的压缩上界与子样本替换](docs/SC06Exchange.md) 对任意输入域上的 N 个二元分类器，若 VC 维至多为 d 且 $N\le2^{dt^2}$，就有 $38dt$ 点普通压缩。有限输入域大小为 n 时还得到 $O(d\sqrt{1+\log(n/d)})$ 上界，其中 $1\le d\le n$。证明给出固定优先级方案、有限替换过程与任意局部候选表的必要下界。

### 组合规则与递归构造

- [固定依赖关系下的最坏 VC 维与压缩大小](docs/SC06SupportRank.md) 给出只依赖输入、活动坐标和局部预算 r 的参数 Dᵣ。局部 VC 维至多为 r 时，组合 VC 维的最大值介于 Dᵣ/64 与 8Dᵣ 之间。局部可压缩到 r 点时，组合所需普通压缩大小的最大值介于 Dᵣ/384 与 124Dᵣ 之间。相同依赖关系的两个具体模型可以分别有 VC 维 1 和 n。

- [独立测试与全定义布尔组合类](docs/SC06ProbeCompression.md) 证明满足独立测试和候选数量条件时，局部可压缩到 r 点的分类器组合可以普通压缩到 120rd 点。对任意重叠的坐标相等性查询，若所有比较值可用、值域至少有三种符号且规则区分零次与任意单次命中，就得到 120d 点上界。

- [分块样本与任意全定义补全](docs/SC06HiddenBlock.md) 证明了一族部分样本的精确压缩大小。块长充分大时，它等于各诱导子图的最大支配数。任何实现每块恰有一个正例的那些样本的全定义类，VC 维也至少为这个数。由此得到这族样本的普通 d 点压缩。

- [递归路径中的样本点复用](docs/SC06PathReuse.md) 给出有递归见证时的 2d 点方案。图关联类表明，固定数量的有界成本树无法覆盖所有 VC 维至多为 2 的类。

- [单点递归的无界预算](docs/SC06PivotDepth.md) 给出 VC 维至多为 2 的四分支递归类。即使每一步可重新选择坐标和付费标签，指定规则仍可能需要任意高预算。相同类有显式的两点无序压缩。

- [打散集匹配与种子总数下界](docs/SC06ShatteredHall.md) 证明两两冲突的有限样本总能匹配到不同的无标签打散集。另有一族可用 d 点压缩的例子，在固定剩余树深度下，需要至少常数倍的 N^(2^d−1) 种种子位置，N 为分类器总数。

- [种子恢复与方格反例](docs/SC06StableGrid.md) 给出交封闭类与可压缩类合取的 d+m 点方案。即使基准任意选择，固定数量查询也未必能让分歧区域上的相容类降低 VC 维或限制决策树深度。反例针对这一证明路线。

- [单一大小的子集检验、树刻画和阈值乘积下界](docs/SC06Shell.md) 已通过 Lean 验证。任意权重先验条件下的压缩上界降为 12(r+⌊11B/5⌋)+3。树刻画把一般问题归结为给部分样本选种子，阈值乘积说明任何固定剩余树深度下都可能需要 d 个种子点。

### 弱候选池、学习器与先验分布

- [弱候选池及有限反例](docs/SC06CommonSubseedNotes.md) 研究公共种子、固定排序与多代表列表。
- [正规一致学习器与下一步](docs/SC06ProperLearnerPlan.md)：稀疏类 3d 最优种子、VC2 线型类有界交叠、指数候选支撑下界。
- [先验与 KL 半径](docs/SC06PriorLawNotes.md)：如果固定种子先验的弱分布 KL 半径为 B 比特，则只需 ≤6B 个纠错点；给定 r 个种子点，无辅助信息压缩上界为 15(r+6B)+3。**一般线性先验构造尚未完成。**
- [先验构造的新结果](docs/SC06PriorConstructionNotes.md)：克隆均匀先验反例、分组修复、六行 VC2 的一点评价零半径压缩与有限类混合。

- [结构分解新一轮](docs/SC06StructuralDecompositionNotes.md)：同类异或线性压缩、固定元数布尔组合、交封闭精确压缩及两种分解障碍。

- [环境超类覆盖反例及替代机制](docs/SC06AmbientCoverObstruction.md)：即使允许任意签名与不计域大小的有限覆盖数量，线性 VC 环境交封闭覆盖仍不成立；同一反例类有一次种子的小候选池。

- [自适应局部纤维及 CUDA 搜索](docs/SC06AdaptiveFiberNotes.md)：单点候选池拼接、多点无序拼接、纯 VC 降维障碍与 128 个 VC2 类的 CUDA 正例。

- [SC06-S 通用次平方攻关](docs/SC06SubquadraticNotes.md)：末段固定误差余量的次平方预算、稀疏价格传递，以及多分支低熵容量对廉价共用价格的反例。

- [严格线性下界与自适应 KL 先验](docs/SC06LinearLowerAndAdaptivePrior.md)：排除通用小 o(d)，并允许加权局部组件、无序键和分布式后验联合形成弱预测。

- [加权先验尾部条件](docs/SC06WeightedPriorTailNotes.md)：任意权重的高正确率尾部充足即推出全局弱先验，反向界及均匀子集与任意权重的 VC2 分离。

- [联合降维与有限多重集尾部检验](docs/SC06JointDescentNotes.md)：有限权重检验、精确 13 点重复计数、联合见证覆盖及单步降维障碍。

- [共享先验精确求解及 proper 种子—比特下界](docs/SC06SharedTailSynthesis.md)：八、九坐标精确权重判据、一点一比特共享先验、零种子一热类、一般容量下界。

## 仓库目录 / Layout

| 目录 | 用途 |
|---|---|
| [proofs/](proofs/) | 按 SC01–06 阶段归档的 Lean 证明；SC06 再按方向细分 |
| [docs/](docs/) | 数学证明说明、研究计划、完整研究记录 |
| [experiments/](experiments/) | 可复现的精确有限搜索和证书检查 |
| [audit/](audit/) | 固定版本复验日志和 SAT/UNSAT、整数证书 |
| [proofs/replay_manifest.json](proofs/replay_manifest.json) | 唯一的本地 Lean 依赖重放顺序 |

根目录保留固定 toolchain、Mathlib manifest、下载与复验入口。旧的三份研究笔记链接也保留跳转页。可使用 python tools/check_layout.py 检查完整的证明清单、固定哈希和文档链接。

## 如何复验 / Reproduction

### Lean 4.36.0 本地套件（SC01–03、SC05、SC06）

需要 Git、Python 3.10+、elan。首次运行：

    lake exe cache get
    python fetch_upstream.py
    python replay_sc06.py

在已有 Lean/Mathlib 环境中：

    python replay_sc06.py --lean-project /path/to/lean-project --upstream-dir /path/to/SC05-source

仅复验本地 SC05 接口及其基础依赖可使用 python replay_sc06.py --through SC05。Windows PowerShell 也可使用根目录的 ReplaySC06.ps1、ReplaySC05Upstream.ps1。原始 SC05 文件由下载脚本验证 SHA-256 后读取，不在仓库中重新分发。Lean 重放按照 manifest 合并声明，做已记录的机械 API 兼容处理，并使用 -DwarningAsError=true。源文件的目录是研究归类，而非额外的 Lean 命名空间；以重放脚本为正式检验入口。

[最新完整重放记录](audit/SC06/logs/SC06-local-replay.log)（无 sorryAx）。

### SC04 固定原始版本（Lean 4.30.0 / Linux）

    bash ReplaySC04Pinned.sh

该脚本核验 Li 原始档案、Zhou–Rong–Lin 原始源文件及项目适配文件的哈希，使用原始环境重放。已验证的 166 模块日志与本项目无条件二次定理见 [SC04 审计目录](audit/SC04-pinned/)。本地快照的 Mathlib 版本与原始 SC04 环境分开固定。

### 有限实验

    python experiments/verify_all.py

此命令无需求解器，独立检查已保存的有限证书。若要重新求解有限问题：

    python -m pip install -r experiments/requirements.txt

详细命令和各证书的语义见 [实验说明](experiments/README.md)。

## 主要来源 / References

- S. Floyd and M. Warmuth, *Sample Compression, Learnability, and the Vapnik–Chervonenkis Dimension*, [DOI](https://doi.org/10.1007/BF00993552).
- S. Moran and A. Yehudayoff, *Sample Compression Schemes for VC Classes*, [arXiv](https://arxiv.org/abs/1503.06960).
- Qiaoshu Li, *Entropy estimates for sample compression in binary concept classes*, [Zenodo v1.0.0](https://doi.org/10.5281/zenodo.25236907).
- Jianghong Zhou, Hao Rong, Chen Lin, *Length-Sensitive Sample Compression for Finite VC Classes*, [arXiv:2612.25653v1](https://arxiv.org/abs/2612.25653v1).
- Yang Cai et al., *Near-Quadratic Sample Compression for All VC Classes*, [arXiv:2611.25011v1](https://arxiv.org/abs/2611.25011v1).

更多出处与结果边界见 [完整研究记录](docs/RESEARCH_LOG.md)。本站记录 AI 辅助数学研究与形式化进展，不代表外部接受或一般猜想已解。
