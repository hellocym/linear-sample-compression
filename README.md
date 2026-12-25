# Linear Sample Compression / 线性样本压缩猜想

**研究状态：一般线性猜想尚未证明。** 已严格复验任意定义域上的二次上界与无辅助信息转换；当前主攻 SC06 的线性种子构造。This is an independent research repository, not an accepted proof of the open conjecture.

本项目与 [Goldbach 研究提案 #13910](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/13910) 有关。数学证明、形式化代码、精确有限反例及实验均按研究阶段整理。

## 研究目标 / Problem

设 H 是 VC 维数不超过 d 的二元概念类。对任意可实现的有限无序标记样本 S，寻找固定编码器和解码器，使编码器保留 S 的至多 C·d 个标记点，解码器仅使用该子集即可恢复 S 的全部标签。不允许额外的比特、顺序或原样本长度；允许解码器输出 H 之外的假设。

The universal target is the Lean declaration [LinearSampleCompression](proofs/SC01-model/SampleCompression.lean).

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

## SC06 当前研究

- [弱候选池及有限反例](docs/SC06CommonSubseedNotes.md)：公共种子、固定排序与多代表列表。
- [正规一致学习器与下一步](docs/SC06ProperLearnerPlan.md)：稀疏类 3d 最优种子、VC2 线型类有界交叠、指数候选支撑下界。
- [最新：先验与 KL 半径](docs/SC06PriorLawNotes.md)：如果固定种子先验的弱分布 KL 半径为 B 比特，则只需 ≤6B 个纠错点；给定 r 个种子点，无辅助信息压缩上界为 15(r+6B)+3。**一般线性先验构造尚未完成。**
- [先验构造的新结果](docs/SC06PriorConstructionNotes.md)：克隆均匀先验反例、分组修复、六行 VC2 的一点评价零半径压缩与有限类混合。

- [结构分解新一轮](docs/SC06StructuralDecompositionNotes.md)：同类异或线性压缩、固定元数布尔组合、交封闭精确压缩及两种分解障碍。

- [环境超类覆盖反例及替代机制](docs/SC06AmbientCoverObstruction.md)：即使允许任意签名与不计域大小的有限覆盖数量，线性 VC 环境交封闭覆盖仍不成立；同一反例类有一次种子的小候选池。

- [自适应局部纤维及 CUDA 搜索](docs/SC06AdaptiveFiberNotes.md)：单点候选池拼接、多点无序拼接、纯 VC 降维障碍与 128 个 VC2 类的 CUDA 正例。

- [SC06-S 通用次平方攻关](docs/SC06SubquadraticNotes.md)：末段固定误差余量的次平方预算、稀疏价格传递，以及多分支低熵容量对廉价共用价格的反例。

- [严格线性下界与自适应 KL 先验](docs/SC06LinearLowerAndAdaptivePrior.md)：排除通用小 o(d)，并允许加权局部组件、无序键和分布式后验联合形成弱预测。

- [加权先验尾部条件](docs/SC06WeightedPriorTailNotes.md)：任意权重的高正确率尾部充足即推出全局弱先验，反向界及均匀子集与任意权重的 VC2 分离。

[完整研究记录（定理声明、证书、来源）](docs/RESEARCH_LOG.md) · [全部 Lean 文件索引](proofs/README.md) · [有限实验与证书](experiments/README.md)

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
