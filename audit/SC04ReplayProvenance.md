# SC04/SC05 固定版本原始重放记录

日期：2026-12-25。状态：**完成，Lean 退出码 0**。

## 原始来源

- Qiaoshu Li, *Entropy estimates for sample compression in binary concept classes*, v1.0.0 (2026-12-15), [Zenodo DOI](https://doi.org/10.5281/zenodo.25236907). 下载原档：[API](https://zenodo.org/api/records/25236907/files/Entropy-estimates-v1.0.0.zip/content)。
- Jianghong Zhou, Hao Rong, Chen Lin, *Length-Sensitive Sample Compression for Finite VC Classes*, [arXiv:2612.25653v1](https://arxiv.org/html/2612.25653v1)，[原始伴随文件](https://arxiv.org/src/2612.25653v1/anc)（13 文件）。

上述原始档案、源文件及原始联合验证程序没有修改。它们的使用仅限项目复核，未向外部发布。

## 固定依赖与原始验证结果

- Lean 4.30.0, x86_64 Linux, commit `d024af099ca4bf2c86f649261ebf59565dc8c622`。
- Mathlib commit `c5ea00351c28e24afc9f0f84379aa41082b1188f`，与 Li 原始 manifest 完全一致。
- Li 原始发行包内 SHA256SUMS 检查通过。
- 原始 Zhou–Rong–Lin `verify.py` 按原样执行：166 个模块全部编译，166 个模块独立内核声明重放通过；退出 0。
- 原始核验结尾：`Verified project replay (166 modules)`、`All three expanded targets accepted.`
- `SampleCompression.quadratic`、`SampleCompression.quadraticAtMost`、`TwoKeys.unordered`、`TwoKeys.noBits`、`CapAudit.plain` 的公理报告均为 `[propext, Classical.choice, Quot.sound]`。

## 本项目无条件二次界

`SC04LocalProjectPinned.lean` 将本项目 7 个源文件的原始声明按依赖顺序合并，仅为兼容 4.30 做命名调整，在同一内核直接 import 已编译的真实 `AtMost` 和 `Unordered`：
- 本项目名称 `SampleCompression` 隔离为 `ProjectSampleCompression`，避免直接与上游同名定义冲突；原适配器的 `LiSampleCompression` 指向上游真实 `SampleCompression`。
- API 兼容替换：`dite_eq_left/right`→`dif_pos/neg`，`ite_eq_left/right`→`if_pos/neg`，`Set.mem_ofPred_eq`→`Set.mem_setOf_eq`，强归纳分支名称 `ind`→`h`。
- 最终声明 `ProjectSampleCompression.FiniteTransport.li_quadratic_with_bits` 和 `li_quadratic_no_bits` 直接应用真实 `SampleCompression.quadraticAtMost`，无额外假设、无 `sorry`。
- 最终证明经 `lean -DwarningAsError=true` 退出 0，标准三公理报告。前者为本项目 `QuadraticWithBits.{0}`，后者为 `QuadraticNoBits.{u}`（任意 universe，含空类和 d=0）。

这是一条已有二次界的严格形式化及模型对接，不是线性样本压缩猜想的证明。

## 复现说明

在 Linux 安装 Lean 4.30.0。解包 Li 原始 ZIP，进入其 `lean` 目录；保留其原始 manifest 和 toolchain。解包完整的 Zhou 伴随档案；执行：
```sh
lake exe cache get
lake env python3 /path/to/anc/verify.py /path/to/Entropy-estimates-v1.0.0.zip
```
原始验证器将创建临时构建目录并最终删除。另设 `TMPDIR` 到空的研究目录，等待其中 `AtMost.olean` 与 `Unordered.olean` 生成，在原始 verifier 仍运行时，把该临时目录加入 `LEAN_PATH`，对本项目文件运行：
```sh
lake env bash -c 'export LEAN_PATH="/path/to/temporary/build:$LEAN_PATH"; lean -DwarningAsError=true /path/to/SC04LocalProjectPinned.lean'
```
两次验证的实际输出完整保存于同目录日志；原始验证不修改源码。云端本次使用针对原始 43 个直接 Mathlib imports 的 cache get（连同依赖）而不是整个 Mathlib cache，结果等价并成功。

## 文件校验 SHA-256

| 文件 | SHA-256 |
|---|---|
| Entropy-estimates-v1.0.0.zip | a3cac690b3a56a1b30d972255b1c456996b4d048a86ab944eb2e325d369cb3d5 |
| zhou-2612.25653v1-full-anc.tar.gz | 51f18cf4537efafa04c3a823319d188c5d8a8bb8927ff0220a94e4c29d16df7b |
| SC04LocalAdapterSources.zip | 1c5a2a683b3df66da22eb1ac4080edb1161adf30c163053c7ae36657ab554b94 |
| SampleCompressionUpstreamAdapter.lean（用户原项目额外输入） | 41255eff0113e68a3f0abfa9fd7d02c18a9d9959df8829c20b29c6d0681c75db |
| SC04LocalProjectPinned.lean | 80723745554b75da17071339ba401426ed7b2185473f1ee204b7aeffb714b1ea |
| SC04-local-project-pinned.log | 3bf54c4e415628b06e0b2047dcd8b0c54db79b443775e9165442be6c2091a47c |
| SC04-original-joint-replay.log | c7eac98d52d4e5c4b8bb634e1b553c04256291d08f675a00005e843164a838c8 |

