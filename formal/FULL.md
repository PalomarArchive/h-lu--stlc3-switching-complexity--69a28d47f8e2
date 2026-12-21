# 三维有限拼接问题的 Lean 4 完整分支

本地分支 `lean/stlc3-switching-full-20261220`，基线 `fe80fcb0d664a5d0913240c4b5b9c2a08467c483`。对应 [14 页长稿](../main.pdf)，原稿和 [基线核验说明](README.md) 保持原状。新增证明全部由 [Full.lean](Full.lean) 导入。

- [分节对照与量词](audit/PAPER.md) 列出 23 个编号公式、7 个编号结果及附录中的未编号命题。
- [TeX 标签与 Lean 位置](audit/crosswalk.tsv) 按 PDF 起始页给出 76 条对应关系。[完整声明索引](audit/declarations.tsv) 可按全名检索。
- [有限样例与证明精度](audit/SAMPLES.md) 说明 12 份仿射前缀和其中 6 份三段补偿证书。
- [核验记录](audit/VERIFY.md) 列出本地复算结果及日志。若只核对证明项，直接运行下面的独立重放。

## 先看主结论

下表中的 Lean 名称前补 `Switching.`。主结论直接代入原场，通用证明中的坐标、横向速度、余项、闭合和矩估计均有实例。

| 问题 | 声明 |
|---|---|
| 两个固定仿射场及逐段常值凸组合 | [`Physical.affine`](PhysicalCounter.lean#L78) 给出 [`Physical.Genuine`](PhysicalCounter.lean#L17) 的两个实例。[`Physical.Bands.affine`](PhysicalSeparation.lean#L69) 给同一小时间、同一整数预算下的严格分离。 |
| 有限正时长整球、任意固定切换数的阻断 | [`Physical.Segment`](PhysicalSegment.lean#L16)、[`Physical.Path`](PhysicalWords.lean#L20)、[`Physical.reach_eq`](PhysicalWords.lean#L115) 将逐次变化与段数统一。[`Physical.affine_minimal`](PhysicalMinimum.lean#L83) 验证最少两个场和最低非常数次数。 |
| 定理 1.1 的独立阶证明 | [`Two.Paper.simple_theorem11`](PaperSimpleResults.lean#L34)。§2–3 使用零误差节点和固定等密度。 |
| 定理 1.2 的两类尖锐常数、最小切换数和欧氏内半径 | [`Two.Paper.affine_law`](PaperTheorems.lean#L38)、[`Two.Paper.quadratic_law`](PaperTheorems.lean#L46)。结论字段见 [`Physical.Law`](PhysicalLaw.lean#L17)。 |
| 推论 6.1 | [`Two.Paper.family_law`](PaperTheorems.lean#L52) 对每个固定 $k\ge4$ 给出 $k-2$ 和 $(k-3)/2$ 两个指数，半径按 $T^{2k+1}$ 归一化。 |
| 四模式全预算及偶数最优词 | [`Four.Groups.physical_iff`](FourGroupResult.lean#L127)、[`Physical.four_least`](PhysicalFourLaw.lean#L16)、[`Four.Groups.physical_maximizer`](FourGroupResult.lean#L110)。负轴深度见 [`Four.negative_iff`](FourDepth.lean#L62)。 |
| 四模式定量内球 | [`Physical.four_asymptotics`](PhysicalFourLaw.lean#L42)、[`Four.effective_ball`](FourEffectiveBall.lean#L48)、[`Four.effective_radius`](FourEffectiveBall.lean#L27)。 |
| 仿射计算与实际样例 | [`Two.Affine.Flow.affjet`](MatrixJet.lean#L49)、[`Two.Affine.Graph.graph_check`](GraphCheck.lean#L58)、[`Certificate.Sample.both`](SampleGlobal.lean#L68)、[`Certificate.Dyadic.Word580.physical`](NumericResults.lean#L20)。 |

在每个 $T>0$ 下，存在一个有限预算和正半径，使原点欧氏开球中**每一个目标**都由非空的正时间有限表到达，物理总时长严格小于 $T$。另一方面，固定任意切换上限 $N$ 后，存在 $\delta_N>0$，使 $0<T\le\delta_N$ 时整条开负轴均不可达。端值与区间标签在 Lean 中分别是 `Bool` 和 `Set.Icc (0 : ℝ) 1`。每段只取一个标签，没有使用可测输入的闭包。

## 独立重放

在项目根目录运行，要求 Bash、Python 3.9+、zstd、GNU coreutils、Lean 4.36.0 的 `leanchecker` 和 `nanoda_bin`。下面的 PATH 是使用 elan 的一种设置，另需保证外部工具在 PATH 上。若系统栈上限低于 64 MiB，需先允许相应栈大小。

```bash
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
bash formal/replay-full.sh
```

[重放脚本](replay-full.sh) 清空 `LEAN_PATH`，校验 [四项摘要](audit/replay.sha256)，解压 [导出档案](audit/all.ndjson.zst)，再次扫描声明和依赖公理并送交两个检查器。无需本地 Mathlib、项目的 `.olean` 或网络。若只装了 Lean 检查器，可运行 `bash formal/replay-full.sh --kernel-only`，输出会标明跳过 Nanoda。

## 从源码净构建

[lean-toolchain](lean-toolchain) 固定 Lean 4.36.0。[lakefile.toml](lakefile.toml) 固定 [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。旧 Lake 默认目标保留基线四个模块。扩展分支入口为 [check-full.sh](check-full.sh)，它在全新的目录重建全部本地模块。需另备 `leanexport` 及上述版本已编译的 Mathlib 与其依赖。传入的包目录应包含 `mathlib/.lake/build/lib/lean` 和相应依赖的构建产物，省略时使用 `formal/.lake/packages`。

```bash
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
packages=/absolute/path/to/.lake/packages
bash formal/check-full.sh "$packages"
python3 -B formal/audit/check_guide.py
```

若只需 Lean 内核，在包路径前加 `--kernel-only`。完整构建及重放均写在 `formal/.build/` 下。每次构建创建新目录，保留导出和中间文件供核验。脚本不下载依赖。新版本工具生成的证明项可能有差异，本次核验要求固定版本逐字节一致。

1. [audit-full.py](audit-full.py) 对 [Full.lean](Full.lean) 求本地导入闭包，拒绝遗漏的顶层模块、重复根及不符合要求的关键字。复制源码和配置，记录每个源文件的 SHA-256。
2. 在只含新构建目录及依赖的 `LEAN_PATH` 上，按依赖次序逐个执行 `lean -DwarningAsError=true`。943 个选定定理另执行 `#print axioms`。每个模块再由 `leanchecker --verbose` 重放。
3. [Inspect.lean](audit/Inspect.lean) 在导入完成后作只读检查。它遍历每个本地声明、收集传递公理、核实指定证明链的必需和排除项，并重新生成声明索引。索引中的行号 0 表示没有独立的源码位置。标为 `compiler` 的内部实现定义单独记录，安全声明不得依赖它们。
4. `leanexport` 的输入是全部安全本地声明。[coverage.py](audit/coverage.py) 核查导出声明名、定理的证明项和完整公理集合。将新索引与存档、未压缩新导出与解压结果分别逐字节比较。随后用 `leanchecker --from-export` 和独立的 [Nanoda 配置](nanoda-full.json) 检验同一份完整导出。允许的传递公理只有 `propext`、`Classical.choice`、`Quot.sound`。遇到其他公理即失败。

### 核对陈述与依赖

[Statements.lean](audit/Statements.lean) 导入 `Full`，对照原坐标、两类标签、实际正时间、阈值及极限等，做 47 项定义比对和 45 项陈述检查。可将构建日志首部 `Fresh directory` 后的目录名代入以下命令，检查刚生成的模块。

```bash
bash formal/audit/statements.sh formal/.build/full.XXXXXXXX "$packages"
```

[dependencies.py](audit/dependencies.py) 只读导出档案，不加载 Lean 环境。它重新遍历声明类型和证明体，按表达式节点还原依赖关系，将全部 943 个主定理的传递公理和 53 组证明的依赖数量与构建日志对照，再逐字节核对 [逐定理清单](audit/roots.tsv)。默认与随附的构建日志比较。可用 `--build-log` 指向重新运行 `check-full.sh` 保存的完整输出。

```bash
python3 -B formal/audit/dependencies.py
```

[check_guide.py](audit/check_guide.py) 核对 PDF 摘要、起始页、TeX 编号与标签、文档中的本地链接、Lean 名称与行号。若装有 `pdftotext`，还会在对应页中查找各编号。它以有理数核对 12 行前缀、6 行闭合读数及 6 个物理内球参数。若有相应的 Mathlib 源码，可另运行 `python3 -B formal/audit/check_guide.py --mathlib "$packages/mathlib"` 检查下表八项外部引用的文件和声明行。数学口径仍需对照各项定理陈述。

[verify_files.py](audit/verify_files.py) 将本地源文件和工具记录与净构建日志中的摘要对照，并核对两次重放的结论。它还将 [Nanoda 完整输出](audit/nanoda.log) 的 943 个定理标题和三个公理名与 Lean 清单和配置逐项比较。默认使用归档日志。

```bash
python3 -B formal/audit/verify_files.py
```

## 基线回归与辅助复算

下列步骤与完整证明重放分开。两个旧脚本只检查基线四模式结论。Python 辅助脚本使用 [原稿的版本清单](../requirements.txt)，仿射数值候选和多项式证据可重新生成并与 Lean 源逐字节比较。检查现有 Lean 源码不需要先运行这些生成器。

```bash
sha256sum -c SHA256SUMS
sh formal/check.sh "$packages"
bash formal/replay.sh
python3 -B formal/audit/regenerate.py
python3 -B formal/audit/generate.py
python3 -B formal/audit/supplement.py
```

## 已复用的结果

保留 [原四模式链](Switching.lean)，复用其流、端点、奇数构造及阻断。常微分方程借助 Mathlib 的 [局部存在及唯一性](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/ODE/ExistUnique.html)，以下列出实际调用的若干入口。

| 证明用途 | 本地位置 | Mathlib 中的名称 |
|---|---|---|
| 全部小常值输入的统一短时解 | [`Two.supply_exists`](TwoLocal.lean#L24) | [`IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/ExistUnique.lean#L114) |
| 正时间段解的唯一性 | [`Physical.Segment.unique`](PhysicalSegment.lean#L64) | [`ODE_solution_unique_of_mem_Icc_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/ExistUnique.lean#L194) |
| 坐标变换的局部逆 | [`Two.Affine.Flow.Tangent.inv`](MatrixInverse.lean#L29) | [`HasStrictFDerivAt.localInverse`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean#L150) |
| 参考弧的存在性 | [`Two.Paper.Data.reference`](PaperArc.lean#L135) | [`ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/ExistUnique.lean#L157) |
| 变分方程的局部解 | [`Two.Variation.solve`](VariationEquation.lean#L65) | [`HasStrictFDerivAt.implicitFunctionOfProdDomain`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ImplicitFunction/ProdDomain.lean#L92) |
| 归一化曲线的紧性 | [`Two.compact_curves`](TraceCompact.lean#L30) | [`BoundedContinuousFunction.arzela_ascoli`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/Bounded/ArzelaAscoli.lean#L113) |
| 矩阵指数级数 | [`Certificate.Dyadic.hasSum`](DyadicSeries.lean#L33) | [`NormedSpace.exp_series_hasSum_exp'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L489) |
| 正则回零的压缩映射 | [`Certificate.Check.solve`](CertificateReturn.lean#L43) | [`ContractingWith.exists_fixedPoint'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Contracting.lean#L154) |

[导出依赖检查](audit/dependencies.py) 核对表中八个本地声明的类型和证明或定义体，逐项验证对相应 Mathlib 声明的直接引用。表内链接指向本次使用的固定提交。

检索了 [Palomar](https://palomar-registry.org/) 和本地可用示例。已核对的四维可测输入结果没有给这里的有限正时间拼接及切换上限，未引入为依赖。
