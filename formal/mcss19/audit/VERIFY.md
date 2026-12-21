# 19 页稿的复核记录

本次核验把三件事分开。原始材料和行号由[输入核对](inputs.log)、[版本差异](revision.log)与[索引检查](guide.log)确定。每个命题的数学解释见[逐条对照](PAPER.md)。Lean 和 Nanoda 核验导出中的实际证明项，结果分别见[净构建](build.log)、[独立重放](replay.log)和[隔离重放](isolated.log)。证明检查器不判断自然语言翻译是否忠实。`run.log` 保留完整脚本的分阶段结果及最终状态，略去开头的本机日志路径与 `build.log` 中逐项列出的源文件、声明和模块记录。

## 复现入口

命令均从仓库根目录运行，使用 Bash。环境中已有 Lean 4.36.0，`leanchecker`、`leanexport` 及 `nanoda_bin` 位于该工具链的 `bin` 目录。其余工具和版本见[二进制散列和版本](../../../verification/tools.txt)。下列变量与本机实际目录一致，换机时只需指向相同版本的安装和已有依赖。

```bash
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
packages="$HOME/Documents/Research/stlc3-dwell-lean-full-20261220/.lake/packages"
```

| 核对范围 | 命令 |
|---|---|
| 检查输入、交付文件与原有文件 | `(cd input-mcss-19p && sha256sum -c SHA256SUMS)`、`(cd formal/mcss19 && sha256sum --quiet -c audit/manifest.sha256)`、`python3 -B formal/mcss19/audit/pristine.py` |
| 从 Git 对象复核原提交 | `python3 -B formal/mcss19/audit/pristine.py --git` |
| 只验证归档的证明项 | `bash formal/mcss19/replay.sh` |
| 临时目录中只带八个文件重放 | `python3 -B formal/mcss19/audit/isolated.py` |
| 完整源码构建和导出核验 | `bash formal/mcss19/check.sh "$packages"` |
| 从原稿、证明到补充包全部复算 | `bash formal/mcss19/verify.sh "$packages"` |
| 从归档重建依赖图 | `python3 -B formal/mcss19/audit/dependencies.py` |
| 阅读日志并核对存档之间的一致性 | `python3 -B formal/mcss19/audit/evidence.py` |
| 核对定位和页码 | `python3 -B formal/mcss19/audit/inputs.py`、`python3 -B formal/mcss19/audit/check_guide.py --mathlib "$packages/mathlib"` |

[独立入口](../replay.sh)需要 Python 3、zstd、Lean 4.36.0、`leanchecker` 与 `nanoda_bin`，不需要 `leanexport`、本地 `.olean` 或 Mathlib。它先检查[重放清单](replay.sha256)，再从[压缩证明](all.ndjson.zst)展开导出，核对清单覆盖与未压缩散列，然后分别用两个检查器重放。重放时清空 `LEAN_PATH`，只读归档。完整运行和单独的构建还需 `leanexport` 及带编译对象的本地依赖。

[完整复算](../verify.sh)中使用的 Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。核验记录要求能读取该版本的 Git 元数据并确认已跟踪文件未改动。单独的 `check.sh` 在没有元数据时会明确报告版本未独立确认。脚本只读取已有依赖，不执行下载或构建 Mathlib。定稿再现还使用 pdfLaTeX、`pdftotext` 与补充包的 Python 环境。本次 Python 为 3.14.4，SymPy 1.14.0、gmpy2 2.2.2、python-flint 0.9.0。不同 TeX 环境可能有不同的 PDF 字节流，完整入口要求与作者提供的 PDF 完全一致。

每次完整运行分别创建 `formal/.build/records.*`、`formal/.build/mcss.*` 和 `formal/.build/mcss-replay.*`。第一行输出新日志目录，两个子目录的名称见相应的 `Fresh directory` 和 `Replay directory` 记录。保存的日志沿用实际随机目录名。若只重查新一轮构建的类型和依赖，保留这三个目录后可执行 `bash formal/mcss19/audit/postcheck.sh "$records" "$packages"`，其中 `records` 是那一轮的完整日志目录。交付文件本身不依赖这些临时目录。

## 直接读取 Lean 中的结论

已有完整构建时可用下面的命令查询。[这次的输出](queries.log)从[球内每个目标](queries.log#L1)和[回零](queries.log#L12)开始，随后给出[允许空词的前提与去除空词后的结论](queries.log#L19)、[C.1 的公理与最小维数](queries.log#L32)、[各组主律](queries.log#L34)及[固定平滑](queries.log#L50)。命令在子 shell 中设置搜索路径。运行前将 `records` 设为 `verify.sh` 首行打印的目录，沿用上面的 `PATH` 和 `packages`。查询只读取本轮构建对象。独立内核重放使用上表的 `replay.sh`。

```bash
(
  set -euo pipefail
  folder=$(awk '/^Fresh directory / {print $3}' "$records/build.log")
  export LEAN_PATH="$PWD/formal/.build/$folder"
  test -s "$LEAN_PATH/MCSS19.olean"
  for dep in "$packages"/*/.lake/build/lib/lean; do
    if [[ -d "$dep" ]]; then export LEAN_PATH="$LEAN_PATH:$dep"; fi
  done
  lean -DwarningAsError=true --stdin <<'LEAN'
import MCSS19
open Switching
#check Low.C1_lists
#check Low.C1_return
#print Low.Punctured
#check Low.C1_germ_lists
#print axioms Low.proposition_C1
#check Low.least_dimension
#check Physical.affine_complete
#check Physical.quadratic_complete
#check Physical.family_complete
#check Physical.four_mixed
#check Two.Paper.signed_examples
#print Two.Profile.SignedBelow
#check Two.Profile.linear_bound
#check Two.Profile.quadratic_bound
LEAN
)
```

## 作者定稿和旧提交

1. [作者校验清单](../../../input-mcss-19p/SHA256SUMS)的三项均通过。PDF 摘要为 `d3dbf24f6d96ca87ce9305092e3c4dcaf6409950a34be19625a6a5a25b360dbe`。[inputs.py](inputs.py)还固定三项散列并检查补充包的 38 个载荷。在私有目录以 `SOURCE_DATE_EPOCH=1797811200` 和 `-no-shell-escape` 三次编译定稿，得到同一份 19 页 PDF。标签、辅助文件、逐页文字和[页码表](labels.tsv)相互吻合。
2. [revision.py](revision.py)比较两个版本的原始源码。1,129 行变为 1,456 行，其中 905 行原样匹配。[86 处差异](changes.tsv)记录两边的行段和散列。被删行按新版本的相邻位置对照。[逐段清单](passages.tsv)划分 175 段，覆盖全部源行，互不重叠。23 个编号公式、表 1 和八条结果共有 [217 项定位](crosswalk.tsv)，含旧表的全部 76 项。显示的 659 个不同声明均有源码位置，允许一项命题对应多个声明。[逐编号复核](numbered.log)比较[整段源码](numbered.tsv)。定理内的公式和定理分别统计。表 1 的旧位置是定理 1.2 中没有独立标签的数组。
3. 旧提交 `726dafffb2773edb485c3adafa4fbc17cd89dbef` 的 [562 个文件](baseline/files.sha256)逐项从原 Git 对象读取并与当前工作区比较，见[原文件核验](baseline/files.log)。旧证明已单独[净构建](baseline/base-build.log)、[独立重放](baseline/base-replay.log)、[核对陈述与原清单](baseline/base-checks.log)和[检查依赖](baseline/base-dependencies.log)。该轮含 481 个模块、943 个主定理、60,613 个导出声明。
4. 从 `MCSS19` 环境中只选旧版 11,661 个安全本地声明[重新导出](prior.sh)。所得字节流与[旧版完整导出](../../audit/all.ndjson.zst)解压结果相同，SHA-256 为 `cf613b40e00d628506470e3328777a2e9449fa3bafe5b1c0b2670d2d2cbc2fa8`。旧版 11,705 行声明记录和 943 行根定理依赖记录均在新表中逐行保留。

## 新版证明的检查范围

[check.sh](../check.sh)先将 [Full](../../Full.lean) 和 [MCSS19](../MCSS19.lean) 能到达的源文件按导入顺序复制到同一空目录，原样保留每个模块。[snapshot.py](snapshot.py)拒绝循环导入、重名或未纳入的模块，并用旧构建记录核对每个原文件散列。`LEAN_PATH` 只指向本次产物和给定依赖的编译目录。每个模块都以 `lean -DwarningAsError=true` 编译，再逐个用 `leanchecker --verbose` 重放。日志列出顺序、散列、各根声明公理及导出结果。

| 项目 | 范围与结果 |
|---|---|
| 模块 | 481 个基线模块与 131 个新增模块共 612 个，含两个聚合入口。导入后的检查文件不进入证明。 |
| 重点核对的定理 | 本记录称为主定理。旧版 943 个，加本目录 834 个，共 1,777 个。它们是两份入口的 `#print axioms` 列表和 [Nanoda 的打印清单](../nanoda.json)，含辅助引理。论文的八条编号结果单列于[对照表](PAPER.md)。 |
| [本地声明](declarations.tsv) | 按名称去重共 13,306 项，含 9,398 条定理。自动生成的等式定理和辅助证明计入，跨模块同名定理另有 29 次重复记录。`module` 一列先查 `formal/` 顶层，再查 `formal/mcss19/`，两处没有同名模块。 |
| 安全本地声明 | 共 13,251 项，含全部 9,398 条定理。另 55 项是编译器内部生成的 52 个 `_unsafe_rec` 和 3 个 `ctorIdx._impl`，标作 `compiler`。它们没有源码位置，均为定义，全部安全本地声明均不直接依赖它们。 |
| 导出 | 加入传递依赖后共 65,687 项。格式 3.1.0，未压缩文件共 12,636,777 行、675,612,107 字节。所有本地定理均作为有证明项的 `thm` 出现，见[覆盖报告](coverage.log)。 |
| 公理 | 本地公理为零。导出仅用 `propext`、`Classical.choice` 和 `Quot.sound`。1,764 个主定理用这三项，12 个只用 `propext`，1 个用 `propext` 和 `Quot.sound`。 |
| 未压缩证明的 SHA-256 | `d7ca141197a5ea36296503e56b7e44e2fbbf7682592f9a18c8bed22b231fd016`，见[导出摘要](export.sha256)。 |

[原检查器](../../audit/Inspect.lean)在导入完成后遍历环境。新版仅把导入目标换成 `MCSS19` 并附加[新测试](cases.tsv)。检查器逐项拒绝本地公理，检查所有本地名称用到的公理，并严格限制可标作 `compiler` 的定义。源码扫描也拒绝 `sorry`、`admit`、外加公理、`native_decide` 和不安全源码等。元程序只在审计阶段读取环境。导出另由[覆盖检查](../../audit/coverage.py)逐项核对，任何安全本地声明或证明体遗漏都不能通过。

### 两个检查器和三个输入途径

1. [净构建](build.log)生成新索引和未压缩证明，与归档索引和解压后的证明逐字节比较。比较后用 `leanchecker --from-export` 和独立的 `nanoda_bin` 分别接受整个导出。
2. [独立重放](replay.log)直接从压缩归档开始，不用上一步的产物。两个检查器各重放同样的 65,687 项。[compare.py](compare.py)逐字节比较未压缩证明、覆盖报告、导出摘要与完整 Nanoda 输出，见[比对记录](agreement.log)。
3. [隔离试验](isolated.py)在空目录只复制 `replay.sh`、`nanoda.json`、`audit/replay.sha256`、`audit/kernel.sh`、`audit/all.ndjson.zst`、`audit/declarations.tsv`、`audit/export.sha256` 和 `../audit/coverage.py`。去除项目搜索路径后运行原重放命令。目录内没有 Lean 源码、已编译模块或 Mathlib 副本。两次检查均通过，[记录](isolated.log)中完整 Nanoda 输出的摘要也一致。

[Nanoda 全部输出](nanoda.log)打印 1,777 个主定理的陈述和三个许可公理。打印时省略的证明体保留在导出里。输出最后的检查总数包括依赖。配置要求未许可的公理导致错误，不能仅靠打印指定定理通过检查。

### 从原句追到证明项

[导出位置表](terms.tsv)按[逐段清单](passages.tsv)中的首次引用排列。`tex` 是该声明对应的所有正文行段，`labels` 汇集[编号对照](crosswalk.tsv)中的相关标签，含证明步骤与推论。`lean` 的文件名相对于 `formal/`。`roots_line` 与 `nanoda_line` 对应[根表](roots.tsv)与[独立检查器的定理输出](nanoda.log)。以下链接直接打开定理陈述，命名空间前缀 `Switching.` 从略。

| 位置 | Nanoda 输出 |
|---|---|
| 定理 1.1 | [`Two.Paper.simple_theorem11`](nanoda.log#L5664)、[`Two.Paper.theorem11`](nanoda.log#L4909) |
| 定理 1.2 | [`Physical.affine_complete`](nanoda.log#L16468)、[`Physical.quadratic_complete`](nanoda.log#L16481) |
| 引理 2.1 | [`Two.Reduction.affine_coarse`](nanoda.log#L17680)、[`Two.Reduction.quadratic_coarse`](nanoda.log#L17687) |
| 引理 2.2 | [`Two.Paper.affine_close`](nanoda.log#L11189)、[`Two.Paper.quadratic_close`](nanoda.log#L11193) |
| 引理 4.1 | [`Two.Paper.affine_moments`](nanoda.log#L17123)、[`Two.Paper.quadratic_moments`](nanoda.log#L17134)、[`Two.Reduction.affine`](nanoda.log#L17319)、[`Two.Reduction.quadratic`](nanoda.log#L17326) |
| 引理 4.2 | [`Two.Paper.Local42.of_budget`](nanoda.log#L17100)、[`Two.Paper.Selection.from_low`](nanoda.log#L17064)、[`Two.Reduction.any_cuts`](nanoda.log#L17699) |
| 推论 6.1 | [`Physical.family_complete`](nanoda.log#L16492)、[`Two.Reduction.family`](nanoda.log#L17333)、[`Physical.arbitrarily_high`](nanoda.log#L16504) |
| 附录 A | [`Four.Groups.physical_iff`](nanoda.log#L10080)、[`Physical.four_budgets`](nanoda.log#L11513)、[`Physical.four_mixed`](nanoda.log#L11531) |
| 附录 B | [`Two.Affine.Flow.affjet`](nanoda.log#L2259)、[`Two.Affine.Graph.graph_check`](nanoda.log#L3349) |
| 命题 C.1 | [`Low.proposition_C1`](nanoda.log#L15237)、[`Low.C1_lists`](nanoda.log#L16122)、[`Low.C1_return`](nanoda.log#L16150)、[`Low.C1_germ_lists`](nanoda.log#L14212) |
| 最小维数 | [`Low.least_dimension`](nanoda.log#L16194)、[`Low.minimal_failure`](nanoda.log#L14864) |
| 固定平滑 | [`Two.Smoothing.fixed`](nanoda.log#L18212)、[`Two.Paper.signed_examples`](nanoda.log#L11487) |

[复算程序](terms.py)在解压后的证明中逐行核对 12,190,101 个表达式编号，同时定位 562 个定理、78 个定义和 19 个归纳类型。659 项均有类型位置，其中 535 条定理另有 Nanoda 打印行。`export_line`、`type_line`、`value_line` 分别指未压缩文件中的声明行、类型和证明或定义体的根节点行。行号从 1 开始。`type_id`、`value_id` 是从 0 开始的共享表达式编号。归纳类型没有单独的 `value` 字段。

以 [`Low.C1_lists`](terms.tsv#L531) 为例，声明在第 9,889,839 行，类型编号 9,465,959，证明编号 9,466,633。证明根节点在第 9,889,838 行，还引用此前的表达式。单取这两行可以核对定位，验证证明需要完整导出。下面的命令从仓库根目录运行，第一条重建并核对位置表，见[结果](terms.log)。

```bash
python3 -B formal/mcss19/audit/terms.py
zstd -dc formal/mcss19/audit/all.ndjson.zst | sed -n '9889838,9889839p'
```

### 原陈述和依赖关系的交叉核验

[陈述入口](statements.sh)把两个文件分别送入新构建环境。[旧文件](../../audit/Statements.lean)有 47 项定义比较和 45 项类型查询，[新文件](Statements.lean)有 92 项定义比较和 111 项类型查询。新检查明确展开局部解析性、严格时限、非空和每段正性、场芽计数、实际变化数、闭球三段接续、子列与矩阶次的先后、各类预算及固定平滑等。[欧氏空间检查](Statements.lean#L486)把命题 C.1 直接用于 $m$ 个标签和 $n=1$ 或 $2$ 的欧氏空间，分别读取整个球与[正时长返回](Statements.lean#L492)。算例另将[固定平滑极限](Statements.lean#L554)展开为三个极限和一条严格不等式。见[输出](statements.log)。

[敏感性检查](sensitivity.py)在临时文件中提交 24 个改变过的公式，逐行要求准确出现定义不等的诊断。例子包括把 $<T$ 换成 $\le T$，允许空词，把同场分割计入预算，让矩的子列依赖指数，以及把正部加到有符号参考列上。这检验比较式能区分这些写法。两个表达式不定义相等本身并不说明它们逻辑上不等价。

[独立图检查](dependencies.py)读取导出中 12,190,101 个表达式节点，从类型和证明体重建依赖图。以下结果在新导出和归档各核对一次。

* [根表](roots.tsv)列出每个主定理的传递公理和本地依赖数，数量包含根本身，逐项与 Lean 报告比对。113 组测试由旧版 53 组和新增 60 组组成。984 项必需依赖和 410 项排除依赖均通过，所有测试的闭包大小与 Lean 环境一致。
* 遍历每个本地强连通分量。没有定理或定义参与循环。146 个含环分量只含归纳类型、构造器和递归原理。外部声明没有对本地代码的反向依赖。
* [24 条直接引用](mathlib.tsv)分别核对导出中的直接依赖边、[Lean 环境给出的模块及声明行号](Library.lean)和固定 Mathlib 源文件。该表列出选查的关键引用。完整传递依赖随证明一同导出。
* 逐边检查 57 个仿射证书模块内的 3,484 个本地安全声明。外部只有 [`Two.Smoothing.affine_table_ref`](../ReferenceTable.lean#L11) 和 [`Two.Smoothing.verified_ref`](../ReferenceTable.lean#L14) 使用该组内容，通用结论也不依赖这两个对照定理。`Numeric` 模块内 2,737 项没有被其他模块使用。这样既保留旧证书，也分清了证明与样例的依赖关系。

见[独立依赖结果](dependencies.log)和[记录一致性检查](evidence.log)。[evidence.py](evidence.py)重算源文件散列、顺序、计数、工具摘要和重放日志的相互关系。要重验数学证明本身，应运行上述重放入口。

## 复用与边界

本地 STLC3 的九个通用解析工具文件按 Apache 2.0 许可改编为 [LowInverse](../LowInverse.lean)、[LowOperator](../LowOperator.lean) 和 [LowSolution](../LowSolution.lean)。内容涉及解析逆函数、积分算子与局部常微分方程。三个文件保留来源和版权说明，另附[许可文本](../LICENSE)、[原始文件散列](ode-sources.sha256)和[九项核对记录](ode-sources.log)。它们以本项目中的源代码参加完整构建。原 STLC3 目录、其编译产物和外部控制论结论均不作为重放输入。

[定稿补充包](../../../input-mcss-19p/ESM_1.zip)另行在临时目录执行 `--full --match`，再构建和重放其自带四模块证明，共 22,985 项，见[补充包核对](resource.log)、[脚本输出](supplement.log)、[构建](resource-build.log)和[重放](resource-replay.log)。这份材料仅含附录 A 的部分形式化。本目录还核对了[仿射具体证书与源码](samples.log)和[两个参考列](columns.log)。[专门说明](SAMPLES.md)列明哪些结论由 Lean 证明，哪些来自脚本再现。历史优先权、引文所述外部文献的全部结论、作者声明、模拟程序和底层第三方库实现均不算作本文的形式定理。
