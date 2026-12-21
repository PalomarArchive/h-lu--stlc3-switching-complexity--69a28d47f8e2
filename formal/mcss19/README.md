# 三维统一切换次数　MCSS 19 页稿的 Lean 形式化

[作者定稿](../../input-mcss-19p/manuscript.pdf)的 2 条定理、4 条引理、1 条推论和命题 C.1 均有 Lean 证明。[MCSS19.lean](MCSS19.lean) 导入 [Full.lean](../Full.lean) 的全部成果。旧提交 `726dafffb2773edb485c3adafa4fbc17cd89dbef` 的 481 个模块与本目录的 131 个模块一起构建。旧文件和[旧报告](../FULL.md)保持原样。

## 从定稿定位证明

- [逐条对照](audit/PAPER.md)先列出八条结果，再按章节说明定义、量词、证明与行文的差异。[逐段索引](audit/INDEX.md)覆盖定稿十个源文件的全部 1,456 行。[新旧稿比较](audit/numbered.tsv)列出两版页码和完整行段。[证明索引](audit/crosswalk.tsv)可按 PDF 页码、LaTeX 标签或 Lean 声明检索。
- [导出位置表](audit/terms.tsv)从 659 个声明反查正文行段、Lean 源码和证明项。[独立检查器的陈述索引](audit/VERIFY.md#L97)可直接查看八条编号结果及附录的关键声明。
- 式 (2.7) 和 (4.3) 中 $u$ 按导数绝对值的非负下界理解。[符号核对](audit/PAPER.md#L107)给出允许负值时的反例及每处应用的非负性依据，[Lean 输出](audit/queries.log#L59)列出精确假设。论文的八条编号结果沿用原假设。
- [命题 C.1](LowPlane.lean)从有限族、原点处实解析、小时间局部可控及一维或二维出发。[列表版本](LowThreshold.lean)给出 $K=\max(5,|\mathcal F|)$，对每个 $T>0$ 有 $r>0$，球内每个点都可由 $1$ 至 $K$ 段到达，每段时间严格正，总时长严格小于 $T$，切换至多 $K-1$ 次。取目标为零得到同一界内的正时长回路。[局部相同的场](LowGermCount.lean)可以合并计数。
- [两场和多项式族](MCSSLaws.lean)使用物理时间、实际切换次数和原坐标欧氏球。[有效段数](ReducedCoarse.lean)和[原始控制表](OriginalMoments.lean)允许任意同场细分。[四场](FourMixed.lean)保留奇偶预算和精确小预算条件。
- [固定平滑与样例](audit/SAMPLES.md)分开处理解析渐近、有限输入的证明和脚本复算。平滑参数固定为 $1/2000$。`optimal_ref` 是最优密度的有符号参考值。整球极限取正部，固定平滑的模拟前缀没有以该列为目标值的收敛结论。程序和第三方库内部实现不在证明范围内。

## 离线核验

只读定理陈述可先打开 [Lean 查询记录](audit/queries.log)，其中有 [C.1 的完整量词](audit/queries.log#L1)、[正时长自达](audit/queries.log#L12)、[最小维数](audit/queries.log#L33)、[各系统的常数](audit/queries.log#L34)和[固定平滑实例](audit/queries.log#L50)。[查询命令](audit/VERIFY.md#L32)可在新构建上重复执行。

以下命令从仓库根目录运行。需要本地 Lean 4.36.0、同版本 `leanchecker`、`nanoda_bin`、Python 3 和 zstd。所用工具散列见[版本记录](../../verification/tools.txt)。完整要求和每个步骤见[核验说明](audit/VERIFY.md)。

只核验归档证明可直接运行以下命令。这个入口不读取 Mathlib 源码和本地编译对象。

```bash
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
bash formal/mcss19/replay.sh
```

完整复现还需要 `leanexport`、已编译的 Mathlib 及其依赖、TeX 和补充包所用的 Python 环境。下面给出本工作区使用的只读依赖目录。

```bash
packages="$HOME/Documents/Research/stlc3-dwell-lean-full-20261220/.lake/packages"
bash formal/mcss19/verify.sh "$packages"
```

[完整脚本](verify.sh)先核对原始文件和稿件，再从空目录严格构建、逐模块重放、比较证明导出，运行独立重放和八文件隔离重放，最后核对声明、依赖图、索引和补充包。新记录放入 `formal/.build/records.*`，不覆盖本目录。只做源码构建与双核验可单独运行 `bash formal/mcss19/check.sh "$packages"`。

[构建](audit/build.log)与[独立重放](audit/replay.log)覆盖同一份含 65,687 个声明的证明导出。[隔离重放](audit/isolated.log)只复制八个文件。[比对](audit/agreement.log)、[公理与依赖](audit/dependencies.log)和[陈述核验](audit/statements.log)给出逐项记录。

单独复算导出位置表可运行 `python3 -B formal/mcss19/audit/terms.py`。交付文件的完整性可用 `(cd formal/mcss19 && sha256sum --quiet -c audit/manifest.sha256)` 核对。旧提交的 562 个文件另由 `python3 -B formal/mcss19/audit/pristine.py --git` 与 Git 对象比较。

## 覆盖边界

[12 个仿射前缀和其中 6 个正则返回](audit/SAMPLES.md#L48)有基于确定输入的 Lean 证书。14 个二次场前缀仅复算数值与显示精度。脚本搜索的收敛性、二次场浮点轨道对真实解的逐行误差、Arb 等第三方库的内部实现均未认证。

[文献与声明](audit/PAPER.md#L306)按出处标明。Petrov 的八类组合分类、另两篇手稿的全部结果、历史归属及作者声明没有转写为定理。第 3 页引述外稿的长段估计只核对了投影恒等式和已给不等式的代数推论。上述内容均未作公理加入证明。
