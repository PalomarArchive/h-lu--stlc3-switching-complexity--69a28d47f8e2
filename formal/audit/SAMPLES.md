# 仿射对的有限样例与证书

对照 [原表](../../verification/affine-samples.txt) 和 [冻结稿第 14 页](../../main.pdf#page=14) 的 [复核说明](../../reproduction.tex#L16)。下文常量名前补 `Switching.`，表中的 `WordN` 另按表下说明补全。这些结果针对指定的有限词，任意词的必要条件另见 [论文对照 §4](PAPER.md)。

## 从原方程读表

* [`Certificate.Sample.matrix_path`](../SampleCompleteness.lean#L62) 和 [`Certificate.Sample.endpoint_iff`](../SampleCompleteness.lean#L82) 证明原仿射场真实 ODE 拼接与齐次矩阵乘积等价。一个数对 $(a,b)$ 对应 $\exp(aM_-+bM_+)$，其中 $a,b\ge0$，$t=a+b>0$，$p=b/t$。端值逐段要求 $ab=0$。区间允许 $0<p<1$。[`Certificate.Sample.endpoints`](../SampleCompleteness.lean#L108) 和 [`Certificate.Sample.mixtures`](../SampleCompleteness.lean#L115) 分别识别两类可达集。
* [`Certificate.Sample.Global`](../SampleGlobal.lean#L26) 和 [`Certificate.Sample.both`](../SampleGlobal.lean#L68) 对每个 $T>0$ 给出 $R_N>0\iff N_*\le N$ 及半径球的矩阵表述。[`Certificate.Sample.all_bound`](../SampleBound.lean#L85) 给全词上界，$R_N\le R_\infty\le e^{88T}$。
* 下面的 $N$ 是**闭合前**切换上限。每个前缀表有 $N+1$ 个正时长输入。相邻同标签合并后，变化数可能更小。$t$ 为前缀物理总时长。表中深度取 $-z/(R_*t^9)$，水平残差取 $(\vert x\vert+\vert y\vert)/t^9$，预测值为 $1-(Nt^\gamma/C_*)^{1-j}$，保留符号。即使前缀深度为正，水平坐标也只给残差界。
* [`Certificate.Dyadic.Accurate`](../DyadicTable.lean#L43) 的各个字段给出输入合法性、段数、真实时长、$Nt^\gamma/C_*$、深度、预测、残差及符号。每个实数按 [`Certificate.Dyadic.Near`](../DyadicDecimal.lean#L24) 证明 $\vert x-n/d\vert<1/(2d)$。时长按 4 位有效数字，预算比、深度及预测按小数点后 6 位，残差按 3 位有效数字。末尾的零有时被原表省去。所有 12 行另有残差 $<10^{-10}$。

| 输入 | 前缀 $N$ | 真实深度的符号 | 数据及验证 | 显示精度 |
|---|---:|---|---|---|
| end | 372 | 负 | [`Word372.valid`](../Numeric372.lean#L459 "Switching.Certificate.Dyadic.Word372.valid") | [`Word372.accurate`](../NumericTable.lean#L26 "Switching.Certificate.Dyadic.Word372.accurate") |
| end | 580 | 正 | [`Word580.valid`](../Numeric580.lean#L702 "Switching.Certificate.Dyadic.Word580.valid") | [`Word580.accurate`](../NumericTable.lean#L33 "Switching.Certificate.Dyadic.Word580.accurate") |
| end | 1484 | 负 | [`Word1484.valid`](../Numeric1484.lean#L1767 "Switching.Certificate.Dyadic.Word1484.valid") | [`Word1484.accurate`](../NumericTable.lean#L40 "Switching.Certificate.Dyadic.Word1484.accurate") |
| end | 2316 | 正 | [`Word2316.valid`](../Numeric2316.lean#L2739 "Switching.Certificate.Dyadic.Word2316.valid") | [`Word2316.accurate`](../NumericTable.lean#L47 "Switching.Certificate.Dyadic.Word2316.accurate") |
| end | 5932 | 负 | [`Word5932.valid`](../Numeric5932.lean#L6992 "Switching.Certificate.Dyadic.Word5932.valid") | [`Word5932.accurate`](../NumericTable.lean#L54 "Switching.Certificate.Dyadic.Word5932.accurate") |
| end | 9268 | 正 | [`Word9268.valid`](../Numeric9268.lean#L10909 "Switching.Certificate.Dyadic.Word9268.valid") | [`Word9268.accurate`](../NumericTable.lean#L61 "Switching.Certificate.Dyadic.Word9268.accurate") |
| pc | 20 | 负 | [`Word20.valid`](../Numeric20.lean#L44 "Switching.Certificate.Dyadic.Word20.valid") | [`Word20.accurate`](../NumericTable.lean#L68 "Switching.Certificate.Dyadic.Word20.accurate") |
| pc | 32 | 正 | [`Word32.valid`](../Numeric32.lean#L56 "Switching.Certificate.Dyadic.Word32.valid") | [`Word32.accurate`](../NumericTable.lean#L75 "Switching.Certificate.Dyadic.Word32.accurate") |
| pc | 200 | 负 | [`Word200.valid`](../Numeric200.lean#L259 "Switching.Certificate.Dyadic.Word200.valid") | [`Word200.accurate`](../NumericTable.lean#L82 "Switching.Certificate.Dyadic.Word200.accurate") |
| pc | 314 | 正 | [`Word314.valid`](../Numeric314.lean#L387 "Switching.Certificate.Dyadic.Word314.valid") | [`Word314.accurate`](../NumericTable.lean#L89 "Switching.Certificate.Dyadic.Word314.accurate") |
| pc | 2006 | 负 | [`Word2006.valid`](../Numeric2006.lean#L2380 "Switching.Certificate.Dyadic.Word2006.valid") | [`Word2006.accurate`](../NumericTable.lean#L96 "Switching.Certificate.Dyadic.Word2006.accurate") |
| pc | 3136 | 正 | [`Word3136.valid`](../Numeric3136.lean#L3706 "Switching.Certificate.Dyadic.Word3136.valid") | [`Word3136.accurate`](../NumericTable.lean#L103 "Switching.Certificate.Dyadic.Word3136.accurate") |

表内简称 `WordN` 均位于 `Switching.Certificate.Dyadic`。每个 `valid` 都给指定二进有理时长的精确总时长与包围，`accurate` 连接真实轨线和打印值。

## 六个严格负高度样例

追加 $+,-,+$ 三段，时长向量在闭立方体 $I$ 内。[`Certificate.Dyadic.Returns`](../DyadicRecovery.lean#L46) 用同一前缀对每个目标给出正时长的补偿，包含末三段的物理总时长严格小于下表的 $T$，也严格小于 $2t$。[`Certificate.Dyadic.Quantified`](../DyadicRadius.lean#L28) 证明原坐标欧氏开球可达、$N_*(T)\le N+3$、$R_{N+3}(T)\ge r$，还给出了包含边界的乘积范数闭球。表中的 $r$ 为保守下界。

| 输入 | $N$ | 含尾段切换上限 | $T$ | $r$ | 整立方体逐行界 | 回零与打印界 | 物理球 |
|---|---:|---:|---|---|---|---|---|
| end | 580 | 583 | $2222/10^{5}$ | $10^{-35}$ | $<10^{-5}$ [`recovery`](../NumericTail580.lean#L23 "Switching.Certificate.Dyadic.Word580.recovery") | [`Word580.closing`](../NumericClosing.lean#L21 "Switching.Certificate.Dyadic.Word580.closing") | [`Word580.physical`](../NumericResults.lean#L20 "Switching.Certificate.Dyadic.Word580.physical") |
| end | 2316 | 2319 | $10606/10^{6}$ | $10^{-41}$ | $<10^{-6}$ [`recovery`](../NumericTail2316.lean#L23 "Switching.Certificate.Dyadic.Word2316.recovery") | [`Word2316.closing`](../NumericClosing.lean#L29 "Switching.Certificate.Dyadic.Word2316.closing") | [`Word2316.physical`](../NumericResults.lean#L35 "Switching.Certificate.Dyadic.Word2316.physical") |
| end | 9268 | 9271 | $5168/10^{6}$ | $10^{-46}$ | $<10^{-7}$ [`recovery`](../NumericTail9268.lean#L23 "Switching.Certificate.Dyadic.Word9268.recovery") | [`Word9268.closing`](../NumericClosing.lean#L37 "Switching.Certificate.Dyadic.Word9268.closing") | [`Word9268.physical`](../NumericResults.lean#L50 "Switching.Certificate.Dyadic.Word9268.physical") |
| pc | 32 | 35 | $100145/10^{9}$ | $10^{-76}$ | $<10^{-13}$ [`recovery`](../NumericTail32.lean#L23 "Switching.Certificate.Dyadic.Word32.recovery") | [`Word32.closing`](../NumericClosing.lean#L45 "Switching.Certificate.Dyadic.Word32.closing") | [`Word32.physical`](../NumericResults.lean#L65 "Switching.Certificate.Dyadic.Word32.physical") |
| pc | 314 | 317 | $100004/10^{11}$ | $10^{-112}$ | $<10^{-20}$ [`recovery`](../NumericTail314.lean#L23 "Switching.Certificate.Dyadic.Word314.recovery") | [`Word314.closing`](../NumericClosing.lean#L53 "Switching.Certificate.Dyadic.Word314.closing") | [`Word314.physical`](../NumericResults.lean#L80 "Switching.Certificate.Dyadic.Word314.physical") |
| pc | 3136 | 3139 | $100001/10^{13}$ | $10^{-148}$ | $<10^{-27}$ [`recovery`](../NumericTail3136.lean#L23 "Switching.Certificate.Dyadic.Word3136.recovery") | [`Word3136.closing`](../NumericClosing.lean#L61 "Switching.Certificate.Dyadic.Word3136.closing") | [`Word3136.physical`](../NumericResults.lean#L95 "Switching.Certificate.Dyadic.Word3136.physical") |

在这些样例中，回零时长向量位于立方体内部，在该闭立方体中唯一，三列导数给出双射。没有声称这是所有输入中的唯一回路或最小切换数。六个 `regular` 及 `physical` 见 [NumericResults.lean](../NumericResults.lean)。

## 逐行压缩判据与最后两列

设 $F$ 为前缀终点接三段后的端点映射，$M$ 为表中固定近似逆，$I$ 的中心为 $t_0$、半径为 $s$，$U_{ij}$ 逐项包住 $\vert(\mathrm{Id}-MDF(t))_{ij}\vert$。[`Certificate.Sample.formulas`](../SampleEndpoint.lean#L67) 和 [`Certificate.Sample.residual`](../SampleEndpoint.lean#L97) 给真实导数及矩阵表达式。[`Certificate.Check`](../CertificateCube.lean#L19)、[`Certificate.rowTest`](../CertificateSup.lean#L20)、[`Certificate.Check.criterion`](../CertificateSup.lean#L46) 实现原页判据

$$
\max_i\left(\frac{\vert(M F(t_0))_i\vert}{s}
 +\sum_j\sup_{t\in I}\vert(\mathrm{Id}-M DF(t))_{ij}\vert\right)<1.
$$

[`Certificate.Check.regular`](../CertificateCube.lean#L31) 在整个闭立方体证明 $MDF(t)$、$M$、$DF(t)$ 均可逆。[`Certificate.Check.solve`](../CertificateReturn.lean#L43) 对任意乘积范数不超过 [`Certificate.cover`](../CertificateReturn.lean#L20) 的目标 $q$ 证明 $t\mapsto t-MF(t)+Mq$ 在立方体上有唯一不动点，落在内部且 $F(t)=q$。所用半径为

$$
\frac{s-\max_i\left(\vert(M F(t_0))_i\vert+s\sum_j U_{ij}\right)}{1+\Vert M\Vert}>0.
$$

* 粗界用于上表的整球和时长。[`Certificate.Sample.Test.binary`](../SampleTest.lean#L90)、[`Certificate.Sample.Test.mixtures`](../SampleTest.lean#L96) 分别将证书转回两种标签的正时间拼接。
* [NumericClosing.lean](../NumericClosing.lean) 另用 [`Certificate.Dyadic.Cube.cover`](../DyadicHalves.lean#L71)、[`Certificate.Dyadic.Cube.refined_row`](../DyadicOctants.lean#L59) 把 $I$ 分成八个闭子立方体，逐项取上界后再按行求和。[`Certificate.Dyadic.ClosingTable`](../DyadicClosingTable.lean#L37) 的 `entire`、`worst`、`root` 分别控制任一时长、最坏时长和真实正则回零时长，均距原表 6 位有效数字所示值小于末位半单位。
* `bound` 证明真实逐项上确界组成的行测试值严格小于原表 `contraction` 的 3 位有效数字显示值加末位半单位，且后者严格小于一。这是单侧界。原脚本打印的是 Arb 上界的舍入值，Lean 没有断言这个浮点上界等于真实上确界，也没有形式化 Arb 的实现。

## 计算如何进入内核

1. [candidates.py](candidates.py)、[boxes.py](boxes.py) 和 [generate.py](generate.py) 产生候选二进有理输入、近似逆、分块终值与 Taylor 阶数。输入时间粒度为 $2^{-448}$，包围算术使用 $S=2^{1152}$，三元组 $(a,b,e)$ 表示 $[(a-b-e)/S,(a-b+e)/S]$。候选不作为定理假设。
2. [`Certificate.Dyadic.Box.Has.mul`](../DyadicArithmetic.lean#L77)、[`Certificate.Dyadic.Box.Has.quo`](../DyadicArithmetic.lean#L67) 证明取整误差。[`Certificate.Dyadic.hasSum`](../DyadicSeries.lean#L33)、[`Certificate.Dyadic.term_half`](../DyadicSeries.lean#L37)、[`Certificate.Dyadic.tail`](../DyadicSeries.lean#L46) 证明当矩阵范数至多 1 且 $n\ge1$ 时，算到第 $n$ 项后的余项范数不超过该项范数。每段都核验范数界和输入限制。
3. [`Certificate.Dyadic.checked`](../DyadicBlocks.lean#L44)、[`Certificate.Dyadic.Block.join`](../DyadicBlocks.lean#L66)、[`Certificate.Dyadic.Block.end_state`](../DyadicBlocks.lean#L79) 连接每块至多 40 段的整数计算和真实端点。具体检查以 `decide +kernel` 执行。[`Certificate.Dyadic.Pass.real_test`](../DyadicRecovery.lean#L32) 接回解析判据。[`Certificate.Dyadic.report`](../DyadicTable.lean#L56) 验证前缀表，[`Certificate.Dyadic.closing_table`](../DyadicClosingTable.lean#L48) 验证闭合表。
4. 重新生成用 `python3 -B formal/audit/generate.py`，比较全部 20 个数值 Lean 文件。此操作与内核重放分开。冻结稿另附的 [二次对模拟](../../simulate.py) 是高精度浮点演示，未作区间或 Lean 逐行认证。二次对的全称数学结论见 [论文对照](PAPER.md)。
