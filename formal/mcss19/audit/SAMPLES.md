# 固定平滑、有符号参考列与有限证书

[定稿第 18 页](../../../input-mcss-19p/manuscript.pdf#page=18)对应 `reproduction.tex` 20–51 行，输入为本次[补充包](../../../input-mcss-19p/ESM_1.zip)。两个模拟程序都固定 $e_0=0.0005=1/2000$。`optimal_ref` 是最优密度的**有符号参考值**。固定平滑网格的闭合前归一化深度无需趋于它。下列核对分别说明解析极限、有限输入和程序所能支持的结论。

## 二审改动的核对

[脚本对照](smoothing.py)分别读出旧提交和最终补充包的程序及报告，核验[结果](smoothing.log)如下。

- 把旧脚本中的 `eps`、`alpha` 分别改名为 `e0`、`cdf_power` 后，二次场的 `leg_nodes` 和仿射场的 `search` 的 Python 语法树各自与新版一致。这里的 `cdf_power` 是 $1+2/j$。平滑参数在两版中均固定。
- 两版中 $b$、深度与 $1-b^{1-j}$ 的计算公式相同。按列比较，二次场 14 行、仿射场 12 行的全部数据单元都没有变动。新版另能写出六个仿射正则返回的精确输入。
- 旧报告列名为 `prediction`。旧二次场报告末尾把该列解释成本组词的有符号极限。新版改称 `optimal_ref`，两个报告都明确不要求归一化深度趋向它，也不能由这些算例判定临界预算下的内点性。因此保留已核验的数值，修正对该列的解释。

## 三个不同的量

设 $j=3$ 表示端值，$j=5$ 表示常凸组合。$N$ 为闭合前切换预算，$\tau$ 为闭合前的**物理**总时长，$b=N\tau^\gamma/C_*>0$。

| 量 | 公式 | 结论 |
|---|---|---|
| 具体前缀的归一化深度 | $-z/(R_*\tau^9)$ | 可正可负。前缀通常有横向残差 |
| `optimal_ref` | $1-b^{1-j}$ | [`Two.Smoothing.optimalRef`](../SignedReference.lean#L15)、[`Two.Smoothing.ref_exponent`](../SignedReference.lean#L17)。若 $0<b<1$ 则由 [`Two.Smoothing.ref_negative`](../SignedReference.lean#L22) 严格为负 |
| 整球内半径极限 | $R_*[1-(C_*/\lambda)^{j-1}]_+$ | 用全部可行词、时间预算 $T$ 和 $\lambda=\lim NT^\gamma$。有限正参数见 [`Two.Smoothing.ref_profile`](../SignedReference.lean#L27)。$\lambda=0,\infty$ 分别取 $0,R_*$ |

### 网格和极限的先后次序

补充包 `simulate.py` 38–55、150–155、180–184 行与 `simulate_affine.py` 97–112、139–156、253–274 行分别可查网格、合并、物理时间和两列输出。两者按每弧归一化横向幅度 $0\le u\le1$ 生成节点。令 $\alpha=2/j$、$m'=1+\alpha$。[`Two.Smoothing.node`](../EqualMass.lean#L12)、[`Two.Smoothing.node_strict`](../EqualMass.lean#L27) 和 [`Two.Smoothing.equal_mass`](../EqualMass.lean#L65) 证明实数公式

$$
u(t)=\bigl(e^{m'}+((1+e)^{m'}-e^{m'})t\bigr)^{1/m'}-e
$$

在 $e>0$ 时严格递增、端点取 $0,1$，以 $t=i/n$ 划分 $(u+e)^\alpha$ 的等质量单元。[`Two.Paper.Data.turn_ratio`](../TurnRatio.lean#L41) 证明参考弧 $|x|/|x_{\rm turn}|$ 一致趋于 $2\min(t,1-t)$，两种跳点读值都包括。脚本的有限横坐标网格与第 5 节在参考活跃时间上的网格分别处理，不能把这条一致极限升级为逐节点的相等。

令 $Q_\triangle(t)=\nu\min(t,1-t)$，$\rho_e$ 为 $(2\min(t,1-t)+e)^\alpha$ 的归一化。[`Two.Smoothing.equals_normalized`](../StrictDensity.lean#L50) 给与文中 $(Q_\triangle+\zeta)^\alpha$ 的等价，参数是 $\zeta=\nu e/2$。记

$$
I_e=\int_0^1 Q_\triangle(t)^2 \rho_e(t)^{1-j}\,dt,\qquad
A_\triangle=\int_0^1 Q_\triangle(t)^{2/j}\,dt.
$$

[`Two.Density.strict_cost`](../StrictDensity.lean#L13) 在端点取到点态严格不等式，再用连续性得到严格积分不等式。[`Two.Smoothing.fixed`](../StrictDensity.lean#L93) 给出 $I_{1/2000}>A_\triangle^j$ 和 $\lim_{e\downarrow0}I_e=A_\triangle^j$。故对每个 $b>0$、每个固定 $e>0$，

$$
1-\frac{I_e}{A_\triangle^j b^{j-1}}<1-b^{1-j}.
$$

[`Two.Smoothing.signed_gap`](../SignedReference.lean#L36)、[`Two.Smoothing.signed_limit`](../SignedReference.lean#L43) 给此比较及随后 $e\downarrow0$ 的极限。[`Two.Paper.signed_examples`](../FixedModel.lean#L77) 对两对场、两类输入和每个 $b>0$ 具体构造 [`Two.Paper.SmoothedTable`](../FixedModel.lean#L24)，其中 $e=1/2000$。按第 5 节**先固定密度**再令 $L_0\downarrow0$，实际正时长表的预算比、参考列和归一化深度分别趋于 $b$、上式右侧和上式左侧。这里使用 [`Two.Paper.allocation_cast`](../SmoothDepth.lean#L24) 给出的分配上界 $mq$，保证实际切换数至多 $mq$。这个存在定理没有要求搜索程序精确产生该表，也没有要求实际切换数必等于所分配的预算。[独立类型检查](Statements.lean#L540)展开网格、加权积分与格数。[极限陈述](Statements.lean#L554)把固定参数、实际时间、分配上界及两个有符号极限同时写出。

## 从最终补充包复算

* [补充包核对](supplement.log)重跑了全部代数检查、两个完整模拟和无搜索立方体检验。七份文本及重新生成的六份 JSON 与包中参考记录逐字节相同。
* [前缀检查](samples.py)直接调用定稿的 `simulate_affine.py`，以二进有理数重建 12 个词。六个带立方体的词先逐项比对合并前的 JSON。只合并相邻纯负场，独立按相邻 $p$ 计数。12 例的实际变化数均为显示的 $N$。以[旧生成器](../../audit/generate.py)的整数运算和输出格式重建 12 份前缀、6 份尾段、2 份表，均与基线 Lean 文件逐字节相同。见[逐文件记录](samples.log)。
* [列检查](columns.py)独立累计所有物理时长和相邻标签变化。利用
  $b^{j-1}=N^{j-1}\tau^{7-j}/C_*^{j-1}$
  的有理表达式，以未舍入的时长核对 $b$ 和 $1-1/b^{j-1}$。26 行均满足 6 位小数的严格半单位误差，13 行参考值为负，13 行为正。见[逐行数值与显示差](columns.log)。`delta` 仅为两列**打印值**之差。
* 二次场的 14 行来自 320 位浮点演算。核对脚本读出执行时每次 `move` 的 $p$ 和时长，以及闭合前的 $z$，再进行有理运算。此举检查记录与舍入，不认证真实二次 ODE 的逐行误差。仿射程序的搜索精度为 384 位，Arb 复核用 768 位。下面的仿射证明从确定的二进有理输入出发。

两个有限例子可以看出列的含义。仿射端值 $N=580$ 时深度 $0.427576$ 高于参考值 $0.411033$，仿射区间 $N=32$ 时深度 $0.562831$ 低于参考值 $0.622714$。固定平滑下的解析**极限**严格不等式不要求每个有限前缀都在同一侧。

## 仿射对的 Lean 证书

[`Two.Smoothing.affine_table_ref`](../ReferenceTable.lean#L11) 和 [`Two.Smoothing.verified_ref`](../ReferenceTable.lean#L14) 把旧表的 `prediction`、`predict` 分别接到有符号公式和显示精度。在[导出依赖复算](dependencies.log)中，只有这两条定理从一般代码进入仿射证书模块。所有 `Numeric` 模块的具体计算结果均未被模块组外的局部声明引用。以下省略共同前缀 `Switching.`。

* [`Certificate.Sample.matrix_path`](../../SampleCompleteness.lean#L62) 和 [`Certificate.Sample.endpoint_iff`](../../SampleCompleteness.lean#L82) 证明原仿射场真实 ODE 拼接与齐次矩阵乘积等价。一个数对 $(a,b)$ 对应 $\exp(aM_-+bM_+)$，其中 $a,b\ge0$，$t=a+b>0$，$p=b/t$。端值逐段要求 $ab=0$。区间允许 $0<p<1$。[`Certificate.Sample.endpoints`](../../SampleCompleteness.lean#L108) 和 [`Certificate.Sample.mixtures`](../../SampleCompleteness.lean#L115) 分别识别两类可达集。
* [`Certificate.Sample.Global`](../../SampleGlobal.lean#L26) 和 [`Certificate.Sample.both`](../../SampleGlobal.lean#L68) 对每个 $T>0$ 给出 $R_N>0\iff N_*\le N$ 及半径球的矩阵表述。[`Certificate.Sample.all_bound`](../../SampleBound.lean#L85) 给全词上界，$R_N\le R_\infty\le e^{88T}$。
* 下表的 $N$ 均在闭合前，时间 $t=\tau$，水平残差取 $(\vert x\vert+\vert y\vert)/t^9$。各行在 Lean 中证明的切换计数为上界。上面用脚本另核对了具体表中计数相等。
* [`Certificate.Dyadic.Accurate`](../../DyadicTable.lean#L43) 的各个字段给出输入合法性、段数、真实时长、$Nt^\gamma/C_*$、深度、预测、残差及符号。每个实数按 [`Certificate.Dyadic.Near`](../../DyadicDecimal.lean#L24) 证明 $\vert x-n/d\vert<1/(2d)$。时长按 4 位有效数字，预算比、深度及预测按小数点后 6 位，残差按 3 位有效数字。末尾的零有时被原表省去。所有 12 行另有残差 $<10^{-10}$。

| 输入 | 前缀 $N$ | 真实深度的符号 | 数据及验证 | 显示精度 |
|---|---:|---|---|---|
| end | 372 | 负 | [`Word372.valid`](../../Numeric372.lean#L459 "Switching.Certificate.Dyadic.Word372.valid") | [`Word372.accurate`](../../NumericTable.lean#L26 "Switching.Certificate.Dyadic.Word372.accurate") |
| end | 580 | 正 | [`Word580.valid`](../../Numeric580.lean#L702 "Switching.Certificate.Dyadic.Word580.valid") | [`Word580.accurate`](../../NumericTable.lean#L33 "Switching.Certificate.Dyadic.Word580.accurate") |
| end | 1484 | 负 | [`Word1484.valid`](../../Numeric1484.lean#L1767 "Switching.Certificate.Dyadic.Word1484.valid") | [`Word1484.accurate`](../../NumericTable.lean#L40 "Switching.Certificate.Dyadic.Word1484.accurate") |
| end | 2316 | 正 | [`Word2316.valid`](../../Numeric2316.lean#L2739 "Switching.Certificate.Dyadic.Word2316.valid") | [`Word2316.accurate`](../../NumericTable.lean#L47 "Switching.Certificate.Dyadic.Word2316.accurate") |
| end | 5932 | 负 | [`Word5932.valid`](../../Numeric5932.lean#L6992 "Switching.Certificate.Dyadic.Word5932.valid") | [`Word5932.accurate`](../../NumericTable.lean#L54 "Switching.Certificate.Dyadic.Word5932.accurate") |
| end | 9268 | 正 | [`Word9268.valid`](../../Numeric9268.lean#L10909 "Switching.Certificate.Dyadic.Word9268.valid") | [`Word9268.accurate`](../../NumericTable.lean#L61 "Switching.Certificate.Dyadic.Word9268.accurate") |
| pc | 20 | 负 | [`Word20.valid`](../../Numeric20.lean#L44 "Switching.Certificate.Dyadic.Word20.valid") | [`Word20.accurate`](../../NumericTable.lean#L68 "Switching.Certificate.Dyadic.Word20.accurate") |
| pc | 32 | 正 | [`Word32.valid`](../../Numeric32.lean#L56 "Switching.Certificate.Dyadic.Word32.valid") | [`Word32.accurate`](../../NumericTable.lean#L75 "Switching.Certificate.Dyadic.Word32.accurate") |
| pc | 200 | 负 | [`Word200.valid`](../../Numeric200.lean#L259 "Switching.Certificate.Dyadic.Word200.valid") | [`Word200.accurate`](../../NumericTable.lean#L82 "Switching.Certificate.Dyadic.Word200.accurate") |
| pc | 314 | 正 | [`Word314.valid`](../../Numeric314.lean#L387 "Switching.Certificate.Dyadic.Word314.valid") | [`Word314.accurate`](../../NumericTable.lean#L89 "Switching.Certificate.Dyadic.Word314.accurate") |
| pc | 2006 | 负 | [`Word2006.valid`](../../Numeric2006.lean#L2380 "Switching.Certificate.Dyadic.Word2006.valid") | [`Word2006.accurate`](../../NumericTable.lean#L96 "Switching.Certificate.Dyadic.Word2006.accurate") |
| pc | 3136 | 正 | [`Word3136.valid`](../../Numeric3136.lean#L3706 "Switching.Certificate.Dyadic.Word3136.valid") | [`Word3136.accurate`](../../NumericTable.lean#L103 "Switching.Certificate.Dyadic.Word3136.accurate") |

表内简称 `WordN` 均位于 `Switching.Certificate.Dyadic`。每个 `valid` 都给指定二进有理时长的精确总时长与包围，`accurate` 连接真实轨线和打印值。

## 六个严格负高度样例

追加 $+,-,+$ 三段，时长向量在闭立方体 $I$ 内。[`Certificate.Dyadic.Returns`](../../DyadicRecovery.lean#L46) 用同一前缀对每个目标给出正时长的补偿，包含末三段的物理总时长严格小于下表的 $T$，也严格小于 $2t$。[`Certificate.Dyadic.Quantified`](../../DyadicRadius.lean#L28) 证明原坐标欧氏开球可达、$N_*(T)\le N+3$、$R_{N+3}(T)\ge r$，还给出了包含边界的乘积范数闭球。表中的 $r$ 为保守下界。

| 输入 | $N$ | 含尾段切换上限 | $T$ | $r$ | 整立方体逐行界 | 回零与打印界 | 物理球 |
|---|---:|---:|---|---|---|---|---|
| end | 580 | 583 | $2222/10^{5}$ | $10^{-35}$ | $<10^{-5}$ [`recovery`](../../NumericTail580.lean#L23 "Switching.Certificate.Dyadic.Word580.recovery") | [`Word580.closing`](../../NumericClosing.lean#L21 "Switching.Certificate.Dyadic.Word580.closing") | [`Word580.physical`](../../NumericResults.lean#L20 "Switching.Certificate.Dyadic.Word580.physical") |
| end | 2316 | 2319 | $10606/10^{6}$ | $10^{-41}$ | $<10^{-6}$ [`recovery`](../../NumericTail2316.lean#L23 "Switching.Certificate.Dyadic.Word2316.recovery") | [`Word2316.closing`](../../NumericClosing.lean#L29 "Switching.Certificate.Dyadic.Word2316.closing") | [`Word2316.physical`](../../NumericResults.lean#L35 "Switching.Certificate.Dyadic.Word2316.physical") |
| end | 9268 | 9271 | $5168/10^{6}$ | $10^{-46}$ | $<10^{-7}$ [`recovery`](../../NumericTail9268.lean#L23 "Switching.Certificate.Dyadic.Word9268.recovery") | [`Word9268.closing`](../../NumericClosing.lean#L37 "Switching.Certificate.Dyadic.Word9268.closing") | [`Word9268.physical`](../../NumericResults.lean#L50 "Switching.Certificate.Dyadic.Word9268.physical") |
| pc | 32 | 35 | $100145/10^{9}$ | $10^{-76}$ | $<10^{-13}$ [`recovery`](../../NumericTail32.lean#L23 "Switching.Certificate.Dyadic.Word32.recovery") | [`Word32.closing`](../../NumericClosing.lean#L45 "Switching.Certificate.Dyadic.Word32.closing") | [`Word32.physical`](../../NumericResults.lean#L65 "Switching.Certificate.Dyadic.Word32.physical") |
| pc | 314 | 317 | $100004/10^{11}$ | $10^{-112}$ | $<10^{-20}$ [`recovery`](../../NumericTail314.lean#L23 "Switching.Certificate.Dyadic.Word314.recovery") | [`Word314.closing`](../../NumericClosing.lean#L53 "Switching.Certificate.Dyadic.Word314.closing") | [`Word314.physical`](../../NumericResults.lean#L80 "Switching.Certificate.Dyadic.Word314.physical") |
| pc | 3136 | 3139 | $100001/10^{13}$ | $10^{-148}$ | $<10^{-27}$ [`recovery`](../../NumericTail3136.lean#L23 "Switching.Certificate.Dyadic.Word3136.recovery") | [`Word3136.closing`](../../NumericClosing.lean#L61 "Switching.Certificate.Dyadic.Word3136.closing") | [`Word3136.physical`](../../NumericResults.lean#L95 "Switching.Certificate.Dyadic.Word3136.physical") |

在这些样例中，回零时长向量位于立方体内部，在该闭立方体中唯一，三列导数给出双射。没有声称这是所有输入中的唯一回路或最小切换数。六个 `regular` 及 `physical` 见 [NumericResults.lean](../../NumericResults.lean)。

## 逐行压缩判据与最后两列

设 $F$ 为前缀终点接三段后的端点映射，$M$ 为表中固定近似逆，$I$ 的中心为 $t_0$、半径为 $s$，$U_{ij}$ 逐项包住 $\vert(\mathrm{Id}-MDF(t))_{ij}\vert$。[`Certificate.Sample.formulas`](../../SampleEndpoint.lean#L67) 和 [`Certificate.Sample.residual`](../../SampleEndpoint.lean#L97) 给真实导数及矩阵表达式。[`Certificate.Check`](../../CertificateCube.lean#L19)、[`Certificate.rowTest`](../../CertificateSup.lean#L20)、[`Certificate.Check.criterion`](../../CertificateSup.lean#L46) 实现原页判据

$$
\max_i\left(\frac{\vert(M F(t_0))_i\vert}{s}
 +\sum_j\sup_{t\in I}\vert(\mathrm{Id}-M DF(t))_{ij}\vert\right)<1.
$$

[`Certificate.Check.regular`](../../CertificateCube.lean#L31) 在整个闭立方体证明 $MDF(t)$、$M$、$DF(t)$ 均可逆。[`Certificate.Check.solve`](../../CertificateReturn.lean#L43) 对任意乘积范数不超过 [`Certificate.cover`](../../CertificateReturn.lean#L20) 的目标 $q$ 证明 $t\mapsto t-MF(t)+Mq$ 在立方体上有唯一不动点，落在内部且 $F(t)=q$。所用半径为

$$
\frac{s-\max_i\left(\vert(M F(t_0))_i\vert+s\sum_j U_{ij}\right)}{1+\Vert M\Vert}>0.
$$

* 粗界用于上表的整球和时长。[`Certificate.Sample.Test.binary`](../../SampleTest.lean#L90)、[`Certificate.Sample.Test.mixtures`](../../SampleTest.lean#L96) 分别将证书转回两种标签的正时间拼接。
* [NumericClosing.lean](../../NumericClosing.lean) 另用 [`Certificate.Dyadic.Cube.cover`](../../DyadicHalves.lean#L71)、[`Certificate.Dyadic.Cube.refined_row`](../../DyadicOctants.lean#L59) 把 $I$ 分成八个闭子立方体，逐项取上界后再按行求和。[`Certificate.Dyadic.ClosingTable`](../../DyadicClosingTable.lean#L37) 的 `entire`、`worst`、`root` 分别控制任一时长、最坏时长和真实正则回零时长，均距原表 6 位有效数字所示值小于末位半单位。
* `bound` 证明真实逐项上确界组成的行测试值严格小于原表 `contraction` 的 3 位有效数字显示值加末位半单位，且后者严格小于一。这是单侧界。原脚本打印的是 Arb 上界的舍入值，Lean 没有断言这个浮点上界等于真实上确界，也没有形式化 Arb 的实现。

## 计算如何进入内核

1. 前缀输入时间粒度为 $2^{-448}$。整数包围算术用 $S=2^{1152}$，三元组 $(a,b,e)$ 表示 $[(a-b-e)/S,(a-b+e)/S]$。候选词、近似逆和截断阶数由外部计算选择，内核检查确定数据上的不等式。
2. [`Certificate.Dyadic.Box.Has.mul`](../../DyadicArithmetic.lean#L77)、[`Certificate.Dyadic.Box.Has.quo`](../../DyadicArithmetic.lean#L67) 证明取整误差。[`Certificate.Dyadic.hasSum`](../../DyadicSeries.lean#L33)、[`Certificate.Dyadic.term_half`](../../DyadicSeries.lean#L37)、[`Certificate.Dyadic.tail`](../../DyadicSeries.lean#L46) 证明当矩阵范数至多 1 且 $n\ge1$ 时，算到第 $n$ 项后的余项范数不超过该项范数。每段都核验范数界和输入限制。
3. [`Certificate.Dyadic.checked`](../../DyadicBlocks.lean#L44)、[`Certificate.Dyadic.Block.join`](../../DyadicBlocks.lean#L66)、[`Certificate.Dyadic.Block.end_state`](../../DyadicBlocks.lean#L79) 连接每块至多 40 段的整数计算和真实端点。具体检查以 `decide +kernel` 执行。[`Certificate.Dyadic.Pass.real_test`](../../DyadicRecovery.lean#L32) 接回解析判据。[`Certificate.Dyadic.report`](../../DyadicTable.lean#L56) 验证前缀表，[`Certificate.Dyadic.closing_table`](../../DyadicClosingTable.lean#L48) 验证闭合表。

[全称数学结论](PAPER.md)另有一般证明。程序实现、数值搜索的收敛、Arb 和其他第三方库的内部正确性、二次场逐行真实误差以及从样例外推的极限均不计作这里的形式化结论。
