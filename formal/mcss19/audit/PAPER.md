# 19 页 MCSS 稿与 Lean 证明

[最终 PDF](../../../input-mcss-19p/manuscript.pdf) 与[源码包](../../../input-mcss-19p/manuscript-source.zip)以作者提供的校验表为准。这里沿用旧版已验证的定义、证明和对照说明，按定稿重排并补足新增陈述。所有 Lean 链接省略命名空间 `Switching.`。论文中的符号按所在小节解释。

- [逐段索引](INDEX.md)按定稿十个源文件逐行分段，列出定义、估计、证明、引用和算例的入口。
- [编号对照](crosswalk.tsv)含页码、定稿行号、Lean 源文件及起止行。模块路径相对于 `formal/`。[新旧差异](changes.tsv)按两版原始行记录替换、增删和散列，`passage_starts` 在[逐段表](passages.tsv)中定位。
- [数值与固定平滑](SAMPLES.md)区分理论、具体证书和脚本输出。[核验记录](VERIFY.md)给出复算方法和信任边界。

## 八个编号结果

| 定稿 | 定稿位置 | 直接入口 | 量词核对 | 独立核对 |
|---|---|---|---|---|
| 定理 1.1 | `main.tex` 126–134 | [`Two.Paper.simple_theorem11`](../../PaperSimpleResults.lean#L34)、[`Two.Paper.theorem11`](../../PaperTheorems.lean#L34) | 两对场各有两种计数。所有正时间均 STLC，小时间有双边阶和同阶预算的整球下界 | [两种阶](../../audit/Statements.lean#L169)<br>[两对场](../../audit/Statements.lean#L100) |
| 定理 1.2 | `main.tex` 160–175 | [`Physical.affine_complete`](../MCSSLaws.lean#L41)、[`Physical.quadratic_complete`](../MCSSLaws.lean#L48) | 任意预算函数，缩放极限含零、临界值和无穷。低于阈值时排除全部负半轴 | [极限和排除](Statements.lean#L97)<br>[两对常数](Statements.lean#L123) |
| 引理 2.1 | `coordinates.tex` 127–134 | [`Two.Flat.coarse`](../../CoarsePeak.lean#L75)、[`Two.Reduction.EffectiveCoarse`](../ReducedCoarse.lean#L15) | 短词仅要求横坐标回零、峰值正，按合并后的活跃段数估计辅助能量 | [有效段数](Statements.lean#L465)<br>[能量](Statements.lean#L586) |
| 引理 2.2 | `coordinates.tex` 164–169 | [`Two.Paper.Lemma22`](../ClosingStatement.lean#L20)、[`Two.Paper.affine_close`](../ClosingStatement.lean#L57)、[`Two.Paper.quadratic_close`](../ClosingStatement.lean#L61) | 先选余量与常数，再取任意横向小量函数。目标、深度和三段时长逐点量化 | [闭合条件](Statements.lean#L156)<br>[三组实例](Statements.lean#L162) |
| 引理 4.1 | `sharp.tex` 22–36 | [`Two.Paper.Moments41`](../MomentStatements.lean#L21)、[`Two.Reduction.affine`](../OriginalMoments.lean#L31)、[`Two.Reduction.quadratic`](../OriginalMoments.lean#L36) | 同一子列适用于每个实指数 $p_0>0$。有界预算尺度仅用在高阶矩的正性 | [矩与子列](Statements.lean#L176)<br>[原词](Statements.lean#L370) |
| 引理 4.2 | `sharp.tex` 87–92 | [`Two.Paper.Local42`](../MomentStatements.lean#L32)、[`Two.Reduction.AnyCuts`](../ReducedMoments.lean#L17) | 对每条满足条件的子列、每个同步能量列给下极限，按合并后有效段数计价 | [下极限](Statements.lean#L186)<br>[任意分割](Statements.lean#L386) |
| 推论 6.1 | `family.tex` 9–25 | [`Physical.family_complete`](../MCSSLaws.lean#L54)、[`Two.Reduction.family`](../OriginalMoments.lean#L40) | 先固定任意整数 $k\ge4$，两类指数和常数、整球律均随 $k$ 变化 | [族的两类结论](Statements.lean#L131)<br>[系数](Statements.lean#L607) |
| 命题 C.1 | `low.tex` 7–13 | [`Low.proposition_C1`](../LowPlane.lean#L101)、[`Low.C1_lists`](../LowThreshold.lean#L51)、[`Low.C1_return`](../LowThreshold.lean#L67) | 同一段数界对所有 $T>0$ 有效，球心也由非空正时长词到达 | [原假设](Statements.lean#L44)<br>[欧氏空间](Statements.lean#L486)<br>[回零](Statements.lean#L492) |

## 从旧稿到定稿

[两版编号表](numbered.tsv)对每个定理、引理、推论、命题、编号公式和表格列出两版页码、完整环境的行段和散列。[复算](numbered.py)另核对 13 个数学宏、表 1 的两行和式 (2.3) 的两组参数。32 项中有 23 项的环境逐字节相同。下表说明如何处理环境外的定义、证明和新增结论。

| 对象 | 相对旧稿的变化 | 证明处理 |
|---|---|---|
| 第 1 节的可达集 | [旧稿](../../../main.tex#L57)从至多 $N+1$ 段出发。定稿明写非空、正时长、按控制变化计数、$\min\varnothing=\infty$ 及有限词的并 | 复用原物理可达集。另将一般维数的标签表、严格时限、恰好 $N+1$ 段和扩充预算逐项对应 |
| 定理 1.1 | 定稿在[旧陈述](../../../main.tex#L96)上明确 STLC 只用两个给定场，球明确写出零中心和 $c_0>0$ | 原简单构造及尖锐构造各自适用。检查了原坐标中心与每类输入的预算 |
| 表 1 与定理 1.2 | [旧定理内的数组](../../../main.tex#L111)移为表 1。定理明写 $T\downarrow0$，由缩放预算条件至负轴结论的原文不变 | 复用四个常数和主律。再给有限、无穷预算可混用的陈述，并验证临界前一整数、时限减半与严格闭合余量 |
| 引理 2.1、2.2、4.1、4.2 | 四个引理的正文均未改动。周围的计数、时钟和量词需和新定义一起读 | 在原证明上核对同场细分、横坐标回零、闭合常数、同一子列上的所有正阶矩及任意适用子列的下极限 |
| 式 (2.3)、(3.1)、(5.1)–(5.3) | (2.3) 改为分情况排版。后四式把参考时长 $L$ 写成 $L_0$ | 十个参数不变。分别验证参考时长、实际活跃时长、物理时长及等比例对点估计 |
| 推论 6.1 及附录 A、B | 推论、两处附录编号公式和两场定义原文不变 | 复用任意固定 $k\ge4$ 的构造、四场奇偶判据与仿射计算。核对混合预算极限 |
| 命题 C.1 | 新增完整的一维、二维证明，旧稿仅引述低维结论 | 在同一非空词定义下证明段数界、真回路和三维最小性。没有引用分类结论作为假设 |
| 数值说明 | [旧稿](../../../reproduction.tex)的样例继续使用。[最终补充包](SAMPLES.md)把原来的 `prediction` 改称 `optimal_ref`，并明确固定平滑 | 原仿射证书使用的具体输入可复用。按最终补充包重算，并单独检查解析极限和脚本输出的区别 |

旧文与新文的同一标签可以对应同一条数学命题的不同 Lean 推导。上表中的文本比较只涉及给定行段，是否覆盖原假设还需结合以下定义和证明。

## 第 1 节　定义、维数与两场结果　[第 1–3 页](../../../input-mcss-19p/manuscript.pdf#page=1)

### 有限解析场族

[`Low.Regular`](../LowWords.lean#L29) 对每个标签只要求在零处实解析。任意给定邻域内的解析代表可在外任意延拓。[`Low.Regular.locality`](../LowShort.lean#L113) 以统一短时界排除首次出界，[`Low.same_germs`](../LowCardinality.lean#L37) 和 [`Low.Covers.localized`](../LowThreshold.lean#L16) 使结论只依赖局部值，整条轨道可留在指定邻域内。状态可取任意相应维数的实有限维赋范空间。

[`Low.Arc`](../LowWords.lean#L31)、[`Low.Trip`](../LowWords.lean#L39) 分别记录真实解段及首尾相接的有限词。递归的空表只用于拼接。[`Low.all`](../LowWords.lean#L58) 要求非空，[`Low.STLC`](../LowWords.lean#L61) 为每个正 $T$ 下零是其内点。[`Low.Path`](../LowLists.lean#L19)、[`Low.list_iff`](../LowLists.lean#L116) 将轨道和标签时长表互译。[`Low.reach_eq`](../LowCounts.lean#L88)、[`Low.exact_pieces`](../LowCounts.lean#L31) 证明按相邻标签变化计至多 $N$ 次、按段计至多 $N+1$ 段、细分至恰好 $N+1$ 段三种说法等价。[`Low.all_reach`](../LowCounts.lean#L102) 只取有限预算的并。[`Low.physical_stlc`](../LowCounts.lean#L60)、[`Low.physical_uniform`](../LowThreshold.lean#L44) 连接到下面的三维表述。

[`Access.fixed_time_switches`](../LocalFinite.lean#L69) 从有限解析族和 STLC 推出 $\forall T>0\ \exists N_T$，采用缩小时间后的正则开片与反向拼接。[`Low.Uniform`](../LowThreshold.lean#L36) 则要求 $\exists N\ \forall T>0$，邻域半径仍可依赖于 $T$，词还可依赖于终点。[`Low.dimension_lower`](../LowThreshold.lean#L90) 用 C.1 并单列零维，[`Low.least_dimension`](../LowThreshold.lean#L126) 取三维仿射反例，在上述同一定义下证明失败维数集合的最小元为 3。

### 物理时钟和两个给定场

`main.tex` 的状态取 [`State`](../../SwitchFlows.lean#L21)。乘积范数用于局部估计，[`euclidean`](../../SwitchGeometry.lean#L14) 定义原三坐标中的欧氏开球。[`inradius`](../../SwitchGeometry.lean#L18) 是包含 0 的候选半径集合的实数上确界。使用上确界推回整球覆盖时先证明上有界，见 [`supremal_ball`](../../PhysicalRadius.lean#L15) 和 [`radius_iff`](../../PhysicalRadius.lean#L31)。没有要求边界也可达。

| 原稿 | 入口和口径 |
|---|---|
| 单段流与有限拼接 | [`Physical.Segment`](../../PhysicalSegment.lean#L16) 在闭区间每点要求原方程的区间内导数，时长严格正。[`Physical.segment_iff`](../../PhysicalSegment.lean#L44) 连接开段导数加闭段连续的写法。[`Physical.Segment.unique`](../../PhysicalSegment.lean#L64)、[`Physical.Path.unique`](../../PhysicalWords.lean#L46) 在场为 $C^1$ 时给出同输入同初值的唯一终点。 |
| $\mathcal A_T(N)$ | [`Physical.Path`](../../PhysicalWords.lean#L20) 顺次连接 [`Physical.segments`](../../PhysicalWords.lean#L24) 的非空表，长度至多 $N+1$，总时长严格小于 $T$。[`Physical.reach`](../../PhysicalWords.lean#L79) 改按 [`Physical.changes`](../../PhysicalWords.lean#L74) 逐次比较相邻标签计数。连续场上 [`Physical.compact_nonempty`](../../PhysicalWords.lean#L96) 合并同标签，[`Physical.reach_eq`](../../PhysicalWords.lean#L115) 给出集合相等，含 $N=0$。[`Physical.all`](../../PhysicalWords.lean#L27) 只并有限表。 |
| (1.1)、(1.2) | [`Two.Affine.fields`](../../TwoAffine.lean#L16) 和 [`Two.Quadratic.fields`](../../TwoQuadratic.lean#L16) 以 `false,true` 分别标记 $F_-,F_+$。[`Two.Affine.analytic`](../../TwoAffine.lean#L20)、[`Two.Quadratic.analytic`](../../TwoQuadratic.lean#L20) 给出处处解析。[`Physical.affine_minimal`](../../PhysicalMinimum.lean#L83) 证明仿射且非常值、任一有限 $C^1$ 族若 STLC 则至少两场、有限常场族若 STLC 则切换有统一界。常场分组见 [`Physical.Translations.bounded`](../../PhysicalTranslations.lean#L89)。 |
| 两种输入 | 固定场表的标签为 `Bool`。[`Physical.blend`](../../PhysicalModes.lean#L18) 的每个标签为 [`Physical.Weight`](../../PhysicalModes.lean#L16)，即 $p\in[0,1]$。[`Physical.blend_injective`](../../PhysicalModes.lean#L25) 用 $F_-(0)\ne F_+(0)$ 区分场。[`Physical.Coding.reach_eq`](../../PhysicalModes.lean#L103) 将两种物理表分别等同于 [`Two.End`](../../TwoFlows.lean#L20) 和 [`Two.PC`](../../TwoFlows.lean#L21)，内部编码 $u=2p-1$。[`Physical.binary_iff`](../../PhysicalEmbedding.lean#L89) 和 [`Physical.pure_iff`](../../PhysicalEmbedding.lean#L71) 刻画只含端值的表及其终点。 |
| STLC 与任何固定段数的失效 | [`Physical.affine`](../../PhysicalCounter.lean#L78)、[`Physical.quadratic`](../../PhysicalCounter.lean#L85) 各自给两类输入的 [`Physical.Genuine`](../../PhysicalCounter.lean#L17)。其中 `ball` 是 $\forall T>0\;\exists N\in\mathbb N\;\exists r>0$ 的整球覆盖，`missed` 是 $\forall N\;\exists\delta>0\;\forall 0<T\le\delta\;\forall z<0$，$(0,0,z)$ 均不可达。两结论都保留严格时间条件。 |
| 定理 1.1 | [`Two.Paper.simple_theorem11`](../../PaperSimpleResults.lean#L34) 按第 2–3 节证明。[`Two.Paper.theorem11`](../../PaperTheorems.lean#L34) 从第 4–5 节的尖锐估计推出同一结论。展开 [`Two.Theorem11`](../../TwoMain.lean#L55)，每对场的两种输入都满足 $N_*\asymp T^{-\gamma}$、$R_\infty\asymp T^9$，同阶切换数给出 $c_0T^9$ 球。 |
| 定理 1.2 和 (1.3) | [`Two.Paper.affine_law`](../../PaperTheorems.lean#L38)、[`Two.Paper.quadratic_law`](../../PaperTheorems.lean#L46) 每个结论都是两个 [`Physical.Law`](../../PhysicalLaw.lean#L17) 的合取，先端值后区间。每个系统的解析性、常数正性、实际正时间拼接、开负轴阻断及两侧极限均在证明中给出。[`Physical.least`](../../PhysicalRadius.lean#L51)、[`Physical.budget_iff`](../../PhysicalRadius.lean#L57) 对 $T>0$ 识别最小切换数。 |
| 时间和预算量词 | [`Physical.Law`](../../PhysicalLaw.lean#L17) 的 `switches`、`ratio` 给出 $N_*T^\gamma\to C_*$ 和比值趋 1。`miss` 对 $NT^\gamma\to\lambda<C_*$ 排除整条开负轴。`finite` 含 $\lambda=0,C_*$，`infinite` 处理 $NT^\gamma\to\infty$，`unrestricted` 处理所有有限词的并。`uniform` 给出对全部整数预算的一致绝对误差趋零。对 $\lambda=C_*$ 只用归一化内半径趋零，不据此断言有限时刻可达性。 |

[`Physical.minBudget`](../ExtendedBudget.lean#L18) 在带顶元素的自然数中取下确界。[`Physical.minBudget_top`](../ExtendedBudget.lean#L30) 将空集最小值的约定落实为“没有任何成功预算时取 $\infty$”，[`Physical.minBudget_le`](../ExtendedBudget.lean#L39) 对任意有限 $N$ 给出成功的充要条件。[`Physical.allowed`](../ExtendedBudget.lean#L74) 在 $\infty$ 处取所有有限词之并。[`Physical.ballRadius`](../ExtendedBudget.lean#L96) 在扩充非负实数中定义原坐标中心内半径，[`Physical.Law.locally_bounded`](../ExtendedBudget.lean#L118) 和 [`Physical.ballRadius_real`](../ExtendedBudget.lean#L107) 对小 $T$ 同时识别每个预算的实数半径。[`Physical.minBudget_pc`](../ExtendedBudget.lean#L59) 和 [`Physical.ballRadius_pc`](../ExtendedBudget.lean#L99) 给出凸化的两个弱不等式。

令 $P=2k+1$，前两对取 $k=4$。端值用 $(m,j)=(2,3)$，区间用 $(1,5)$。[`Two.radiusProfile`](../../SharpObstruction.lean#L18) 在 $\lambda>0$ 取 $R_*[1-(C_*/\lambda)^{j-1}]_+$，在零取 0。[`Physical.Law`](../../PhysicalLaw.lean#L17) 的自然数参数依次是 $P,j-1$。两条尖锐定理代入的数值如下。

| 对 | $C_{\rm end}$，$\gamma=2$ | $C_{\rm pc}$，$\gamma=1/2$ | $R_*$ |
|---|---|---|---|
| 仿射 | $(105815808/3079914925)^{1/2}$ | $(1170450000/295795029397)^{1/4}$ | $123196597/11287019520$ |
| 二次 | $9216\sqrt{35}/175$ | $20\sqrt7/49$ | $7/(9\cdot2^{29})$ |

[`Physical.CompleteLaw`](../MCSSLaws.lean#L14) 保留旧结论，外层自然数参数取 $P,j$。[`Physical.scaledBudget`](../MixedLimit.lean#L15)、[`Physical.limitProfile`](../MixedLimit.lean#L22) 允许 $N(T)$ 在有限值和 $\infty$ 之间变化。[`Physical.Law.mixed`](../MixedLimit.lean#L77) 及 [`Physical.Law.mixed_miss`](../MixedLimit.lean#L99) 以正侧极限统一处理两端。$\lambda=0$ 时极限为零，$\lambda=\infty$ 时为 $R_*$。取有限 $\lambda<C_*$ 时，存在同一个充分小的时间界，对每个 $z<0$ 都不可达。

[`Physical.Law.threshold`](../CriticalBudget.lean#L28) 分别对 $N_*(T)$ 和 $N_*(T)-1$ 证明缩放极限为 $C_*$、内半径均为 $o(T^P)$，且小时间下前者有正半径、后者半径为零。[`Physical.Law.integer_tests`](../IntegerBudget.lean#L27) 使用阈值两侧的向下、向上取整。[`Physical.half_affine`](../CriticalBudget.lean#L86)、[`Physical.half_quadratic`](../CriticalBudget.lean#L87) 证明时间减半时两个比值分别趋于 $4,\sqrt2$。[`Physical.Law.power_ball`](../CriticalBudget.lean#L63) 包含 $P=9$ 的 $T^{10}$ 球结论。

[`Low.one_curve`](../LowMinimal.lean#L27) 还给出一般有限维单场的精确小时间可达集，即同一条正向轨道在 $(0,T)$ 上的像。若所有场只在零附近为常量，[`Low.constant_spans`](../LowMinimal.lean#L45) 由小时间局部可控性推出速度集正张成，[`Low.constant_bound`](../LowMinimal.lean#L64) 以场的数目作为统一段数界。[`Low.germ_representatives`](../LowGermCount.lean#L17) 选取局部代表，[`Low.two_germs`](../LowMinimal.lean#L70) 在非零维证明至少两个不同的场芽。合在 [`Low.minimal_failure`](../LowMinimal.lean#L81) 中，在小时间局部可控却没有统一次数界时，维数至少为三，至少有两个场芽，且有场在原点附近非常量。对多项式场，最后一项排除了次数零。

### 第 3 页的比较

* [`Low.Towards`](../LowConvention.lean#L19) 明确朝向零的定义和约定自达。[`Low.reverse_path`](../LowReverse.lean#L33)、[`Low.reverse_duration`](../LowReverse.lean#L36)、[`Low.reverse_changes`](../LowReverse.lean#L77) 用负场反向，保留每段正性、总时长及切换次数。[`Low.Punctured.nonempty_words`](../LowConvention.lean#L42) 与 [`Low.towards_uniform`](../LowConvention.lean#L69) 补上正时长自达，不使用 Petrov 分类。
* [`Access.Kawski.rhs`](../KawskiMove.lean#L25) 是四维比较系统 $(u,x_1,x_1^3,x_3^2-x_2^7)$。[`Access.Kawski.ode_eq`](../KawskiEquations.lean#L43) 在 $A,T\ge0$ 下把逐点有界可测输入的绝对连续解与积分端点集等同。[`Access.Kawski.Input.representative`](../KawskiBounded.lean#L19) 处理零测集上的代表。[`Access.Kawski.prescribed_ode`](../KawskiEquations.lean#L54) 对每个 $A>0$、每个指定的 $T>0$ 给出邻域。[`Access.Kawski.AtMost`](../KawskiSigns.lean#L19) 以按时间排列的严格异号交替计数，[`Access.Kawski.sign_obstruction`](../KawskiInput.lean#L82) 证明固定上界下短时 $x_4\ge0$，不必另加 $x_1(T)=0$。[`Access.Kawski.piece_bound`](../KawskiPieces.lean#L70) 和 [`Access.Kawski.two_pieces`](../KawskiComparison.lean#L66) 分别给分段常值时的上界和不取等的例子。
* [`Access.Kawski.near_zero`](../RankKawski.lean#L110)、[`Access.AffineRank.near_zero`](../RankAffine.lean#L78)、[`Access.QuadraticRank.near_zero`](../RankQuadratic.lean#L76) 直接算括号并验证零附近满秩，[`Access.FullRank.reversed`](../AccessibleLie.lean#L40) 处理反向。[`Relax.measurable_cell`](../MeanControl.lean#L41)、[`Relax.Window.pulses`](../MeanPulse.lean#L56)、[`Relax.Window.approx`](../MeanApproximation.lean#L81) 用每格均值配时，略去零段，以冻结状态的局部误差和 Gronwall 估计得到同终时逼近。[`Access.local_access`](../Accessible.lean#L49) 与 [`Access.interior_transfer`](../AccessExact.lean#L38) 利用剩余时间从目标反向取得开片，再反转末段，得到精确可达。见 [`Relax.measurable_interior`](../MeanTransfer.lean#L68)、[`Access.Kawski.two_field_stlc`](../KawskiControl.lean#L66) 及 [`Access.Kawski.comparison`](../KawskiComparison.lean#L56)。这里没有随逼近精度一致的段数上界。
* 对两对场，[`Relax.mix_approx`](../MeanTransfer.lean#L24)、[`Relax.mixed_interior`](../MeanTransfer.lean#L62) 和 [`Physical.affine_compare`](../RadiusComparison.lean#L72)、[`Physical.quadratic_compare`](../RadiusComparison.lean#L75) 对充分小的 $0<S<T$ 证明 $R_\infty^{\rm pc}(S)\le R_\infty^{\rm end}(T)\le R_\infty^{\rm pc}(T)$。[`Physical.affine_transfer`](../RadiusComparison.lean#L78)、[`Physical.quadratic_transfer`](../RadiusComparison.lean#L82) 给出首项常数的夹逼。有限预算的结论另由下文给出。
* [`Physical.signed_pair`](../ContextBounds.lean#L13)、[`Physical.drift_zero`](../ContextBounds.lean#L21) 核对 $p=(1+u)/2$ 及零漂移。[`Physical.projected_quadratic`](../ContextBounds.lean#L28) 验正交关系。[`Physical.long_piece`](../ContextBounds.lean#L49) 仅从第 3 页写出的严格不等式推出 $K_0>(35/1152)^{1/5}\tau^{-2/5}$。该段引述的两项外稿估计未在这里用作本稿结论的依据。

## 第 2 节　坐标、比较与三段闭合　[第 4–6 页](../../../input-mcss-19p/manuscript.pdf#page=4)

`coordinates.tex` 中 $\hat t$ 表示共同变换后的时间，$s=\int p\,d\hat t$ 表示活跃时间。[`Two.Paper.Normal`](../../PaperCoordinates.lean#L14)、[`Two.Paper.Data`](../../PaperCoordinates.lean#L35) 是核对坐标而设的中间命题。三组场分别有无条件实例，族的参数要求 $k\ge4$。为比较标量解，可进一步把 $\eta$ 换成 $\eta-\psi(x)$，所以相应 Lean 状态的第二坐标已减去曲线值。

| 原稿 | Lean 中的实现和假设 |
|---|---|
| (2.1) | [`Two.Paper.affine_normal`](../../PaperCoordinates.lean#L67)、[`Two.Paper.quadratic_normal`](../../PaperQuadratic.lean#L87)、[`Two.Paper.family_normal`](../../PaperFamily.lean#L55) 给出局部解析共轭、正时钟、切于恒等且逐点固定竖轴。[`Two.Paper.vertical_division`](../../PaperCoordinates.lean#L49) 给出乘 $w$ 的余项。[`Two.Transport.duration_trip`](../../ClockIntegral.lean#L81)、[`Two.Transport.accurate`](../../ClockError.lean#L41) 及 [`Two.Paper.Normal.center_clocks`](../../PaperReturn.lean#L37) 控制逐段积分和总时误差。[`Two.Paper.Normal.chart`](../../PaperCenter.lean#L127) 使用局部有效的延拓，回代物理时间保留常值标签。 |
| (2.2)、(2.3) | [`Two.Paper.affine_data`](../../PaperCoordinates.lean#L79) 取 $(c,\nu,\nu_1,\beta,d)=(3/2,2/3,-17/3,3/2,369589791/1120)$，见附录 B。[`Two.Paper.quadratic_data`](../../PaperQuadData.lean#L81) 取 $(1,1/2,1/8,1,7/16)$。[`Two.Paper.Quad.free_coefficient`](../../PaperQuadData.lean#L19) 和 [`Two.Paper.Quad.minimum`](../../PaperQuadData.lean#L26) 核对 $w=z-x^3-y^2$ 下的八次系数 $b^2+b/2-3/8$ 及 $b=-1/4$。[`Two.Paper.Data.local_speeds`](../../PaperPatch.lean#L40) 给出局部单调和偏导数界。 |
| 活跃时钟与 (2.4) | [`Two.Trip.half_clock`](../../ActiveClock.lean#L107) 在终点 $x=0$ 时给 $2L=\hat\tau$。[`Two.active_slope`](../../ActiveClock.lean#L26)、[`Two.endpoint_slope`](../../ActiveClock.lean#L34)、[`Two.slope_mode`](../../ActiveClock.lean#L37) 在 $p>0$ 和 $b\le1$ 间精确互换，$b=2-1/p$，时长 $(2-b)h>0$。[`Two.Paper.Normal.horizontal_legs`](../../PaperActive.lean#L32)、[`Two.Paper.Normal.jump`](../../PaperActive.lean#L98) 处理真实段与 $p=0$ 的下降段，后者在 $\hat t$ 中严格花时。[`Two.Trip.compress`](../../SharpCount.lean#L43) 和 [`Two.Trip.live_bound`](../../LiveCount.lean#L56) 在合并后给 $q\le N/m+1$，$q$ 按实际活跃段数计算。 |
| (2.5) | [`Two.Trip.double_moment`](../../ActiveClock.lean#L119) 将加权积分化为活跃时钟积分。[`Two.Relative.actual`](../../RelativeHeight.lean#L91)、[`Two.Room.energy_replace`](../../RelativeCompare.lean#L25)、[`Two.Relative.key`](../../RelativeKey.lean#L35) 给出 [`Two.Key`](../../RelativeKey.lean#L26) 的三项估计。真实解和标量解在同一输入及各段时长上同步，$E=\beta\int (y-\psi(x))^2 ds$，$J=\int x^{2k} ds$，$U$ 取整条真实轨道的高度绝对值峰值。[`Two.Key.negative`](../../PeakScale.lean#L46) 处理负轴终点。所有常数独立于词长。 |
| (2.6) | [`Two.Paper.transverse_eq`](../../PaperCoefficient.lean#L40)、[`Two.Paper.coefficient_analytic`](../../PaperCoefficient.lean#L63) 处理 $c_g$ 的积分表示，[`Two.Paper.Active.integrating`](../../PaperIntegrating.lean#L30)、[`Two.Paper.Active.integrating_bound`](../../PaperIntegrating.lean#L57)、[`Two.Paper.Active.second`](../../PaperIntegrating.lean#L44) 给出 $(Me)'$、因子控制和二阶导数。[`Two.Paper.Normal.integration`](../../PaperIntegrating.lean#L96) 将估计用于小词的活跃段。 |
| (2.7) 和引理 2.1 | [`Two.Profile.linear_bound`](../../ProfileSigned.lean#L55) 证明单侧导数条件下的 $u^2 h^3/12$ 下界与等号情形。[`Two.Flat.coarse`](../../CoarsePeak.lean#L75) 用正向穿越和分段代价得到 $E\ge c_0 r^{j+2}/q^{j-1}$。这里只需小时间、$x$ 回零且 $r>0$，无需预设高度为负。 |
| (2.8) | [`Two.Key.scale`](../../PeakScale.lean#L94) 的结论 [`Two.ScaleLaw`](../../PeakScale.lean#L87) 对负轴终点同时给出 $0<r\le L$、$q>0$、$q^{j-1}Lr^{2k-j-2}\ge c$ 和 $qL^\gamma$ 的正下界。[`Two.ScaleLaw.compare`](../../PeakCompare.lean#L42) 给预算有界时的可比性。$k=4$ 时 $2k-j-2=6-j$。 |

引理 2.1 的 [`Two.Paper.CoarseCost`](../../PaperLaw.lean#L41) 先取系统和类别相关的 $c_0,\delta>0$，再对任一新时钟下总时长至多 $\delta$ 的辅助词应用估计。这是第 2 节局部坐标和小时间的范围。[`Two.Paper.affine`](../../PaperResults.lean#L12)、[`Two.Paper.quadratic`](../../PaperResults.lean#L17)、[`Two.Paper.family`](../../PaperResults.lean#L22) 具体化 [`Two.Paper.Conclusions`](../../PaperLaw.lean#L46)。

[`Two.Leg.integral_join`](../IntegralJoin.lean#L14)、[`Two.Reduction.realise`](../ReducedTrip.lean#L15) 还证明合并同场邻段保留总时长、所有连续被积函数的活跃积分，以及闭弧上每个逐点谓词是否处处成立。因此峰值连同每次向下跳跃的两个端点都得到保留。[`Two.Reduction.EffectiveCoarse`](../ReducedCoarse.lean#L15) 在原分割上以合并后的 $q$ 同时给出 $q>0$、$m q\le N+m$ 与引理的下界，见 [`Two.Reduction.affine_coarse`](../ReducedCoarse.lean#L39)、[`Two.Reduction.quadratic_coarse`](../ReducedCoarse.lean#L44)、[`Two.Reduction.family_coarse`](../ReducedCoarse.lean#L49)。

式 (2.8) 和随后的可比性也按相同的 $q$ 读取。先用 [`Two.Shape.smooth_trip`](../../SharpJoin.lean#L25) 和 [`Two.Reduction.realise`](../ReducedTrip.lean#L15) 把原短词合并为 $v$。其负轴终点、$L$ 和 $r$ 不变，[`Two.Reduction.live_schedule`](../ReducedSchedule.lean#L87) 给出 `v.liveCount` 恰为 $q$。把 [`Two.ScaleLaw`](../../PeakScale.lean#L87) 和 [`Two.ScaleLaw.compare`](../../PeakCompare.lean#L42) 用于 $v$ 即可。后者使用 $qT^\gamma$ 的上界。若 $NT^\gamma\le H$ 且 $T^\gamma\le1$，由 [`Two.Reduction.switches`](../ReducedSchedule.lean#L126) 和 $m\ge1$，可取上界 $H+1$。因此只约束真实变化数，原分割的长度可任意大。

### 式 (2.7) 和 (4.3) 中的下界符号

两式都把 $u$ 用作导数绝对值的下界。正文没有单列 $u\ge0$。[`Two.Profile.SignedBelow`](../../ProfileSigned.lean#L14) 按非负幅度理解，要求 $u\ge0$ 且有固定的 $\sigma\in\{-1,1\}$，在开区间内满足 $\sigma f'\ge u$ 或 $\sigma f''\ge u$。在非退化闭区间上，一阶估计取 $f$ 连续、内部可导。二阶估计再取 $f'$ 连续、内部可导。

若把 $u$ 量化到全体实数，两式均不成立。取 $I=[0,1]$、$u=-1$、$f(t)=(1+t)^2/100$。两阶导数分别为 $(1+t)/50$ 和 $1/50$，恒正且绝对值均大于 $u$，但

$$
\int_0^1 f^2=\frac{2^5-1}{5\cdot10^4}=\frac{31}{50000}<\frac1{720}<\frac1{12}.
$$

实际使用时，[`Two.Paper.Selection.ArcData.relative_cost`](../../PaperMiddlePrice.lean#L36) 对保留段取 $(1-\theta)|x|$，其中 $0<\theta<1$。[`Two.Paper.Selection.ArcData.discarded`](../../PaperDiscardArc.lean#L98) 对删段取 $c\delta\zeta L^2/2>0$，应用 [`Two.Paper.Selection.ArcData.linear_abs`](../../PaperWindowCost.lean#L81)。引理 2.1 的 [`Two.Flat.window`](../../CoarseLeg.lean#L32) 用 [`Two.Leg.soft_linear`](../../SharpFar.lean#L18) 直接吸收误差，也证明了相应系数非负。这些符号条件均在证明中得到，八条编号结果没有增加此前提。

### 引理 2.2

取 $\sigma=B^{1/5}$。[`Two.Paper.ClosingLaw`](../../PaperClose.lean#L17) 对每个 $0<\varepsilon<1$ 给出 $Q,R>0$。对充分小的 $\sigma>0$，只要 $|\eta_0|\le Q\sigma^2$，原坐标半径 $(1-\varepsilon)\sigma^5$ 的球内每一点均可从逆像 $\xi(0,\eta_0,-\sigma^5)$ 以三段严格正时长 $+,-,+$ 到达，总时长至多 $R\sigma$。这涵盖原稿 $\eta_0=o(B^{2/5})$ 的条件。

1. [`Two.Paper.Blowup.scaled`](../../PaperVerticalScale.lean#L85)、[`Two.Paper.Blowup.canonical`](../../PaperCanonicalScale.lean#L38) 逐项证明 $(\sigma,\sigma^2,\sigma^5,\sigma)$ 缩放后的解析延拓。[`Two.Paper.Blowup.word`](../../PaperLimitReturn.lean#L24)、[`Two.Paper.Blowup.endpoint_xy`](../../PaperLimitReturn.lean#L33)、[`Two.Paper.Blowup.endpoint_symmetric`](../../PaperLimitReturn.lean#L44) 给出极限三段轨线及 $(a,2a,a)$ 上的 $-1+2\beta(c-\kappa/2)^2a^5/5$。
2. [`Two.Paper.Blowup.horizontal_det`](../../PaperLimitJacobian.lean#L49) 给出 $\kappa a$，[`Two.Paper.Blowup.vertical_pos`](../../PaperLimitJacobian.lean#L67)、[`Two.Paper.Blowup.regular`](../../PaperLimitJacobian.lean#L73) 证明 $a>0$ 时正则。参数依赖由 [`Two.Variation.local_endpoint`](../../VariationSolution.lean#L72) 在连续函数空间的积分方程上证明，沿极限解使用 [`Two.Paper.Blowup.cube_zero`](../../PaperLimitVariation.lean#L49) 的三次幂为零。[`Two.Paper.Blowup.local_leg`](../../PaperLimitEndpoint.lean#L57)、[`Two.Paper.Blowup.three_map`](../../PaperLimitTriple.lean#L46) 连接实际解和局部端点映射。
3. [`Two.Paper.Blowup.local_tube`](../../PaperLimitOpen.lean#L50)、[`Two.Paper.Blowup.tube`](../../PaperLimitTube.lean#L40) 应用带参数逆函数定理及紧性。[`Two.Paper.Blowup.target_estimate`](../../PaperTargetScale.lean#L43) 控制原球的缩放误差，[`Two.Paper.Blowup.word_back`](../../PaperScaleWord.lean#L49)、[`Two.Paper.Blowup.back_short`](../../PaperTubeClosing.lean#L21) 把正时间拼接拉回。[`Two.Paper.Blowup.close`](../../PaperTubeClosing.lean#L46) 推出上述闭合律。实例为 [`Two.Paper.Blowup.affine`](../../PaperBlowup.lean#L37)、[`Two.Paper.Blowup.quadratic`](../../PaperBlowup.lean#L41)、[`Two.Paper.Blowup.family`](../../PaperBlowup.lean#L45)。另有基于二维中值论证的 [`Two.Paper.Normal.close`](../../PaperClose.lean#L23)。

[`Two.Paper.ClosingLaw.depth`](../ClosingStatement.lean#L28) 用 $\varepsilon/2$ 留出边界余量。对每个 $0<\varepsilon<1$ 先取 $C_\varepsilon>0$，再对任意 $\eta(B)=o(B^{2/5})$ 及充分小的 $B>0$，从 $\xi(0,\eta(B),-B)$ 覆盖原坐标的**闭**球 $\|p\|_2\le(1-\varepsilon)B$。三段正时长之和 $\le C_\varepsilon B^{1/5}$。此加强包含文中开球。小量函数只影响充分小的范围。

定稿第 199–206 行另从原点出发。[`Two.Paper.Blowup.origin_open`](../OriginOpen.lean#L44)、[`Two.Paper.Blowup.offset_target`](../OriginTarget.lean#L17) 和 [`Two.Paper.Blowup.OffCenter`](../OffCenter.lean#L36) 给 $0<c_1<c_2$，小 $T$ 下中心 $(0,0,c_2T^5)$、半径 $c_1T^5$ 的欧氏开球由 $+,-,+$ 在严格小于 $T$ 的时间内覆盖。[`Two.Paper.Blowup.affine_off_center`](../OffCenter.lean#L68)、[`Two.Paper.Blowup.quadratic_off_center`](../OffCenter.lean#L72) 分别实现两对场。此球不含原点，无法据此推出中心内半径下界。

## 第 3 节　匹配阶的有限词　[第 6–7 页](../../../input-mcss-19p/manuscript.pdf#page=6)

定稿分别使用参考弧的指定活跃时长 $L_0$、实际拼接的活跃时长 $L=\hat\tau/2$、物理总时长 $\tau$。下文第 3、5 节构造中，旧源码的长度参数 `L` 对应 $L_0$。[`Two.Paper.Calibrated`](../ReferenceClock.lean#L20) 对单元给 $\hat\tau=2L-(x_{\rm out}-x_{\rm in})$。[`Two.Paper.Simple.calibrated`](../ActiveDuration.lean#L47)、[`Two.Paper.Sampled.calibrated`](../ActiveDuration.lean#L27) 和 [`Two.Paper.Realization.active_time`](../ActiveDuration.lean#L68) 传至整词。端值类 $L=L_0$，区间类只需 $L/L_0\to1$，两类均有 $\tau/(2L_0)\to1$。

`coordinates.tex` 使用 [`Two.Paper.Data.reference`](../../PaperArc.lean#L135) 选前向与后向参考弧。[`Two.Paper.Data.tent_limit`](../../PaperTent.lean#L62) 证明 (3.1) 的跳点比例及两侧一致极限 $Q_\triangle(t)=\nu\min(t,1-t)$，包括跳点的两侧值。参考弧用来定义节点，实际行进按下述有限段执行。

* 端值使用 [`Two.Paper.Prepared.shoot`](../../PaperEndCell.lean#L41) 逐格射击，再用 [`Two.Paper.merge_falls`](../../PaperMerge.lean#L27) 合并相邻负段。[`Two.Paper.Normal.endpoint_attainment`](../../PaperSampling.lean#L34) 给出至多 $2q+1$ 段，活跃时间为 $L_0$。
* 区间输入在本节用零误差节点。[`Two.Paper.Normal.zero_speed`](../../PaperRolle.lean#L63)、[`Two.Paper.Active.rolle`](../../PaperRolle.lean#L31) 处理速度选择，[`Two.Paper.Straight.pinned_active`](../../PaperPinned.lean#L48)、[`Two.Paper.Straight.pinned_price`](../../PaperPinned.lean#L54) 和 [`Two.Paper.Normal.pinned_attainment`](../../PaperPinnedMesh.lean#L56) 给出含中间下降段的 $q+1$ 段构造。实际活跃时间与参考 $L_0$ 的比趋于 1。[`Two.Paper.sixfold`](../../PaperPinned.lean#L37) 区分此构造的 $1/120$ 与第 5 节居中误差的 $1/720$。
* [`Two.Paper.Normal.simple`](../../PaperSimple.lean#L54) 取等密度，[`Two.Paper.Data.simple_gain`](../../PaperSimpleBudget.lean#L47) 固定足够大的系数，[`Two.Paper.Normal.simple_law`](../../PaperSimpleLaw.lean#L32) 取 $L_0=T/4$，先得 $w=-B$、$B\asymp L_0^{2k+1}$，再加引理 2.2 的三段。[`Two.Paper.SimpleLaw.cover`](../../PaperSimpleLaw.lean#L55) 提供整球。[`Two.Paper.affine_simple`](../../PaperSimpleResults.lean#L11)、[`Two.Paper.quadratic_simple`](../../PaperSimpleResults.lean#L18) 与 [`Two.Paper.family_simple`](../../PaperSimpleResults.lean#L25) 同时给出相应阶。该路径不需要尖锐矩不等式或优化密度。

[`Two.Paper.Join.only`](../../PaperJoin.lean#L20) 保证等高转点唯一。[`Two.Paper.Reference.midpoint`](../../PaperJoin.lean#L81)、[`Two.Paper.Data.turn_ratio`](../TurnRatio.lean#L41) 核对 $s_0=L_0/2+O(L_0^2)$ 与 $s_0/L_0\to1/2$。参考跳只决定节点，实际下降段有正时长。

## 第 4 节　负半轴的必要条件　[第 7–9 页](../../../input-mcss-19p/manuscript.pdf#page=7)

`sharp.tex` 的 $\alpha=2/j$，$A=\int Q^\alpha$、$B=\int Q^{2k}$。本节的 $B$ 是矩，区别于引理 2.2 中的深度。[`Two.NegativeWords`](../../TraceSequence.lean#L32) 记录 $L>0$ 且 $L\to0$ 的归一化负轴词列。[`Two.NegativeWords.bounded_of_budget`](../../MomentBounds.lean#L30) 把物理预算转为所需的计数有界条件。

### 原始词与有效段数

[`Two.Reduction.Reads`](../OriginalSequence.lean#L14) 从任意原标签表序列和正侧趋零的预算 $T_n$ 出发，要求最终 $z_n<0$、原词的真实端点为 $(0,0,z_n)$、物理总时长 $\tau_n<T_n$。只舍弃有限前缀。其后逐词保留高度、编码后的全部标签、相邻变更数、合并后的活跃段数 $q$，并有 $0<L_n\le T_n$ 和 $|2L_n-\tau_n|\le K\tau_n^2$（省略有限平移）。[`Two.Reduction.FromPhysical`](../OriginalMoments.lean#L15) 同时给两种标签的转换和下述两个引理。

[`Two.Reduction.pack`](../ReducedSchedule.lean#L21) 合并相邻同值标签，[`Two.Reduction.q`](../ReducedSchedule.lean#L85) 对结果计活跃段。[`Two.Reduction.reduced`](../ReducedTrip.lean#L48) 保留端点、时间和连续被积函数的活跃积分。合并后的段数为实际变化数加一，且 $mq\le\mathrm{changes}+m$。[`Two.Reduction.BoundedChanges`](../ReducedSequence.lean#L16) 仅要求最终有 $\mathrm{changes}\le N_n$、$L_n\le T_n$、$N_n T_n^\gamma\le C$。原表可以任意多次细分，输入长度无需另受 $N_n+1$ 限制。

### 两条引理的量词

1. [`Two.Paper.Moments41`](../MomentStatements.lean#L21)、[`Two.Reduction.AnyCuts`](../ReducedMoments.lean#L17) 先取严格递增子列和一个非负、两端为零的 $\nu$-Lipschitz 函数 $Q$，再对所有实数 $p_0>0$ 给矩极限。两条矩不等式包括 $Q=0$ 情形。有界预算尺度时再证明 $B>0$。
2. [`Two.Paper.Local42`](../MomentStatements.lean#L32)、[`Two.Paper.Local42.of_budget`](../MomentStatements.lean#L49) 先给同步标量能量的存在性，再对任意这种能量列与低阶矩极限 $A$ 证明 (4.4)。[`Two.Paper.Selection.from_low`](../MomentOnly.lean#L21) 使用该低阶矩收敛即可。因而将任意满足引理 4.1 的子列作为输入便能得到所求下极限，无需假设这是某个预先指定的提取过程。[`Two.Reduction.effectiveCost`](../ReducedSequence.lean#L85) 用合并后的 $q^{j-1}E/L^{j+2}$。[`Two.Paper.affine_moments`](../MomentStatements.lean#L68)、[`Two.Paper.quadratic_moments`](../MomentStatements.lean#L73)、[`Two.Paper.family_moments`](../MomentStatements.lean#L78) 分别给出常数。

| 原稿 | Lean 中的实现和假设 |
|---|---|
| (4.1) | [`Two.Paper.price`](../../PaperLaw.lean#L19) 对端值给 $K=\beta(2c(1-\nu))^2/12$，对区间给 $K=\beta(2c\nu\nu_1)^2/720$。[`Two.Kind.tent_low`](../../DensityTent.lean#L59)、[`Two.Kind.tent_high`](../../DensityTent.lean#L65) 计算两种帐篷矩。 |
| 引理 4.1 的子列 | [`Two.Trip.read_ae`](../../TraceRead.lean#L135)、[`Two.Trip.unit_integral`](../../TraceRead.lean#L123) 处理活跃时钟读值和积分。[`Two.Paper.ScalarRead.derivative`](../../PaperTraceBound.lean#L52)、[`Two.Paper.ScalarRead.l2`](../../PaperTraceBound.lean#L79)、[`Two.Paper.Normal.comparison_limit`](../../PaperTraceJoint.lean#L54) 还原辅助 $Y=y/(cL^2)$ 的几乎处处导数误差、平方积分界及一致极限 $Q^2$。[`Two.Paper.TraceLimit`](../../PaperTraceJoint.lean#L82) 在同一子列上给出非负 $\nu$-Lipschitz、端点为零的 $Q$，依测度收敛、任意 $p_0>0$ 的矩收敛和 $\int \big\vert\,\vert X\vert-Q\,\big\vert^{p_0}\to0$。 |
| (4.2) | [`Two.MomentTest.occupation`](../../SharpOccupation.lean#L16) 给出峰值两侧的占用估计，[`Two.NegativeWords.moments`](../../MomentBounds.lean#L74)、[`Two.Paper.Normal.trace_limit`](../../PaperTraceJoint.lean#L98) 推出 $B\le B_\triangle$ 及 $B\le B_\triangle(A/A_\triangle)^j$。预算尺度有界时再得 $B>0$。实例为 [`Two.Paper.affine_trace`](../../PaperTraceResults.lean#L53)、[`Two.Paper.quadratic_trace`](../../PaperTraceResults.lean#L58)、[`Two.Paper.family_trace`](../../PaperTraceResults.lean#L62)。 |
| (4.3) | [`Two.Profile.quadratic_bound`](../../ProfileSigned.lean#L65) 对任意满足固定单侧二阶导下界的区间证明 $u^2h^5/720$ 与等号条件。[`Two.Profile.quadratic_fit`](../../ProfileQuad.lean#L14) 和 [`Two.Profile.linear_fit`](../../ProfileFit.lean#L55) 对照最优局部形状。 |
| 引理 4.2 的删段 | [`Two.Paper.Selection.Setup.fast`](../../PaperSelection.lean#L85) 控制 $b\ge\nu/2$ 的最长段为 $o(L)$。[`Two.Paper.Selection.ArcData.discarded`](../../PaperDiscardArc.lean#L98)、[`Two.Paper.Selection.Word.holder`](../../PaperSelectSum.lean#L92)、[`Two.Paper.Selection.Setup.discarded`](../../PaperDiscardWord.lean#L55) 给远离零的丢弃部分总长 $D$ 的估计 $c_{\delta,\zeta}L^4D^3\le q^2E'$，其中 $E'$ 用未乘 $\beta$ 的平方积分。[`Two.Paper.Selection.Setup.length_rate`](../../PaperDiscardWord.lean#L79)、[`Two.Paper.Selection.Setup.negligible`](../../PaperDiscardWord.lean#L102) 得到区间情形 $O(L^{k/3})=o(L)$。包括零斜率和任意负斜率。 |
| (4.4) | [`Two.Paper.Selection.Setup.midpoint`](../../PaperRetained.lean#L88)、[`Two.Paper.Selection.Setup.leg_cost`](../../PaperMiddlePrice.lean#L74) 给整段中点及线性或二次代价。[`Two.Paper.Selection.Setup.aggregate`](../../PaperMiddlePrice.lean#L107)、[`Two.Paper.Selection.Setup.retained_mass`](../../PaperRetainedMass.lean#L117)、[`Two.Paper.Selection.Setup.shortfall`](../../PaperRetainedMass.lean#L135) 汇总，分母保持原 $q$。[`Two.Paper.Selection.local_cost`](../../PaperLocalBound.lean#L113) 对同一极限曲线上的任一同步标量能量列证明 $\liminf q^{j-1}E/L^{j+2}\ge K A^j$，需要有界计数尺度。[`Two.Paper.Selection.estimate`](../../PaperLocalBound.lean#L143) 提供主证明所需估计。 |
| (4.5) 与必要性 | [`Two.Jet.criticalRate_eq`](../../MomentNecessary.lean#L26)、[`Two.Jet.critical_necessary`](../../MomentNecessary.lean#L60)、[`Two.NegativeWords.necessary_from`](../../MomentSubsequence.lean#L55) 和 [`Two.NegativeWords.NecessaryLimit`](../../MomentSubsequence.lean#L18) 在取得归一化深度上极限的子列上同时给 $\mu\ge\mu_*$ 和下面的深度界。[`Two.Paper.AxisSequence.limiting_from`](../../PaperAxisSequence.lean#L100)、[`Two.Paper.AxisSequence.depth_from`](../../PaperAxisSequence.lean#L127) 处理 $NT^\gamma\to\lambda<\infty$。实例为 [`Two.Paper.affine_axis`](../../PaperAxisResults.lean#L51)、[`Two.Paper.quadratic_axis`](../../PaperAxisResults.lean#L57)、[`Two.Paper.family_axis`](../../PaperAxisResults.lean#L62)。无预算上限时用 [`Two.NegativeWords.unrestricted_depth`](../../MomentSubsequence.lean#L94)。 |

$$
\mu_*=(KA_\triangle^j/(d B_\triangle))^{1/(j-1)},\quad
C_*=m2^\gamma\mu_*,\quad R_*=d B_\triangle/2^P,
$$

$$
0\le\limsup(-z/L^P)\le d B-K A^j/\mu^{j-1}
\le dB\bigl[1-(\mu_*/\mu)^{j-1}\bigr].
$$

这些界用于任意负轴词，无需假定最优词或达到最大深度。

[`Two.Paper.Record`](../AxisLimsup.lean#L17)、[`Two.Paper.JointAxis`](../JointAxis.lean#L14) 明确提取次序。先取使 $-z/T^P$ 达到上极限的子列，接着提取矩和 $qL^\gamma$ 的子列。有限 $\lambda$ 下有 $\lambda>0$ 及 $\mu_*\le\mu\le\lambda/(m2^\gamma)$。无预算限制时用 [`Two.Paper.select_unrestricted`](../AxisLimsup.lean#L64)。相应实例见 [`Two.Paper.affine_joint_axis`](../JointAxis.lean#L80)、[`Two.Paper.quadratic_joint_axis`](../JointAxis.lean#L86)、[`Two.Paper.family_joint_axis`](../JointAxis.lean#L91)。

## 第 5 节　达到尖锐界的词　[第 9–11 页](../../../input-mcss-19p/manuscript.pdf#page=9)

`sharp.tex` 的 $q=q(L_0)$ 满足 $qL_0^\gamma\to\mu>0$。[`Two.Density`](../../DensityHolder.lean#L25) 要求 $[0,1]$ 上连续、严格正、积分一，涵盖稿件的正 Lipschitz 密度。先固定密度再让 $L_0\to0$。

对实际构造，[`Two.Paper.TypedSample`](../../PaperSchedules.lean#L66) 还逐一量化 Lipschitz 常数。先取 $\mu>0$ 和任意满足该极限的整数值函数 $q$，再给定密度及其在 $[0,1]$ 上的 Lipschitz 界，才选择标量词、原时钟的实际词和逐段时长表。无需让 $q$ 连续。

| 原稿 | Lean 中的实现和假设 |
|---|---|
| (5.1) | [`Two.Paper.grid_exists`](../../PaperMass.lean#L58)、[`Two.Paper.Grid.regular`](../../PaperMassError.lean#L78)、[`Two.Paper.Data.mesh`](../../PaperMesh.lean#L80) 用两条参考弧各自等质量分格，证明格数取整与格长一致估计。[`Two.Paper.Mesh.riemann`](../../PaperRiemann.lean#L24)、[`Two.Paper.Data.riemann`](../../PaperRiemann.lean#L65) 处理两侧中点和。 |
| 端值单元 | [`Two.Paper.Prepared.continuous_residual`](../../PaperEndCell.lean#L25)、[`Two.Paper.Prepared.shoot`](../../PaperEndCell.lean#L41)、[`Two.Paper.Prepared.end_cell`](../../PaperEndCell.lean#L65) 对下降、上升、下降三个正时间段求内点射击。[`Two.Paper.Response.profile`](../../PaperEndProfile.lean#L69) 和 [`Two.Paper.EndCell.FitsLine.cost`](../../PaperEndCost.lean#L44) 给中点线性近似与代价。[`Two.Paper.Mesh.endpoints`](../../PaperEndpoints.lean#L31)、[`Two.Paper.Normal.endpoint_sampling`](../../PaperEndpoints.lean#L57) 和 [`Two.Paper.Measured.merge`](../../PaperMerge.lean#L98) 保留积分和总时长，合并到至多 $2q+1$ 段。 |
| (5.3) | [`Two.Paper.disp_interior`](../../PaperNodes.lean#L27)、[`Two.Paper.Regular.prescribed`](../../PaperPrescribed.lean#L48)、[`Two.Paper.Mesh.sized`](../../PaperSpacing.lean#L67) 实现内部 $D_i=k_2x_i(L_0/(q\rho(s_i/L_0)))^2/12$。每条弧两端的位移为零，中央下降时第二坐标不变。[`Two.Paper.straight_exists`](../../PaperStraight.lean#L45) 用常斜率连接指定节点。 |
| 区间单元 | [`Two.Paper.Straight.model_active`](../../PaperPCModel.lean#L25)、[`Two.Paper.Straight.interior_cost`](../../PaperPCCost.lean#L106)、[`Two.Paper.Straight.boundary_cost`](../../PaperPCCost.lean#L77) 用实际长度 $\ell=h+O(h^2)$ 估计居中二次误差以及接触弧端的例外单元。[`Two.Paper.BlendArc.exists_arc`](../../PaperBlendArc.lean#L35)、[`Two.Paper.Mesh.blends`](../../PaperBlends.lean#L30)、[`Two.Paper.Normal.blend_attainment`](../../PaperBlends.lean#L62) 实现 $q+1$ 段。共享节点不插入额外段。 |
| (5.2) | [`Two.Paper.Normal.sampling`](../../PaperSampling.lean#L50)、[`Two.Paper.Measured.realize`](../../PaperRealization.lean#L40)、[`Two.Key.lift_limits`](../../ScalarLimit.lean#L24)、[`Two.ReturnTransfer.transfer_limits`](../../ClockLimit.lean#L42) 证明 $J/L_0^P\to B_\triangle$，$E/L_0^P\to K\mu^{1-j}\int Q_\triangle^2\rho^{1-j}$。[`Two.Paper.Realization`](../../PaperRealization.lean#L24) 连接标量词、真实归一化词及原系统词，终点横误差为 $O(L_0^{2k+2})$。[`Two.Paper.SamplingLaw`](../../PaperSchedules.lean#L84) 给带原标签和实际时长的输入表。见 [`Two.Paper.affine_samples`](../../PaperSampleResults.lean#L12)、[`Two.Paper.quadratic_samples`](../../PaperSampleResults.lean#L19)、[`Two.Paper.family_samples`](../../PaperSampleResults.lean#L26)。 |
| 密度优化 | [`Two.Density.lower`](../../DensityHolder.lean#L49) 给 $A_\triangle^j$ 下界。[`Two.Kind.normalized_density`](../../DensityPositive.lean#L56)、[`Two.Kind.normalized_lip`](../../DensityPositive.lean#L97)、[`Two.Kind.normalized_limit`](../../DensityOptimal.lean#L51) 用 $(Q_\triangle+\zeta)^\alpha$ 归一化，[`Two.Kind.density_inf`](../../DensityOptimal.lean#L66) 识别下确界。无需令正密度在端点为零。 |
| 取整和整球恢复 | [`Two.Paper.block_limit`](../../PaperBudget.lean#L30) 对 $q=\lceil\mu/L_0^\gamma\rceil$ 给出所需极限。[`Two.Paper.sample_tune`](../../PaperTune.lean#L44)、[`Two.Paper.SectionLaw.depth`](../../PaperSection.lean#L21)、[`Two.Paper.Realization.with_budget`](../../PaperBudget.lean#L38) 处理 $L_0=sT$、坐标逆像上的深度及三段余量。[`Two.Paper.Prefix`](../../PaperPrefix.lean#L21) 表示整个球共用固定前缀，任一目标再接三段，长度至多 $N+1$，总时长严格小于 $T$。[`Two.Paper.affine_physical`](../../PaperPhysicalRecovery.lean#L59)、[`Two.Paper.quadratic_physical`](../../PaperPhysicalRecovery.lean#L65)、[`Two.Paper.family_physical`](../../PaperPhysicalRecovery.lean#L71) 以原标签给出实例。 |

[`Two.Paper.Normal.development`](../../PaperDevelopment.lean#L32) 汇合必要性、实际构造和内半径上下界。[`Two.Paper.affine_development`](../../PaperTheorems.lean#L11)、[`Two.Paper.quadratic_development`](../../PaperTheorems.lean#L18)、[`Two.Paper.family_development`](../../PaperTheorems.lean#L25) 逐一消去通用定理的坐标、余项界、沿轴截面及解析性假设。第 1 节两对和第 6 节多项式族的尖锐结论均可由此读取。

[`Two.Paper.Reference.fractions`](../FractionalTime.lean#L71) 对参考格与实际格比较相同的局部时长比例。[`Two.Paper.EndCell.tracks`](../FractionalTime.lean#L37)、[`Two.Paper.Straight.tracks`](../FractionalTime.lean#L50) 保留端值与常凸组合两种情形。[`Two.Density.strict_cost`](../StrictDensity.lean#L13) 还证明连续且处处正的固定密度不能取得下确界，见[固定平滑](SAMPLES.md)。

[`Two.Paper.charge`](../StrictCharge.lean#L22) 具体为端值 $2q+3$、区间 $q+3$。固定 $C_*<x<y$ 和低于 $x$ 对应极限半径的正系数 $r$，[`Two.Paper.SampleLaw.strict_recovery`](../StrictCharge.lean#L65) 选 $0<s<1/2$、固定正 Lipschitz 密度和 $q$。此后对所有充分小的 $T$ 和每个 $NT^\gamma\ge y$，构造以 $L_0=sT$ 为参数，**含末三段**的计费上界严格小于 $N$。整个 $rT^P$ 球共用前缀，末三段随目标改变，物理总时长严格小于 $T$。给定 $\lambda>C_*$ 可从下方选择 $x,y$，包括 $\lambda=\infty$。

## 第 6 节　多项式族　[第 11–12 页](../../../input-mcss-19p/manuscript.pdf#page=11)

`family.tex` 的 (6.1) 为 [`Two.Family.fields`](../../TwoFamily.lean#L16)。先固定自然数 $k\ge4$，再给时间预算。[`Two.Paper.Poly.formula`](../../PaperFamily.lean#L41)、[`Two.Paper.family_normal`](../../PaperFamily.lean#L55)、[`Two.Paper.family_data`](../../PaperFamily.lean#L71) 使用原坐标、原时钟和 $\psi=x^2$，$(c,\nu,\nu_1,\beta,d)=(1,1/2,1/2,1,1)$。[`Physical.family_balance`](../../PhysicalPolynomial.lean#L103) 在物理输入上给出 $z=E-J$。[`Physical.family`](../../PhysicalCounter.lean#L88) 给出两类有限输入的 STLC 及固定切换数阻断。

推论 6.1 为 [`Two.Paper.family_law`](../../PaperTheorems.lean#L52)。端值 $\gamma=k-2$、$K=1/12$，区间 $\gamma=(k-3)/2$、$K=1/2880$。第 4 节的 $A_\triangle=4^{-2/j}/(1+2/j)$、$B_\triangle=4^{-2k}/(2k+1)$，常数见 [`Two.Family.switchConstant`](../../SharpResults.lean#L81) 和 [`Two.Family.radiusConstant`](../../SharpResults.lean#L80)，半径归一化用 $T^{2k+1}$。[`Two.Family.unbounded`](../../PeakCompare.lean#L65) 证明随次数变化的两类指数均无统一上界。

[`Two.Paper.family_close`](../ClosingStatement.lean#L65)、[`Two.Paper.family_joint_axis`](../JointAxis.lean#L91) 和 [`Physical.family_complete`](../MCSSLaws.lean#L54) 在同一 $k$ 上使用 $P=2k+1$、$d=1$。此时 $C_*=m2^\gamma(KA_\triangle^j/B_\triangle)^{1/(j-1)}$、$R_*=B_\triangle/2^P$。删去部分的活跃长度为 $O_{\delta,\zeta}(L^{k/3})=o(L)$，闭合余时 $O(L_0^{P/5})=o(L_0)$。[`Physical.arbitrarily_high`](../MCSSLaws.lean#L63) 对任意实上界用同一 $k$ 同时超过两个指数界，并附两类整球结论。这里没有声称估计常数对 $k$ 一致。

## 附录 A　四场的全奇偶预算　[第 12–14 页](../../../input-mcss-19p/manuscript.pdf#page=12)

`four.tex` 的 [`field`](../../SwitchFlows.lean#L31) 为 $(\epsilon,\delta,12x^2-80y^4)$，两个速度分量独立取正负一。[`arc_iff`](../../SwitchFlows.lean#L95) 给出显式多项式流的唯一性。原文件中的 [`counterexample`](../../Switching.lean#L54)、[`negative_requires_many`](../../SwitchLower.lean#L174)、[`matching`](../../Switching.lean#L31) 和 [`odd_exact`](../../Switching.lean#L22) 原样保留。[`Physical.four_reach`](../../PhysicalFour.lean#L57)、[`Physical.four`](../../PhysicalFour.lean#L64) 把该系统接到按真实切换计数的物理表。

| 原稿 | Lean 中的实现和假设 |
|---|---|
| (A.1) | [`Four.track_continuous`](../../FourTrace.lean#L44)、[`Four.track_finish`](../../FourTrace.lean#L35)、[`Four.cost_integral`](../../FourIntegral.lean#L40)、[`Four.gain_integral`](../../FourIntegral.lean#L49) 给整条轨线及两个实际积分。[`Four.integrals`](../../FourInequality.lean#L54) 对非空水平回零词及 $\mathrm{changes}\le N$ 推出 $N>0$、$12\int x^2\ge\tau^3/N^2$、$80\int y^4\le\tau^5$ 及高度为二者之差。 |
| 奇数、匹配阶与方形速度 | [`Four.odd_balanced`](../../FourRatioWitness.lean#L46)、[`Four.odd_perfect`](../../FourRatioWitness.lean#L72) 给交替峰值和单帐篷，[`Four.Rank.dilation_speed`](../../FourRankSaw.lean#L92) 给 $-2/D_N^4$。[`Physical.four_matching`](../../PhysicalFourLaw.lean#L21) 覆盖 $0<T\le1$ 的 $1/T<N_*\le1/T+2$。若横向速度改为整个正方形，[`Four.Square.comparison`](../../FourSquare.lean#L143)、[`Four.Rank.square_open`](../../FourRankSquare.lean#L54) 证明任意 $T>0$ 时零次切换不够、一次足够。 |
| 零、一次切换 | [`Four.Groups.finite_fiber`](../../FourSlices.lean#L33)、[`Four.Groups.empty_two`](../../FourSlices.lean#L52) 用两条对角线以外的有限高度排除任何内点。[`Four.single`](../../FourAxis.lean#L47) 精确区分能到达负轴和拥有内点。 |
| 两次切换 | [`Four.Groups.one_diagonal`](../../FourTriangles.lean#L30)、[`Four.Groups.triangle_height`](../../FourTriangles.lean#L118) 给 $\sum_i\tau_i^3(1-\tau_i^2)$。[`Four.Rank.signed_rank`](../../FourRankSmall.lean#L40)、[`Four.Rank.signed_gap`](../../FourRankSmall.lean#L27)、[`Four.Rank.two_open`](../../FourRankSmall.lean#L71) 使用两张带符号参数图。遇到末段为零时省去该段。阈值严格为 $T>1$。 |
| 偶数 $N\ge4$ 的排除情形 | [`Four.Groups.decreasing`](../../FourDeficit.lean#L35)、[`Four.Groups.half`](../../FourDeficit.lean#L48)、[`Four.Groups.strict_range`](../../FourDeficit.lean#L73) 证明 $N-1/2<D_N<N$。[`Four.Groups.failed_price`](../../FourTurnFailure.lean#L76) 处理未转向或转向值非正的情形。[`Four.Groups.zero_cut`](../../FourSame.lean#L17)、[`Four.Groups.same`](../../FourSame.lean#L67) 处理中间回到 $y=0$ 及首末同号，用 $h=\min(h_0,h_N)$ 得 $V\le(1-2h)^4$、$U\ge(1-h)^3/(N-1/2)^2$，此处总时长已归一为 1。 |
| 三组 Jensen | [`Four.Groups.counts`](../../FourGroups.lean#L54)、[`Four.Groups.tally_sums`](../../FourGroups.lean#L69) 按相邻 $\delta$ 的异号、双正和双负分类。[`Four.Groups.jensen`](../../FourJensen.lean#L51)、[`Four.Groups.across`](../../FourJensen.lean#L64)、[`Four.Groups.capacity_exact`](../../FourDeficit.lean#L109)、[`Four.Groups.optimum`](../../FourCapacity.lean#L20)、[`Four.Groups.groups`](../../FourCapacity.lean#L45) 给两层代价与等号条件，$R=\sqrt{8/(A^{-2}+B^{-2})}$，$M+R\le D_N$。 |
| 最优词和等号刻画 | [`Four.even_balanced`](../../FourRatioWitness.lean#L77)、[`Four.even_perfect`](../../FourRatioWitness.lean#L104) 构造 $U=D_N^{-2}$、$V=1$。[`Four.Groups.Parts.template`](../../FourGroupEquality.lean#L19) 给改变组唯一峰值 $1/(2D_N)$、另两组个数相差一且各自等分 $P(N-1)/(4D_N)$。[`Four.Groups.maximum`](../../FourGroupResult.lean#L56) 对 $N\ge1$ 证明目标最大值。[`Four.Groups.physical_maximizer`](../../FourGroupResult.lean#L110) 在偶数 $N\ge4$、总时长一及水平回零时给出 $\sqrt{V/U}=D_N$ 当且仅当用足 $N$ 次且合并后满足 [`Four.Groups.Shape`](../../FourGroupUpper.lean#L42)。 |
| 精确判据 | [`Four.Rank.saw_return`](../../FourRankSaw.lean#L97)、[`Four.Rank.saw_open`](../../FourRankSaw.lean#L117) 用首两段和伸缩方向证明正则性。[`Four.Groups.physical_iff`](../../FourGroupResult.lean#L127)、[`Physical.four_least`](../../PhysicalFourLaw.lean#L16) 给出下述判据。另有 [`Four.exact_iff`](../../FourExact.lean#L24) 的直接构造。 |
| 内半径 | [`Four.Rank.block_value`](../../FourRankCorrection.lean#L52)、[`Four.Rank.block_speed`](../../FourRankCorrection.lean#L56) 得 $-1+16a^3$ 和 $48a^2$。[`Four.Rank.correct`](../../FourRankTube.lean#L98) 从深度 $B$ 用四个严格正时长段覆盖 $(1-\varepsilon)B$ 球，耗时 $<4B^{1/3}$。[`Four.Rank.uniform`](../../FourRankFill.lean#L101)、[`Physical.four_inradius`](../../PhysicalFourLaw.lean#L30)、[`Physical.four_asymptotics`](../../PhysicalFourLaw.lean#L42) 给含 $0,\infty$ 和所有有限词并集的极限。 |

$$
D_N=\begin{cases}N&N\text{ odd},\\1+((N-1)^2-1)/\sqrt{(N-1)^2+1}&N\text{ even},\end{cases}
\qquad 0\in\operatorname{int}\mathcal A_T(N)\iff N\ge2\ \land\ T>1/D_N.
$$

对 $T>0$，首个满足 $N\ge2$ 且 $D_N>1/T$ 的整数就是最小切换数。[`Four.negative_iff`](../../FourDepth.lean#L62) 更给出 $z<0$ 时的负轴精确可达条件 $N\ge1$ 且 $-z<T^5-T^3/D_N^2$。[`Four.unbounded_axis`](../../FourAxis.lean#L65) 对所有有限词的并给 $-z<T^5$。

写 $f(x)=[1-x^{-2}]_+$，$f(0)=0$。[`Four.effective_radius`](../../FourEffectiveBall.lean#L27) 在 $0<T\le1/512$、**所有**自然数 $N$ 上给出

$$
0\le f(NT)-R_N(T)/T^5\le 210T^{2/3}+510T\le274T^{2/3}.
$$

[`Four.effective_ball`](../../FourEffectiveBall.lean#L48) 相应覆盖半径 $T^5[f(NT)-210T^{2/3}-510T]_+$ 的欧氏开球。该下界在取正部前可能为负，内点的充要条件仍按 $D_N$ 判断。

[`Physical.p_derivative`](../FourMixed.lean#L52) 对 $s\ge1$ 核对 $P'(s)=s(s^2+3)/(s^2+1)^{3/2}>1$。[`Physical.four_budgets`](../FourMixed.lean#L14) 在每个 $T>0$ 给最小成功整数和扩充半径。[`Physical.four_mixed`](../FourMixed.lean#L28) 允许 $N(T)$ 同时出现有限和无限值，$NT\to\lambda$ 时极限为 $[1-\lambda^{-2}]_+$，两端分别取 $0,1$。上式的有限误差界及等号形状属基线已证的加强。

## 附录 B　仿射坐标与系数　[第 14–15 页](../../../input-mcss-19p/manuscript.pdf#page=14)

`affine.tex` 采用首坐标为 1 的增广列向量。以下解析公式允许有符号的坐标参数 $r$。实际可达性始终只用正时间。

| 原稿 | Lean 中的实现和假设 |
|---|---|
| 坐标与场变换 | [`Two.Affine.Flow.matrices`](../../AffineMatrix.lean#L26)、[`Two.Affine.Flow.cancel`](../../AffineMatrix.lean#L40)、[`Two.Affine.Flow.chart_tangent`](../../MatrixMotion.lean#L71)、[`Two.Affine.Flow.change_tangent`](../../MatrixMotion.lean#L98) 构造 $\exp(-rM_-)Q$ 和横坐标局部逆。[`Two.Affine.Flow.out_back`](../../MatrixCoordinates.lean#L37)、[`Two.Affine.Flow.back_out`](../../MatrixCoordinates.lean#L42)、[`Two.Affine.Flow.fixed_axis`](../../MatrixCoordinates.lean#L53)、[`Two.Affine.Flow.clock_pos`](../../MatrixCoordinates.lean#L62) 验证局部互逆、逐点固定竖轴以及 $1-87z>0$。[`Two.Affine.Flow.push`](../../MatrixPush.lean#L53)、[`Two.Affine.Flow.forward_equation`](../../MatrixTransport.lean#L33)、[`Two.Affine.Flow.reverse_equation`](../../MatrixTransport.lean#L51)、[`Two.Affine.Flow.matrix_clocks`](../../MatrixClock.lean#L13) 给出两向速度和时钟。 |
| 加权展开 | [`Two.Affine.Flow.pulled_deriv`](../../AffineMatrix.lean#L49)、[`Two.Affine.Flow.pulled_expansion`](../../MatrixB.lean#L112)、[`Two.Affine.Flow.inverse_expansion`](../../MatrixC.lean#L112) 从矩阵微分方程得有限展开与解析余项。[`Two.Affine.Flow.gradeX`](../../MatrixWeighted.lean#L26)、[`Two.Affine.Flow.gradeZ`](../../MatrixWeighted.lean#L64)、[`Two.Affine.Flow.gradeG`](../../MatrixWeighted.lean#L113)、[`Two.Affine.Flow.gradeH`](../../MatrixWeighted.lean#L125) 用权 $(1,2)$ 验证低阶项。 |
| (B.1) | [`Two.Affine.Flow.varying`](../../MatrixJet.lean#L15) 保留可变的三、四次系数，[`Two.Affine.Flow.affjet`](../../MatrixJet.lean#L49) 给每个实数 $l$ 的八阶系数 $\frac32(l+2549/16)^2-369589791/1120$ 以及 $O(r^9)$ 余项。[`Two.Affine.Flow.minimizing`](../../MatrixJet.lean#L54) 验证极小值。 |
| 固定 $x$ 的导数 | [`Two.Affine.Flow.derivatives`](../../MatrixRadial.lean#L70)、[`Two.Affine.Flow.fixed_eta`](../../MatrixFixed.lean#L75) 控制沿曲线两个偏导及定横坐标的偏导。[`Two.Affine.Flow.ψ_expansion`](../../MatrixChange.lean#L47)、[`Two.Affine.Flow.g_expansion`](../../MatrixScale.lean#L32)、[`Two.Affine.Flow.h_expansion`](../../MatrixScale.lean#L49)、[`Two.Affine.Flow.speed_values`](../../MatrixSpeed.lean#L81)、[`Two.Affine.Flow.curvature`](../../MatrixHessian.lean#L61) 给 $\psi=3x^2/2+19x^3+O(x^4)$，$g=2x+21x^2+O(x^3)$，$v=2/3-17x/3+O(x^2)$ 和 $H_{\eta\eta}(0,0)=3$。 |
| 另一路不变图检算 | [`Two.Affine.Graph.poly_minus`](../../GraphPolynomial.lean#L59)、[`Two.Affine.Graph.poly_plus`](../../GraphPolynomial.lean#L65) 对显式多项式检验残差。[`Two.Affine.Graph.equation`](../../GraphSolution.lean#L77)、[`Two.Affine.Graph.initial`](../../GraphSolution.lean#L39) 证明真实图的方程及初值。[`Two.Affine.Graph.agreement`](../../GraphCompare.lean#L63) 在 $\vert x\vert\le R,\vert Y\vert\le R^2$ 给出图和多项式的 $O(R^{10})$ 一致差。[`Two.Affine.Graph.node_partial`](../../GraphNode.lean#L41)、[`Two.Affine.Graph.graph_check`](../../GraphCheck.lean#L58) 在指定节点重得 $-369589791/1120$，并控制九阶余项。 |

**任意正时间的补充。** [`Certificate.Sample.matrix_path`](../../SampleCompleteness.lean#L62)、[`Certificate.Sample.endpoint_iff`](../../SampleCompleteness.lean#L82)、[`Certificate.Sample.both`](../../SampleGlobal.lean#L68) 把两个物理可达集精确写成有限正时长矩阵乘积。

## 附录 C　一维、二维与正时长自达　[第 16–17 页](../../../input-mcss-19p/manuscript.pdf#page=16)

### 原假设和结论

设有限指标族 $F=(F_i)_{i\in I}$ 在零处实解析，实维数为 1 或 2。[`Low.proposition_C1`](../LowPlane.lean#L101) 的控制论前提只有每个正时间下不限制有限词长的 STLC。[`Low.C1_lists`](../LowThreshold.lean#L51) 改写为实际标签时长表的结论。记 $K=\max\{5,|I|\}$，则

$$
\forall T>0\ \exists r>0\ \forall x\in B(0,r)\ \exists w,\quad
1\le |w|\le K,\quad \mathrm{changes}(w)\le K-1,\quad
(\forall(i,h)\in w,\ h>0),\quad 0<\tau(w)<T,\quad
0\xrightarrow{w}x .
$$

$r$ 可依赖于 $T$，$K$ 在 $T$ 之前固定。取 $x=0$ 得 [`Low.C1_return`](../LowThreshold.lean#L67)。更强的 [`Low.C1_germ_lists`](../LowGermCount.lean#L37) 允许输入前提 [`Low.Punctured`](../LowConvention.lean#L16) 仅将零约定为自达，输出仍对球心给出受同一界约束的真回路。[`Low.C1_distinct`](../LowCardinality.lean#L65) 对不同函数计数，[`Low.germs`](../LowGermCount.lean#L14)、[`Low.C1_germs`](../LowGermCount.lean#L23) 对零附近相同的函数再合并，得到以不同场芽个数为准的界。保留原标签，代表元的选择只用到有限性及 [`Low.STLC.relabel`](../LowCardinality.lean#L55)、[`Low.Covers.relabel`](../LowCardinality.lean#L46) 的局部一致性。

### 消去空词和一维情形

[`Low.flow_analytic`](../LowFlow.lean#L25)、[`Low.flow_deriv`](../LowFlow.lean#L39) 从实解析场导出局部流及其时间导数。[`Low.Short`](../LowWords.lean#L65) 在内部允许零目标使用空词。[`Low.positive_cover`](../LowFlow.lean#L105) 假设在 $T/2$ 内以至多 $k$ 段覆盖，选一个共同的 $0<d\le T/4$，对每个足够近的目标 $x$ 先取逆流起点 $\Phi_i^{-d}(x)$，再由 [`Low.flow_back`](../LowFlow.lean#L89) 提供从该点到 $x$ 的正时长段。原词可能为空，添段后的词一定非空，总时长严格小于 $T$，段数至多 $k+1$。逆时间只用来选起点。这个引理对任一标签成立，在水平情形取非零水平场。

一维时 [`Low.line_signs`](../LowLine.lean#L51) 由严格支撑泛函的阻断证明两个符号都出现。[`Low.one_piece`](../LowLine.lean#L62)、[`Low.both_sides`](../LowLine.lean#L40) 各用一段覆盖相应开半边，[`Low.line`](../LowLine.lean#L71) 添段后给更强的两段界。

### 平面初速正锥

1. [`Low.velocityCone`](../LowHull.lean#L13)、[`Low.spans_iff`](../LowHull.lean#L37) 将有限正组合与正张成联系起来。若正锥为全平面，[`Low.balance`](../LowBalance.lean#L32) 取得每一项严格正的平衡系数，[`Low.Spans.columns`](../LowCone.lean#L14) 找到两个独立列。对每个场使用一次，按固定次序把时长写成 $ra_i$。[`Low.normalized_endpoint`](../LowCone.lean#L75) 在 $r=0$ 解析延拓除以 $r$ 的端点映射，[`Low.Spans.coefficients`](../LowReturn.lean#L36) 用隐函数定理只调整两项。[`Low.Spans.returns`](../LowReturn.lean#L69) 对每个 $T>0$ 及所有充分小的 $r>0$ 给满秩正时回路，并以同一顺序覆盖邻域。[`Low.Spans.plane_cover`](../LowReturn.lean#L117) 的段数恰取每场一次，无需再添一段。
2. 若无直线，[`Low.Pointed.separate`](../LowHull.lean#L82) 给出严格分离非零初速的线性泛函。[`Low.Trip.weight`](../LowPointed.lean#L19) 采用 $s'=\sum_i h_i\|F_i(0)\|$（逐段求和），有限性使它与非零初速场上的总时长可比。[`Low.Trip.deviation`](../LowPointed.lean#L28) 同时估计轨道位移和端点的线性泛函，[`Low.STLC.not_pointed`](../LowPointed.lean#L91) 吸收短时间误差并推出矛盾。零初速场的贡献由实际位移控制，未将它们从轨道中删除。
3. [`Low.STLC.plane_cases`](../LowHull.lean#L155) 表明余下情形经可逆线性换元后为水平线或上闭半平面，[`Low.both_horizontal`](../LowAxis.lean#L103) 给两向水平场。以下分析朝下的短轨道，朝上用竖坐标反射。

### 三段以内的竖直位移

[`Low.Dip`](../LowHitting.lean#L77)、[`Low.Parametric`](../LowFamilies.lean#L20) 要求固定非空标签表，时长函数在参数零处解析且取零，充分小的正参数给真实路径。[`Low.Parametric.positive`](../LowFamilies.lean#L36) 和 [`Low.Parametric.length_bound`](../LowEstimates.lean#L70) 给每段严格正及总时长 $O(r)$。

* 若某场初速向下，使用 [`Low.germ_sign`](../LowGerm.lean#L27) 判断横向偏移的符号。[`Low.dip_vertical`](../LowTests.lean#L21) 用横向场校正，恒为零时略去校正。[`Low.Rect.correction`](../LowEstimates.lean#L54) 给时长 $O(r)$ 和高度改变量 $O(r^2)$。
* 其余情形在两侧分别令 $u=\pm x>0$。[`Low.orbit_exists`](../LowOrbit.lean#L102)、[`Low.Orbit.equation`](../LowOrbit.lean#L21) 构造轨道图。[`Low.select_side`](../LowSupport.lean#L83) 由有限解析芽的顺序取固定的最低出向图 $a$ 和最高入向图 $d$。[`Low.Rect.hit`](../LowHitting.lean#L33)、[`Low.Rect.time_bound`](../LowEstimates.lean#L44) 保证从入向图下方正时回轴，耗时 $O(u)$。若 $a<d$，[`Low.dip_direct`](../LowTests.lean#L50) 用两段完成。
* 设 $\Delta=a-d\ge0$，$S_Z(a)=Q_Z-P_Za'$。若零初速场的 $S_Z(a)\sim-bu^k$，$b>0$，[`Low.horizontal_rate`](../LowDistance.lean#L38) 给插入段上 $|u/r-1|\le Ct$。[`Low.inserted_height`](../LowAsymptotic.lean#L14) 对任一正侧趋零的插入时间 $\sigma$ 给 $(v-a(u))/(\sigma r^k)\to-b$。若 $\Delta\sim Au^n$ 且 $k<n$，用 $\sigma=C r^{n-k}$。[`Low.crossing_limit`](../LowCrossing.lean#L23) 在**移动后的横坐标**比较，得到 $(v-d(u))/r^n\to A-Cb$。[`Low.insert_below`](../LowCrossing.lean#L42) 令 $Cb>A$。若两图在零附近重合，[`Low.insert_coincident`](../LowCrossing.lean#L52) 取 $\sigma=r$。[`Low.dip_insert`](../LowTests.lean#L57) 随后用正时间入向场回轴，合计至多三段。

### 试探全失败时的移动图

[`Low.no_dip_gap`](../LowAlternative.lean#L16)、[`Low.no_dip_stationary`](../LowAlternative.lean#L23) 对首项逐一比较，失败时有 $S_Z(a)\ge-C\Delta$，包括 $\Delta\equiv0$。[`Low.slope_dominates`](../LowGerm.lean#L89)、[`Low.Orbit.in_support`](../LowSupport.lean#L42)、[`Low.Orbit.out_support`](../LowSupport.lean#L18) 控制有水平初速的场。[`Low.log_deriv`](../LowGerm.lean#L65) 控制 $u|\Delta'|$，[`Low.moving_active`](../LowMoving.lean#L48)、[`Low.moving_still`](../LowMoving.lean#L72)、[`Low.Side.uniform`](../LowMoving.lean#L113) 给 $g_\theta=a-\theta\Delta$ 上对所有场和 $0\le\theta\le1$ 一致的下界。[`Low.no_dip_guard`](../LowAlternative.lean#L61) 合并左右两侧。

[`Low.glue_c1`](../LowGlue.lean#L67) 和 [`Low.Guard.graph_c1`](../LowGlue.lean#L122) 利用轴上函数值、斜率均为零，证明 $G(t,x)=g_{Ht}(x)$ 跨轴为 $C^1$。取足够大的 $H$，图上 $S_F(g_{Ht})+H\Delta\ge0$。[`Low.Guard.local_control`](../LowBarrier.lean#L24)、[`Low.clearance_deriv`](../LowBarrier.lean#L50) 只需在 $w=v-G<0$ 处有 $w'\ge Kw$。[`Low.scalar_nonneg`](../LowRate.lean#L62) 对负的最小值应用中值定理，短区间满足 $K\Delta t<1$ 即可排除穿越。[`Low.arc_guard`](../LowBarrier.lean#L67)、[`Low.trip_guard`](../LowBarrier.lean#L95) 按全词累计时间拼接，段数任意。因 $G(t,0)=0$，[`Low.Guard.obstruction`](../LowBarrier.lean#L113) 禁止负竖轴端点，[`Low.guard_excludes`](../LowPlane.lean#L16) 与 STLC 矛盾。这里以短区间比较实现正文的负部 Gronwall 步骤。

### 覆盖整个邻域

[`Low.analytic_excursion`](../LowPlane.lean#L25)、[`Low.both_excursions`](../LowPlane.lean#L30) 和 [`Low.Dip.interval`](../LowHitting.lean#L81) 以反射和介值定理得到两向区间。[`Low.vertical`](../LowPlane.lean#L48)、[`Low.extend_axis`](../LowPlane.lean#L58)、[`Low.four_pieces`](../LowPlane.lean#L65) 先在 $T/4$ 内完成竖向部分，再在 $T/4$ 内用两张局部流图之一补至目标横坐标。目标在轴上时直接略去末段。[`Low.axis_five`](../LowPlane.lean#L79) 应用正时长添段，[`Low.plane`](../LowPlane.lean#L93) 将五段分支与全平面分支合并。

[`Low.lower_interval_fixed`](../LowPlane.lean#L41) 是固定时间预算后选择插入时长的另一条证明。主入口的依赖核对要求经过趋零时长、重合图及移动图，排除这条替代证明、固定预算定理和三维反例。正时长自达是主结果的推论。详见[依赖测试](cases.tsv)及[独立复核](dependencies.log)。

## 第 18–19 页和边界

[第 18 页](../../../input-mcss-19p/manuscript.pdf#page=18)描述的 Online Resource 1 只带四场的部分形式证明。其声明范围和作者声明保持原样。本工作目录另有上述完整证明及[单独的样例说明](SAMPLES.md)。外部文献的历史归属、Petrov 的八类组合、另两篇手稿的全部结果、参考文献与贡献声明未转写为定理。脚本的搜索过程、浮点环境和第三方库的实现也不列为 Lean 结论。对这些段落的处理逐项标在[索引](INDEX.md)中。
