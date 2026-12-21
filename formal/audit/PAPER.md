# 冻结长稿与 Lean 声明对照

以 [14 页 main.pdf](../../main.pdf) 和同目录分节 TeX 为准。[机器可读对照](crosswalk.tsv) 给出公式或结论起始页、TeX 标签、源文件与行号。Lean 文件和行号来自 [声明索引](declarations.tsv)，链接显示的常量名前统一补 `Switching.`。用 [Full.lean](../Full.lean) 导入全部证明。除另有说明，时间趋零均指从右趋零，阈值和半径都在原系统中计算。[构建与审计](../FULL.md) 和 [样例](SAMPLES.md) 分列。

## §1　题意和主结论　[第 1–2 页](../../main.pdf#page=1)

[main.tex](../../main.tex#L56) 的状态取 [`State`](../SwitchFlows.lean#L21)。乘积范数用于局部估计，[`euclidean`](../SwitchGeometry.lean#L14) 定义原三坐标中的欧氏开球。[`inradius`](../SwitchGeometry.lean#L18) 是包含 0 的候选半径集合的实数上确界。使用上确界推回整球覆盖时先证明上有界，见 [`supremal_ball`](../PhysicalRadius.lean#L15) 和 [`radius_iff`](../PhysicalRadius.lean#L31)。没有要求边界也可达。

| 原稿 | 入口和口径 |
|---|---|
| 单段流与有限拼接 | [`Physical.Segment`](../PhysicalSegment.lean#L16) 在闭区间每点要求原方程的区间内导数，时长严格正。[`Physical.segment_iff`](../PhysicalSegment.lean#L44) 连接开段导数加闭段连续的写法。[`Physical.Segment.unique`](../PhysicalSegment.lean#L64)、[`Physical.Path.unique`](../PhysicalWords.lean#L46) 在场为 $C^1$ 时给出同输入同初值的唯一终点。 |
| $\mathcal A_T(N)$ | [`Physical.Path`](../PhysicalWords.lean#L20) 顺次连接 [`Physical.segments`](../PhysicalWords.lean#L24) 的非空表，长度至多 $N+1$，总时长严格小于 $T$。[`Physical.reach`](../PhysicalWords.lean#L79) 改按 [`Physical.changes`](../PhysicalWords.lean#L74) 逐次比较相邻标签计数。连续场上 [`Physical.compact_nonempty`](../PhysicalWords.lean#L96) 合并同标签，[`Physical.reach_eq`](../PhysicalWords.lean#L115) 给出集合相等，含 $N=0$。[`Physical.all`](../PhysicalWords.lean#L27) 只并有限表。 |
| (1.1)、(1.2) | [`Two.Affine.fields`](../TwoAffine.lean#L16) 和 [`Two.Quadratic.fields`](../TwoQuadratic.lean#L16) 以 `false,true` 分别标记 $F_-,F_+$。[`Two.Affine.analytic`](../TwoAffine.lean#L20)、[`Two.Quadratic.analytic`](../TwoQuadratic.lean#L20) 给出处处解析。[`Physical.affine_minimal`](../PhysicalMinimum.lean#L83) 证明仿射且非常值、任一有限 $C^1$ 族若 STLC 则至少两场、有限常场族若 STLC 则切换有统一界。常场分组见 [`Physical.Translations.bounded`](../PhysicalTranslations.lean#L89)。 |
| 两种输入 | 固定场表的标签为 `Bool`。[`Physical.blend`](../PhysicalModes.lean#L18) 的每个标签为 [`Physical.Weight`](../PhysicalModes.lean#L16)，即 $p\in[0,1]$。[`Physical.blend_injective`](../PhysicalModes.lean#L25) 用 $F_-(0)\ne F_+(0)$ 区分场。[`Physical.Coding.reach_eq`](../PhysicalModes.lean#L103) 将两种物理表分别等同于 [`Two.End`](../TwoFlows.lean#L20) 和 [`Two.PC`](../TwoFlows.lean#L21)，内部编码 $u=2p-1$。[`Physical.binary_iff`](../PhysicalEmbedding.lean#L89) 和 [`Physical.pure_iff`](../PhysicalEmbedding.lean#L71) 刻画只含端值的表及其终点。 |
| STLC 与任何固定段数的失效 | [`Physical.affine`](../PhysicalCounter.lean#L78)、[`Physical.quadratic`](../PhysicalCounter.lean#L85) 各自给两类输入的 [`Physical.Genuine`](../PhysicalCounter.lean#L17)。其中 `ball` 是 $\forall T>0\;\exists N\in\mathbb N\;\exists r>0$ 的整球覆盖，`missed` 是 $\forall N\;\exists\delta>0\;\forall 0<T\le\delta\;\forall z<0$，$(0,0,z)$ 均不可达。两结论都保留严格时间条件。 |
| 定理 1.1 | [`Two.Paper.simple_theorem11`](../PaperSimpleResults.lean#L34) 走 §2–3。[`Two.Paper.theorem11`](../PaperTheorems.lean#L34) 也从 §4–5 推出。展开 [`Two.Theorem11`](../TwoMain.lean#L55)，每对场的两种输入都满足 $N_*\asymp T^{-\gamma}$、$R_\infty\asymp T^9$，同阶切换数给出 $c_0T^9$ 球。 |
| 定理 1.2 和 (1.3) | [`Two.Paper.affine_law`](../PaperTheorems.lean#L38)、[`Two.Paper.quadratic_law`](../PaperTheorems.lean#L46) 每个结论都是两个 [`Physical.Law`](../PhysicalLaw.lean#L17) 的合取，先端值后区间。每个系统的解析性、常数正性、实际正时间拼接、开负轴阻断及两侧极限均在证明中给出。[`Physical.least`](../PhysicalRadius.lean#L51)、[`Physical.budget_iff`](../PhysicalRadius.lean#L57) 对 $T>0$ 识别最小切换数。 |
| 时间和预算量词 | [`Physical.Law`](../PhysicalLaw.lean#L17) 的 `switches`、`ratio` 给出 $N_*T^\gamma\to C_*$ 和比值趋 1。`miss` 对 $NT^\gamma\to\lambda<C_*$ 排除整条开负轴。`finite` 含 $\lambda=0,C_*$，`infinite` 处理 $NT^\gamma\to\infty$，`unrestricted` 处理所有有限词的并。`uniform` 给出对全部整数预算的一致绝对误差趋零。对 $\lambda=C_*$ 只用归一化内半径趋零，不据此断言有限时刻可达性。 |

令 $P=2k+1$，前两对取 $k=4$。端值用 $(m,j)=(2,3)$，区间用 $(1,5)$。[`Two.radiusProfile`](../SharpObstruction.lean#L18) 在 $\lambda>0$ 取 $R_*[1-(C_*/\lambda)^{j-1}]_+$，在零取 0。[`Physical.Law`](../PhysicalLaw.lean#L17) 的自然数参数依次是 $P,j-1$。两条尖锐定理代入的数值如下。

| 对 | $C_{\rm end}$，$\gamma=2$ | $C_{\rm pc}$，$\gamma=1/2$ | $R_*$ |
|---|---|---|---|
| 仿射 | $(105815808/3079914925)^{1/2}$ | $(1170450000/295795029397)^{1/4}$ | $123196597/11287019520$ |
| 二次 | $9216\sqrt{35}/175$ | $20\sqrt7/49$ | $7/(9\cdot2^{29})$ |

**同一预算下的加强。** [`Physical.Bands.affine`](../PhysicalSeparation.lean#L69)、[`Physical.Bands.quadratic`](../PhysicalSeparation.lean#L75)、[`Physical.Bands.family`](../PhysicalSeparation.lean#L80) 证明 [`Physical.Bands.Separation`](../PhysicalSeparation.lean#L48)。设 $\gamma_e,\gamma_p$ 为两种指数。对充分小的 $T>0$，整数范围

$$
\left\lceil 2C_{\rm pc}/T^{\gamma_p}\right\rceil\le N,\qquad NT^{\gamma_e}\le C_{\rm end}/2
$$

非空。每个这样的 $N$ 都有 [`Physical.Bands.Contrast`](../PhysicalSeparation.lean#L29)。区间输入覆盖 $R_*T^P/2$ 球，端值输入错过整条开负轴，两可达集严格包含。此预算内到达负轴的任何区间输入都用过严格内部的 $p$。端值取 $\lceil 2C_{\rm end}/T^{\gamma_e}\rceil$ 也能覆盖该球，区间在 $NT^{\gamma_p}\le C_{\rm pc}/2$ 也受阻。这里只给出了充分小时间的存在量词。具体有限时间证书列在 [样例表](SAMPLES.md)。

## §2　局部坐标、任意词下界和三段闭合　[第 2–5 页](../../main.pdf#page=2)

[coordinates.tex](../../coordinates.tex#L1) 中 $\hat t$ 表示共同变换后的时间，$s=\int p\,d\hat t$ 表示活跃时间。[`Two.Paper.Normal`](../PaperCoordinates.lean#L14)、[`Two.Paper.Data`](../PaperCoordinates.lean#L35) 是核对坐标而设的中间命题。三组场分别有无条件实例，族的参数要求 $k\ge4$。为比较标量解，可进一步把 $\eta$ 换成 $\eta-\psi(x)$，所以相应 Lean 状态的第二坐标已减去曲线值。

| 原稿 | Lean 中的实现和假设 |
|---|---|
| (2.1) | [`Two.Paper.affine_normal`](../PaperCoordinates.lean#L67)、[`Two.Paper.quadratic_normal`](../PaperQuadratic.lean#L87)、[`Two.Paper.family_normal`](../PaperFamily.lean#L55) 给出局部解析共轭、正时钟、切于恒等且逐点固定竖轴。[`Two.Paper.vertical_division`](../PaperCoordinates.lean#L49) 给出乘 $w$ 的余项。[`Two.Transport.duration_trip`](../ClockIntegral.lean#L81)、[`Two.Transport.accurate`](../ClockError.lean#L41) 及 [`Two.Paper.Normal.center_clocks`](../PaperReturn.lean#L37) 控制逐段积分和总时误差。[`Two.Paper.Normal.chart`](../PaperCenter.lean#L127) 使用局部有效的延拓，回代物理时间保留常值标签。 |
| (2.2)、(2.3) | [`Two.Paper.affine_data`](../PaperCoordinates.lean#L79) 取 $(c,\nu,\nu_1,\beta,d)=(3/2,2/3,-17/3,3/2,369589791/1120)$，见附录 B。[`Two.Paper.quadratic_data`](../PaperQuadData.lean#L81) 取 $(1,1/2,1/8,1,7/16)$。[`Two.Paper.Quad.free_coefficient`](../PaperQuadData.lean#L19) 和 [`Two.Paper.Quad.minimum`](../PaperQuadData.lean#L26) 核对 $w=z-x^3-y^2$ 下的八次系数 $b^2+b/2-3/8$ 及 $b=-1/4$。[`Two.Paper.Data.local_speeds`](../PaperPatch.lean#L40) 给出局部单调和偏导数界。 |
| 活跃时钟与 (2.4) | [`Two.Trip.half_clock`](../ActiveClock.lean#L107) 在终点 $x=0$ 时给 $2L=\hat\tau$。[`Two.active_slope`](../ActiveClock.lean#L26)、[`Two.endpoint_slope`](../ActiveClock.lean#L34)、[`Two.slope_mode`](../ActiveClock.lean#L37) 在 $p>0$ 和 $b\le1$ 间精确互换，$b=2-1/p$，时长 $(2-b)h>0$。[`Two.Paper.Normal.horizontal_legs`](../PaperActive.lean#L32)、[`Two.Paper.Normal.jump`](../PaperActive.lean#L98) 处理真实段与 $p=0$ 的下降段，后者在 $\hat t$ 中严格花时。[`Two.Trip.compress`](../SharpCount.lean#L43) 和 [`Two.Trip.live_bound`](../LiveCount.lean#L56) 在合并后给 $q\le N/m+1$，$q$ 按实际活跃段数计算。 |
| (2.5) | [`Two.Trip.double_moment`](../ActiveClock.lean#L119) 将加权积分化为活跃时钟积分。[`Two.Relative.actual`](../RelativeHeight.lean#L91)、[`Two.Room.energy_replace`](../RelativeCompare.lean#L25)、[`Two.Relative.key`](../RelativeKey.lean#L35) 给出 [`Two.Key`](../RelativeKey.lean#L26) 的三项估计。真实解和标量解在同一输入及各段时长上同步，$E=\beta\int (y-\psi(x))^2 ds$，$J=\int x^{2k} ds$，$U$ 取整条真实轨道的高度绝对值峰值。[`Two.Key.negative`](../PeakScale.lean#L46) 处理负轴终点。所有常数独立于词长。 |
| (2.6) | [`Two.Paper.transverse_eq`](../PaperCoefficient.lean#L40)、[`Two.Paper.coefficient_analytic`](../PaperCoefficient.lean#L63) 处理 $c_g$ 的积分表示，[`Two.Paper.Active.integrating`](../PaperIntegrating.lean#L30)、[`Two.Paper.Active.integrating_bound`](../PaperIntegrating.lean#L57)、[`Two.Paper.Active.second`](../PaperIntegrating.lean#L44) 给出 $(Me)'$、因子控制和二阶导数。[`Two.Paper.Normal.integration`](../PaperIntegrating.lean#L96) 将估计用于小词的活跃段。 |
| (2.7) 和引理 2.1 | [`Two.Profile.linear_bound`](../ProfileSigned.lean#L55) 证明单侧导数条件下的 $u^2 h^3/12$ 下界与等号情形。[`Two.Flat.coarse`](../CoarsePeak.lean#L75) 用正向穿越和分段代价得到 $E\ge c_0 r^{j+2}/q^{j-1}$。这里只需小时间、$x$ 回零且 $r>0$，无需预设高度为负。 |
| (2.8) | [`Two.Key.scale`](../PeakScale.lean#L94) 的结论 [`Two.ScaleLaw`](../PeakScale.lean#L87) 对负轴终点同时给出 $0<r\le L$、$q>0$、$q^{j-1}Lr^{2k-j-2}\ge c$ 和 $qL^\gamma$ 的正下界。[`Two.ScaleLaw.compare`](../PeakCompare.lean#L42) 给预算有界时的可比性。$k=4$ 时 $2k-j-2=6-j$。 |

### 引理 2.2

取 $\sigma=B^{1/5}$。[`Two.Paper.ClosingLaw`](../PaperClose.lean#L17) 对每个 $0<\varepsilon<1$ 给出 $Q,R>0$。对充分小的 $\sigma>0$，只要 $|\eta_0|\le Q\sigma^2$，原坐标半径 $(1-\varepsilon)\sigma^5$ 的球内每一点均可从逆像 $\xi(0,\eta_0,-\sigma^5)$ 以三段严格正时长 $+,-,+$ 到达，总时长至多 $R\sigma$。这涵盖原稿 $\eta_0=o(B^{2/5})$ 的条件。

1. [`Two.Paper.Blowup.scaled`](../PaperVerticalScale.lean#L85)、[`Two.Paper.Blowup.canonical`](../PaperCanonicalScale.lean#L38) 逐项证明 $(\sigma,\sigma^2,\sigma^5,\sigma)$ 缩放后的解析延拓。[`Two.Paper.Blowup.word`](../PaperLimitReturn.lean#L24)、[`Two.Paper.Blowup.endpoint_xy`](../PaperLimitReturn.lean#L33)、[`Two.Paper.Blowup.endpoint_symmetric`](../PaperLimitReturn.lean#L44) 给出极限三段轨线及 $(a,2a,a)$ 上的 $-1+2\beta(c-\kappa/2)^2a^5/5$。
2. [`Two.Paper.Blowup.horizontal_det`](../PaperLimitJacobian.lean#L49) 给出 $\kappa a$，[`Two.Paper.Blowup.vertical_pos`](../PaperLimitJacobian.lean#L67)、[`Two.Paper.Blowup.regular`](../PaperLimitJacobian.lean#L73) 证明 $a>0$ 时正则。参数依赖由 [`Two.Variation.local_endpoint`](../VariationSolution.lean#L72) 在连续函数空间的积分方程上证明，沿极限解使用 [`Two.Paper.Blowup.cube_zero`](../PaperLimitVariation.lean#L49) 的三次幂为零。[`Two.Paper.Blowup.local_leg`](../PaperLimitEndpoint.lean#L57)、[`Two.Paper.Blowup.three_map`](../PaperLimitTriple.lean#L46) 连接实际解和局部端点映射。
3. [`Two.Paper.Blowup.local_tube`](../PaperLimitOpen.lean#L50)、[`Two.Paper.Blowup.tube`](../PaperLimitTube.lean#L40) 应用带参数逆函数定理及紧性。[`Two.Paper.Blowup.target_estimate`](../PaperTargetScale.lean#L43) 控制原球的缩放误差，[`Two.Paper.Blowup.word_back`](../PaperScaleWord.lean#L49)、[`Two.Paper.Blowup.back_short`](../PaperTubeClosing.lean#L21) 把正时间拼接拉回。[`Two.Paper.Blowup.close`](../PaperTubeClosing.lean#L46) 推出上述闭合律。实例为 [`Two.Paper.Blowup.affine`](../PaperBlowup.lean#L37)、[`Two.Paper.Blowup.quadratic`](../PaperBlowup.lean#L41)、[`Two.Paper.Blowup.family`](../PaperBlowup.lean#L45)。另有基于二维中值论证的 [`Two.Paper.Normal.close`](../PaperClose.lean#L23)。

## §3　仅求匹配阶的构造　[第 5 页](../../main.pdf#page=5)

[coordinates.tex 后半](../../coordinates.tex#L199) 使用 [`Two.Paper.Data.reference`](../PaperArc.lean#L135) 选前向与后向参考弧。[`Two.Paper.Data.tent_limit`](../PaperTent.lean#L62) 证明 (3.1) 的跳点比例及两侧一致极限 $Q_\triangle(t)=\nu\min(t,1-t)$，包括跳点的两侧值。参考弧用来定义节点，实际行进按下述有限段执行。

* 端值使用 [`Two.Paper.Prepared.shoot`](../PaperEndCell.lean#L41) 逐格射击，再用 [`Two.Paper.merge_falls`](../PaperMerge.lean#L27) 合并相邻负段。[`Two.Paper.Normal.endpoint_attainment`](../PaperSampling.lean#L34) 给出至多 $2q+1$ 段，活跃时间为 $L$。
* 区间输入在本节用零误差节点。[`Two.Paper.Normal.zero_speed`](../PaperRolle.lean#L63)、[`Two.Paper.Active.rolle`](../PaperRolle.lean#L31) 处理速度选择，[`Two.Paper.Straight.pinned_active`](../PaperPinned.lean#L48)、[`Two.Paper.Straight.pinned_price`](../PaperPinned.lean#L54) 和 [`Two.Paper.Normal.pinned_attainment`](../PaperPinnedMesh.lean#L56) 给出含中间下降段的 $q+1$ 段构造。实际活跃时间与参考 $L$ 的比趋于 1。[`Two.Paper.sixfold`](../PaperPinned.lean#L37) 区分此构造的 $1/120$ 与 §5 居中误差的 $1/720$。
* [`Two.Paper.Normal.simple`](../PaperSimple.lean#L54) 取等密度，[`Two.Paper.Data.simple_gain`](../PaperSimpleBudget.lean#L47) 固定足够大的系数，[`Two.Paper.Normal.simple_law`](../PaperSimpleLaw.lean#L32) 取 $L=T/4$，先得 $w=-B$、$B\asymp L^{2k+1}$，再加引理 2.2 的三段。[`Two.Paper.SimpleLaw.cover`](../PaperSimpleLaw.lean#L55) 提供整球。[`Two.Paper.affine_simple`](../PaperSimpleResults.lean#L11)、[`Two.Paper.quadratic_simple`](../PaperSimpleResults.lean#L18) 与 [`Two.Paper.family_simple`](../PaperSimpleResults.lean#L25) 同时给出相应阶。该路径不需要尖锐矩不等式或优化密度。

## §4　所有负轴终点的尖锐限制　[第 5–8 页](../../main.pdf#page=5)

[sharp.tex](../../sharp.tex#L1) 的 $\alpha=2/j$，$A=\int Q^\alpha$、$B=\int Q^{2k}$。本节的 $B$ 是矩，区别于引理 2.2 中的深度。[`Two.NegativeWords`](../TraceSequence.lean#L32) 记录 $L>0$ 且 $L\to0$ 的归一化负轴词列。[`Two.NegativeWords.bounded_of_budget`](../MomentBounds.lean#L30) 把物理预算转为所需的计数有界条件。

| 原稿 | Lean 中的实现和假设 |
|---|---|
| (4.1) | [`Two.Paper.price`](../PaperLaw.lean#L19) 对端值给 $K=\beta(2c(1-\nu))^2/12$，对区间给 $K=\beta(2c\nu\nu_1)^2/720$。[`Two.Kind.tent_low`](../DensityTent.lean#L59)、[`Two.Kind.tent_high`](../DensityTent.lean#L65) 计算两种帐篷矩。 |
| 引理 4.1 的子列 | [`Two.Trip.read_ae`](../TraceRead.lean#L135)、[`Two.Trip.unit_integral`](../TraceRead.lean#L123) 处理活跃时钟读值和积分。[`Two.Paper.ScalarRead.derivative`](../PaperTraceBound.lean#L52)、[`Two.Paper.ScalarRead.l2`](../PaperTraceBound.lean#L79)、[`Two.Paper.Normal.comparison_limit`](../PaperTraceJoint.lean#L54) 还原辅助 $Y=y/(cL^2)$ 的几乎处处导数误差、平方积分界及一致极限 $Q^2$。[`Two.Paper.TraceLimit`](../PaperTraceJoint.lean#L82) 在同一子列上给出非负 $\nu$-Lipschitz、端点为零的 $Q$，依测度收敛、任意 $p_0>0$ 的矩收敛和 $\int \big\vert\,\vert X\vert-Q\,\big\vert^{p_0}\to0$。 |
| (4.2) | [`Two.MomentTest.occupation`](../SharpOccupation.lean#L16) 给出峰值两侧的占用估计，[`Two.NegativeWords.moments`](../MomentBounds.lean#L74)、[`Two.Paper.Normal.trace_limit`](../PaperTraceJoint.lean#L98) 推出 $B\le B_\triangle$ 及 $B\le B_\triangle(A/A_\triangle)^j$。预算尺度有界时再得 $B>0$。实例为 [`Two.Paper.affine_trace`](../PaperTraceResults.lean#L53)、[`Two.Paper.quadratic_trace`](../PaperTraceResults.lean#L58)、[`Two.Paper.family_trace`](../PaperTraceResults.lean#L62)。 |
| (4.3) | [`Two.Profile.quadratic_bound`](../ProfileSigned.lean#L65) 对任意满足固定单侧二阶导下界的区间证明 $u^2h^5/720$ 与等号条件。[`Two.Profile.quadratic_fit`](../ProfileQuad.lean#L14) 和 [`Two.Profile.linear_fit`](../ProfileFit.lean#L55) 对照最优局部形状。 |
| 引理 4.2 的删段 | [`Two.Paper.Selection.Setup.fast`](../PaperSelection.lean#L85) 控制 $b\ge\nu/2$ 的最长段为 $o(L)$。[`Two.Paper.Selection.ArcData.discarded`](../PaperDiscardArc.lean#L98)、[`Two.Paper.Selection.Word.holder`](../PaperSelectSum.lean#L92)、[`Two.Paper.Selection.Setup.discarded`](../PaperDiscardWord.lean#L55) 给远离零的丢弃部分总长 $D$ 的估计 $c_{\delta,\zeta}L^4D^3\le q^2E'$，其中 $E'$ 用未乘 $\beta$ 的平方积分。[`Two.Paper.Selection.Setup.length_rate`](../PaperDiscardWord.lean#L79)、[`Two.Paper.Selection.Setup.negligible`](../PaperDiscardWord.lean#L102) 得到区间情形 $O(L^{k/3})=o(L)$。包括零斜率和任意负斜率。 |
| (4.4) | [`Two.Paper.Selection.Setup.midpoint`](../PaperRetained.lean#L88)、[`Two.Paper.Selection.Setup.leg_cost`](../PaperMiddlePrice.lean#L74) 给整段中点及线性或二次代价。[`Two.Paper.Selection.Setup.aggregate`](../PaperMiddlePrice.lean#L107)、[`Two.Paper.Selection.Setup.retained_mass`](../PaperRetainedMass.lean#L117)、[`Two.Paper.Selection.Setup.shortfall`](../PaperRetainedMass.lean#L135) 汇总，分母保持原 $q$。[`Two.Paper.Selection.local_cost`](../PaperLocalBound.lean#L113) 对同一极限曲线上的任一同步标量能量列证明 $\liminf q^{j-1}E/L^{j+2}\ge K A^j$，需要有界计数尺度。[`Two.Paper.Selection.estimate`](../PaperLocalBound.lean#L143) 提供主证明所需估计。 |
| (4.5) 与必要性 | [`Two.Jet.criticalRate_eq`](../MomentNecessary.lean#L26)、[`Two.Jet.critical_necessary`](../MomentNecessary.lean#L60)、[`Two.NegativeWords.necessary_from`](../MomentSubsequence.lean#L55) 和 [`Two.NegativeWords.NecessaryLimit`](../MomentSubsequence.lean#L18) 在取得归一化深度上极限的子列上同时给 $\mu\ge\mu_*$ 和下面的深度界。[`Two.Paper.AxisSequence.limiting_from`](../PaperAxisSequence.lean#L100)、[`Two.Paper.AxisSequence.depth_from`](../PaperAxisSequence.lean#L127) 处理 $NT^\gamma\to\lambda<\infty$。实例为 [`Two.Paper.affine_axis`](../PaperAxisResults.lean#L51)、[`Two.Paper.quadratic_axis`](../PaperAxisResults.lean#L57)、[`Two.Paper.family_axis`](../PaperAxisResults.lean#L62)。无预算上限时用 [`Two.NegativeWords.unrestricted_depth`](../MomentSubsequence.lean#L94)。 |

$$
\mu_*=(KA_\triangle^j/(d B_\triangle))^{1/(j-1)},\quad
C_*=m2^\gamma\mu_*,\quad R_*=d B_\triangle/2^P,
$$

$$
0\le\limsup(-z/L^P)\le d B-K A^j/\mu^{j-1}
\le dB\bigl[1-(\mu_*/\mu)^{j-1}\bigr].
$$

这些界用于任意负轴词，无需假定最优词或达到最大深度。

## §5　达到尖锐界的词　[第 8–9 页](../../main.pdf#page=8)

[sharp.tex 后半](../../sharp.tex#L175) 的 $q=q(L)$ 满足 $qL^\gamma\to\mu>0$。[`Two.Density`](../DensityHolder.lean#L25) 要求 $[0,1]$ 上连续、严格正、积分一，涵盖稿件的正 Lipschitz 密度。先固定密度再让 $L\to0$。

| 原稿 | Lean 中的实现和假设 |
|---|---|
| (5.1) | [`Two.Paper.grid_exists`](../PaperMass.lean#L58)、[`Two.Paper.Grid.regular`](../PaperMassError.lean#L78)、[`Two.Paper.Data.mesh`](../PaperMesh.lean#L80) 用两条参考弧各自等质量分格，证明格数取整与格长一致估计。[`Two.Paper.Mesh.riemann`](../PaperRiemann.lean#L24)、[`Two.Paper.Data.riemann`](../PaperRiemann.lean#L65) 处理两侧中点和。 |
| 端值单元 | [`Two.Paper.Prepared.continuous_residual`](../PaperEndCell.lean#L25)、[`Two.Paper.Prepared.shoot`](../PaperEndCell.lean#L41)、[`Two.Paper.Prepared.end_cell`](../PaperEndCell.lean#L65) 对下降、上升、下降三个正时间段求内点射击。[`Two.Paper.Response.profile`](../PaperEndProfile.lean#L69) 和 [`Two.Paper.EndCell.FitsLine.cost`](../PaperEndCost.lean#L44) 给中点线性近似与代价。[`Two.Paper.Mesh.endpoints`](../PaperEndpoints.lean#L31)、[`Two.Paper.Normal.endpoint_sampling`](../PaperEndpoints.lean#L57) 和 [`Two.Paper.Measured.merge`](../PaperMerge.lean#L98) 保留积分和总时长，合并到至多 $2q+1$ 段。 |
| (5.3) | [`Two.Paper.disp_interior`](../PaperNodes.lean#L27)、[`Two.Paper.Regular.prescribed`](../PaperPrescribed.lean#L48)、[`Two.Paper.Mesh.sized`](../PaperSpacing.lean#L67) 实现内部 $D_i=k_2x_i(L/(q\rho(s_i/L)))^2/12$。每条弧两端的位移为零，中央下降时第二坐标不变。[`Two.Paper.straight_exists`](../PaperStraight.lean#L45) 用常斜率连接指定节点。 |
| 区间单元 | [`Two.Paper.Straight.model_active`](../PaperPCModel.lean#L25)、[`Two.Paper.Straight.interior_cost`](../PaperPCCost.lean#L106)、[`Two.Paper.Straight.boundary_cost`](../PaperPCCost.lean#L77) 用实际长度 $\ell=h+O(h^2)$ 估计居中二次误差以及接触弧端的例外单元。[`Two.Paper.BlendArc.exists_arc`](../PaperBlendArc.lean#L35)、[`Two.Paper.Mesh.blends`](../PaperBlends.lean#L30)、[`Two.Paper.Normal.blend_attainment`](../PaperBlends.lean#L62) 实现 $q+1$ 段。共享节点不插入额外段。 |
| (5.2) | [`Two.Paper.Normal.sampling`](../PaperSampling.lean#L50)、[`Two.Paper.Measured.realize`](../PaperRealization.lean#L40)、[`Two.Key.lift_limits`](../ScalarLimit.lean#L24)、[`Two.ReturnTransfer.transfer_limits`](../ClockLimit.lean#L42) 证明 $J/L^P\to B_\triangle$，$E/L^P\to K\mu^{1-j}\int Q_\triangle^2\rho^{1-j}$。[`Two.Paper.Realization`](../PaperRealization.lean#L24) 连接标量词、真实归一化词及原系统词，终点横误差为 $O(L^{2k+2})$。[`Two.Paper.SamplingLaw`](../PaperSchedules.lean#L84) 给带原标签和实际时长的输入表。见 [`Two.Paper.affine_samples`](../PaperSampleResults.lean#L12)、[`Two.Paper.quadratic_samples`](../PaperSampleResults.lean#L19)、[`Two.Paper.family_samples`](../PaperSampleResults.lean#L26)。 |
| 密度优化 | [`Two.Density.lower`](../DensityHolder.lean#L49) 给 $A_\triangle^j$ 下界。[`Two.Kind.normalized_density`](../DensityPositive.lean#L56)、[`Two.Kind.normalized_lip`](../DensityPositive.lean#L97)、[`Two.Kind.normalized_limit`](../DensityOptimal.lean#L51) 用 $(Q_\triangle+\zeta)^\alpha$ 归一化，[`Two.Kind.density_inf`](../DensityOptimal.lean#L66) 识别下确界。无需令正密度在端点为零。 |
| 取整和整球恢复 | [`Two.Paper.block_limit`](../PaperBudget.lean#L30) 对 $q=\lceil\mu/L^\gamma\rceil$ 给出所需极限。[`Two.Paper.sample_tune`](../PaperTune.lean#L44)、[`Two.Paper.SectionLaw.depth`](../PaperSection.lean#L21)、[`Two.Paper.Realization.with_budget`](../PaperBudget.lean#L38) 处理 $L=sT$、坐标逆像上的深度及三段余量。[`Two.Paper.Prefix`](../PaperPrefix.lean#L21) 表示整个球共用固定前缀，任一目标再接三段，长度至多 $N+1$，总时长严格小于 $T$。[`Two.Paper.affine_physical`](../PaperPhysicalRecovery.lean#L59)、[`Two.Paper.quadratic_physical`](../PaperPhysicalRecovery.lean#L65)、[`Two.Paper.family_physical`](../PaperPhysicalRecovery.lean#L71) 以原标签给出实例。 |

[`Two.Paper.Normal.development`](../PaperDevelopment.lean#L32) 汇合必要性、实际构造和内半径上下界。[`Two.Paper.affine_development`](../PaperTheorems.lean#L11)、[`Two.Paper.quadratic_development`](../PaperTheorems.lean#L18)、[`Two.Paper.family_development`](../PaperTheorems.lean#L25) 逐一消去通用定理的坐标、余项界、沿轴截面及解析性假设。§1 两对和 §6 多项式族的尖锐结论均可由此读取。

## §6　多项式族　[第 9–10 页](../../main.pdf#page=9)

[family.tex](../../family.tex#L1) 的 (6.1) 为 [`Two.Family.fields`](../TwoFamily.lean#L16)。先固定自然数 $k\ge4$，再给时间预算。[`Two.Paper.Poly.formula`](../PaperFamily.lean#L41)、[`Two.Paper.family_normal`](../PaperFamily.lean#L55)、[`Two.Paper.family_data`](../PaperFamily.lean#L71) 使用原坐标、原时钟和 $\psi=x^2$，$(c,\nu,\nu_1,\beta,d)=(1,1/2,1/2,1,1)$。[`Physical.family_balance`](../PhysicalPolynomial.lean#L103) 在物理输入上给出 $z=E-J$。[`Physical.family`](../PhysicalCounter.lean#L88) 给出两类有限输入的 STLC 及固定切换数阻断。

推论 6.1 为 [`Two.Paper.family_law`](../PaperTheorems.lean#L52)。端值 $\gamma=k-2$、$K=1/12$，区间 $\gamma=(k-3)/2$、$K=1/2880$。§4 的 $A_\triangle=4^{-2/j}/(1+2/j)$、$B_\triangle=4^{-2k}/(2k+1)$，常数见 [`Two.Family.switchConstant`](../SharpResults.lean#L81) 和 [`Two.Family.radiusConstant`](../SharpResults.lean#L80)，半径归一化用 $T^{2k+1}$。[`Two.Family.unbounded`](../PeakCompare.lean#L65) 证明随次数变化的两类指数均无统一上界。

## 附录 A　四个独立顶点　[第 10–12 页](../../main.pdf#page=10)

[four.tex](../../four.tex#L1) 的 [`field`](../SwitchFlows.lean#L31) 为 $(\epsilon,\delta,12x^2-80y^4)$，两个速度分量独立取正负一。[`arc_iff`](../SwitchFlows.lean#L95) 给出显式多项式流的唯一性。原文件中的 [`counterexample`](../Switching.lean#L54)、[`negative_requires_many`](../SwitchLower.lean#L174)、[`matching`](../Switching.lean#L31) 和 [`odd_exact`](../Switching.lean#L22) 原样保留。[`Physical.four_reach`](../PhysicalFour.lean#L57)、[`Physical.four`](../PhysicalFour.lean#L64) 把该系统接到按真实切换计数的物理表。

| 原稿 | Lean 中的实现和假设 |
|---|---|
| (A.1) | [`Four.track_continuous`](../FourTrace.lean#L44)、[`Four.track_finish`](../FourTrace.lean#L35)、[`Four.cost_integral`](../FourIntegral.lean#L40)、[`Four.gain_integral`](../FourIntegral.lean#L49) 给整条轨线及两个实际积分。[`Four.integrals`](../FourInequality.lean#L54) 对非空水平回零词及 $\mathrm{changes}\le N$ 推出 $N>0$、$12\int x^2\ge\tau^3/N^2$、$80\int y^4\le\tau^5$ 及高度为二者之差。 |
| 奇数、匹配阶与方形速度 | [`Four.odd_balanced`](../FourRatioWitness.lean#L46)、[`Four.odd_perfect`](../FourRatioWitness.lean#L72) 给交替峰值和单帐篷，[`Four.Rank.dilation_speed`](../FourRankSaw.lean#L92) 给 $-2/D_N^4$。[`Physical.four_matching`](../PhysicalFourLaw.lean#L21) 覆盖 $0<T\le1$ 的 $1/T<N_*\le1/T+2$。若横向速度改为整个正方形，[`Four.Square.comparison`](../FourSquare.lean#L143)、[`Four.Rank.square_open`](../FourRankSquare.lean#L54) 证明任意 $T>0$ 时零次切换不够、一次足够。 |
| 零、一次切换 | [`Four.Groups.finite_fiber`](../FourSlices.lean#L33)、[`Four.Groups.empty_two`](../FourSlices.lean#L52) 用两条对角线以外的有限高度排除任何内点。[`Four.single`](../FourAxis.lean#L47) 精确区分能到达负轴和拥有内点。 |
| 两次切换 | [`Four.Groups.one_diagonal`](../FourTriangles.lean#L30)、[`Four.Groups.triangle_height`](../FourTriangles.lean#L118) 给 $\sum_i\tau_i^3(1-\tau_i^2)$。[`Four.Rank.signed_rank`](../FourRankSmall.lean#L40)、[`Four.Rank.signed_gap`](../FourRankSmall.lean#L27)、[`Four.Rank.two_open`](../FourRankSmall.lean#L71) 使用两张带符号参数图。遇到末段为零时省去该段。阈值严格为 $T>1$。 |
| 偶数 $N\ge4$ 的排除情形 | [`Four.Groups.decreasing`](../FourDeficit.lean#L35)、[`Four.Groups.half`](../FourDeficit.lean#L48)、[`Four.Groups.strict_range`](../FourDeficit.lean#L73) 证明 $N-1/2<D_N<N$。[`Four.Groups.failed_price`](../FourTurnFailure.lean#L76) 处理未转向或转向值非正的情形。[`Four.Groups.zero_cut`](../FourSame.lean#L17)、[`Four.Groups.same`](../FourSame.lean#L67) 处理中间回到 $y=0$ 及首末同号，用 $h=\min(h_0,h_N)$ 得 $V\le(1-2h)^4$、$U\ge(1-h)^3/(N-1/2)^2$，此处总时长已归一为 1。 |
| 三组 Jensen | [`Four.Groups.counts`](../FourGroups.lean#L54)、[`Four.Groups.tally_sums`](../FourGroups.lean#L69) 按相邻 $\delta$ 的异号、双正和双负分类。[`Four.Groups.jensen`](../FourJensen.lean#L51)、[`Four.Groups.across`](../FourJensen.lean#L64)、[`Four.Groups.capacity_exact`](../FourDeficit.lean#L109)、[`Four.Groups.optimum`](../FourCapacity.lean#L20)、[`Four.Groups.groups`](../FourCapacity.lean#L45) 给两层代价与等号条件，$R=\sqrt{8/(A^{-2}+B^{-2})}$，$M+R\le D_N$。 |
| 最优词和等号刻画 | [`Four.even_balanced`](../FourRatioWitness.lean#L77)、[`Four.even_perfect`](../FourRatioWitness.lean#L104) 构造 $U=D_N^{-2}$、$V=1$。[`Four.Groups.Parts.template`](../FourGroupEquality.lean#L19) 给改变组唯一峰值 $1/(2D_N)$、另两组个数相差一且各自等分 $P(N-1)/(4D_N)$。[`Four.Groups.maximum`](../FourGroupResult.lean#L56) 对 $N\ge1$ 证明目标最大值。[`Four.Groups.physical_maximizer`](../FourGroupResult.lean#L110) 在偶数 $N\ge4$、总时长一及水平回零时给出 $\sqrt{V/U}=D_N$ 当且仅当用足 $N$ 次且合并后满足 [`Four.Groups.Shape`](../FourGroupUpper.lean#L42)。 |
| 精确判据 | [`Four.Rank.saw_return`](../FourRankSaw.lean#L97)、[`Four.Rank.saw_open`](../FourRankSaw.lean#L117) 用首两段和伸缩方向证明正则性。[`Four.Groups.physical_iff`](../FourGroupResult.lean#L127)、[`Physical.four_least`](../PhysicalFourLaw.lean#L16) 给出下述判据。另有 [`Four.exact_iff`](../FourExact.lean#L24) 的直接构造。 |
| 内半径 | [`Four.Rank.block_value`](../FourRankCorrection.lean#L52)、[`Four.Rank.block_speed`](../FourRankCorrection.lean#L56) 得 $-1+16a^3$ 和 $48a^2$。[`Four.Rank.correct`](../FourRankTube.lean#L98) 从深度 $B$ 用四个严格正时长段覆盖 $(1-\varepsilon)B$ 球，耗时 $<4B^{1/3}$。[`Four.Rank.uniform`](../FourRankFill.lean#L101)、[`Physical.four_inradius`](../PhysicalFourLaw.lean#L30)、[`Physical.four_asymptotics`](../PhysicalFourLaw.lean#L42) 给含 $0,\infty$ 和所有有限词并集的极限。 |

$$
D_N=\begin{cases}N&N\text{ odd},\\1+((N-1)^2-1)/\sqrt{(N-1)^2+1}&N\text{ even},\end{cases}
\qquad 0\in\operatorname{int}\mathcal A_T(N)\iff N\ge2\ \land\ T>1/D_N.
$$

对 $T>0$，首个满足 $N\ge2$ 且 $D_N>1/T$ 的整数就是最小切换数。[`Four.negative_iff`](../FourDepth.lean#L62) 更给出 $z<0$ 时的负轴精确可达条件 $N\ge1$ 且 $-z<T^5-T^3/D_N^2$。[`Four.unbounded_axis`](../FourAxis.lean#L65) 对所有有限词的并给 $-z<T^5$。

写 $f(x)=[1-x^{-2}]_+$，$f(0)=0$。[`Four.effective_radius`](../FourEffectiveBall.lean#L27) 在 $0<T\le1/512$、**所有**自然数 $N$ 上给出

$$
0\le f(NT)-R_N(T)/T^5\le 210T^{2/3}+510T\le274T^{2/3}.
$$

[`Four.effective_ball`](../FourEffectiveBall.lean#L48) 相应覆盖半径 $T^5[f(NT)-210T^{2/3}-510T]_+$ 的欧氏开球。该下界在取正部前可能为负，内点的充要条件仍按 $D_N$ 判断。

## 附录 B　仿射对的矩阵计算　[第 12–13 页](../../main.pdf#page=12)

[affine.tex](../../affine.tex#L1) 采用首坐标为 1 的增广列向量。以下解析公式允许有符号的坐标参数 $r$。实际可达性始终只用正时间。

| 原稿 | Lean 中的实现和假设 |
|---|---|
| 坐标与场变换 | [`Two.Affine.Flow.matrices`](../AffineMatrix.lean#L26)、[`Two.Affine.Flow.cancel`](../AffineMatrix.lean#L40)、[`Two.Affine.Flow.chart_tangent`](../MatrixMotion.lean#L71)、[`Two.Affine.Flow.change_tangent`](../MatrixMotion.lean#L98) 构造 $\exp(-rM_-)Q$ 和横坐标局部逆。[`Two.Affine.Flow.out_back`](../MatrixCoordinates.lean#L37)、[`Two.Affine.Flow.back_out`](../MatrixCoordinates.lean#L42)、[`Two.Affine.Flow.fixed_axis`](../MatrixCoordinates.lean#L53)、[`Two.Affine.Flow.clock_pos`](../MatrixCoordinates.lean#L62) 验证局部互逆、逐点固定竖轴以及 $1-87z>0$。[`Two.Affine.Flow.push`](../MatrixPush.lean#L53)、[`Two.Affine.Flow.forward_equation`](../MatrixTransport.lean#L33)、[`Two.Affine.Flow.reverse_equation`](../MatrixTransport.lean#L51)、[`Two.Affine.Flow.matrix_clocks`](../MatrixClock.lean#L13) 给出两向速度和时钟。 |
| 加权展开 | [`Two.Affine.Flow.pulled_deriv`](../AffineMatrix.lean#L49)、[`Two.Affine.Flow.pulled_expansion`](../MatrixB.lean#L112)、[`Two.Affine.Flow.inverse_expansion`](../MatrixC.lean#L112) 从矩阵微分方程得有限展开与解析余项。[`Two.Affine.Flow.gradeX`](../MatrixWeighted.lean#L26)、[`Two.Affine.Flow.gradeZ`](../MatrixWeighted.lean#L64)、[`Two.Affine.Flow.gradeG`](../MatrixWeighted.lean#L113)、[`Two.Affine.Flow.gradeH`](../MatrixWeighted.lean#L125) 用权 $(1,2)$ 验证低阶项。 |
| (B.1) | [`Two.Affine.Flow.varying`](../MatrixJet.lean#L15) 保留可变的三、四次系数，[`Two.Affine.Flow.affjet`](../MatrixJet.lean#L49) 给每个实数 $l$ 的八阶系数 $\frac32(l+2549/16)^2-369589791/1120$ 以及 $O(r^9)$ 余项。[`Two.Affine.Flow.minimizing`](../MatrixJet.lean#L54) 验证极小值。 |
| 固定 $x$ 的导数 | [`Two.Affine.Flow.derivatives`](../MatrixRadial.lean#L70)、[`Two.Affine.Flow.fixed_eta`](../MatrixFixed.lean#L75) 控制沿曲线两个偏导及定横坐标的偏导。[`Two.Affine.Flow.ψ_expansion`](../MatrixChange.lean#L47)、[`Two.Affine.Flow.g_expansion`](../MatrixScale.lean#L32)、[`Two.Affine.Flow.h_expansion`](../MatrixScale.lean#L49)、[`Two.Affine.Flow.speed_values`](../MatrixSpeed.lean#L81)、[`Two.Affine.Flow.curvature`](../MatrixHessian.lean#L61) 给 $\psi=3x^2/2+19x^3+O(x^4)$，$g=2x+21x^2+O(x^3)$，$v=2/3-17x/3+O(x^2)$ 和 $H_{\eta\eta}(0,0)=3$。 |
| 另一路不变图检算 | [`Two.Affine.Graph.poly_minus`](../GraphPolynomial.lean#L59)、[`Two.Affine.Graph.poly_plus`](../GraphPolynomial.lean#L65) 对显式多项式检验残差。[`Two.Affine.Graph.equation`](../GraphSolution.lean#L77)、[`Two.Affine.Graph.initial`](../GraphSolution.lean#L39) 证明真实图的方程及初值。[`Two.Affine.Graph.agreement`](../GraphCompare.lean#L63) 在 $\vert x\vert\le R,\vert Y\vert\le R^2$ 给出图和多项式的 $O(R^{10})$ 一致差。[`Two.Affine.Graph.node_partial`](../GraphNode.lean#L41)、[`Two.Affine.Graph.graph_check`](../GraphCheck.lean#L58) 在指定节点重得 $-369589791/1120$，并控制九阶余项。 |

**任意正时间的补充。** [`Certificate.Sample.matrix_path`](../SampleCompleteness.lean#L62)、[`Certificate.Sample.endpoint_iff`](../SampleCompleteness.lean#L82)、[`Certificate.Sample.both`](../SampleGlobal.lean#L68) 把两个物理可达集精确写成有限正时长矩阵乘积。见 [数值说明](SAMPLES.md)。冻结稿最后一页的复核说明和旧 [formal/README.md](../README.md) 描述基线提交，新增证明的覆盖范围以本对照、源码和审计记录为准。
