# 窗口 10 独立审查

## 续接复核，物理序列和高度余量

固定论文 3295–3316、3353–3355、3485、3662–3715 要求沿同一列物理位置更新。`SequenceIdentity.lean` 的九条引理由实际递推给出函数等式 `F j = F 0 + ∑ i < j, U i`，故该等式可用于微分。归一化张量从 `Installation.originalResidual g (F j)` 定义。给定点的有限基可逐点选择，每个基分量可有自己的常数和生效时间；有限求和给同点任意两个切向量的界。`SeriesEndpoint.lean` 以此调用固定依赖 `GlobalEmbedding.Offline.smooth_repair_series_metric_limit`，显式和 `P x = F 0 x + ∑' j, U j x` 同时给出四个结论。`PhysicalScaling.lean` 复用 `GlobalEmbedding.Continuation.iteratedFDeriv_slowDilation`，对一个实际增量在单张图内得到所有阶的精确系数 `(s*μ)*(s⁻¹)^k`。两次独立导入的公理清单分别是九条和两条，全部为 `propext`、`Classical.choice`、`Quot.sound`。源码和回执见 [物理序列](SequenceIdentity.lean)、[序列日志](validation/continuation-sequence.log)、[尺度变换](PhysicalScaling.lean) 和 [尺度日志](validation/continuation-physical-scaling.log)。

窗口 2 的主干更新 `63c2e913` 已给出初始高度余量的生产器。`CriticalEmbedding.Reference.exists_heightMargins_of_injective_immersion` 的输入为紧 Hausdorff 光滑源、一个明确选定的光滑辅助度量，以及同一 `b : M → E a` 的 C¹、全域单射与逐点微分单射。结论在该度量的 `RiemannianBundle` 下给 `∃ cb db, heightMargins b (fun x y ↦ (riemannianEDist … x y).toReal) cb db`。证明在同分量对上取统一的局部弦界，在不同分量对构成的紧集上取正下界。若后一个集合为空，源码取 `db = 1`。此分支包括空源及单一分量。`exists_scaled_vertical_heightMargins` 还处理 `n ≥ 7` 时正倍缩放与等距坐标包含。核对条目见 [HeightCharts](../Reference/HeightCharts.lean) 和[窗口 2 的公理回执](../Reference/logs/continuation/height-charts-axioms.log)。

`ReferenceInstallationBridge.lean` 现直接导入窗口 2 的 `HeightCharts` 与 `HeightPathControl`。其 `exists_heightMargins_before_finite_installation`（源码 blob `3395d18eb330e4876af42c5e61073963ab97092e`）先为给定高度 b 取得 cb、db，再量化目标维数、线性投影和实际有限安装史。起点只需满足投影等于 b；在 K 个实际步骤后，两项剩余余量为 cb−L 与 db−2η。每个导数和位移条件只对 j<K 的步骤提出。见[安装前后的余量](ReferenceInstallationBridge.lean)和[导入产物核验](validation/continuation-reference-installation-verified.log)。

窗口 2 与本窗口曾并行证明从导数到分量内弦界，以及从逐步扰动到保留高度余量的结论。`Reference.HeightPathControl` 接受在所选辅助度量下的导数算子范数界。`Endpoint.PathHeight` 的接口接受每个切向量的扩展范数界，`projectedIncrement_chord_of_derivative` 再乘同一投影的算子范数。二者在有限内蕴距离情形给出同一个乘法界。本窗口在 `L = 0` 时先由距离有限选光滑路，再证明两端间距为零。`Reference.HeightStability` 对任意连续读出和逐点收敛的整列映射给出保留余量。本窗口的 `PhysicalSeries` 直接使用物理递推、同一线性投影和逐前缀费用。两组路径的重叠不构成两项不同的上游建设成果。见[窗口 2 的路径界](../Reference/HeightPathControl.lean)、[窗口 2 的高度稳定性](../Reference/HeightStability.lean)、[物理投影路径界](PathHeight.lean) 和[本窗口路径回执](validation/continuation-pathheight-verified.log)。

扰动预算须与同一参照高度、同一辅助度量的 `cb, db` 比较。可以在取得已安装高度余量后选取预算，也可以先给原始高度预留预算，再用安装阶段的实际变化证明已安装高度的剩余余量。后续级数的零号映射为已安装映射，费用从其第一个修正开始。本窗口曾考虑过在完整 F₀ 已固定后量化所有 ρ 的候选接口，独立审查后已撤回。若要求针对每个任意小的 ρ 构造总 C¹ 改变量为 O(ρ) 的精确修正，预先锁定同一完整 F₀、g 及统一的物理范数常数会使各精确修正的微分趋于 dF₀，从而由 Gram 连续性推出 γ(F₀)=g。TeX 3333–3351 明许按已经定价的 h₀ 再选择原始安装图。保留先行固定的原始高度及其余量，让该预算下产出的完整 F₀ 与实际修正序列共同出现，才能保留这个顺序。初始高度、物理修正操作和共同缓冲图估计仍须在任意符合条件的非空源及任意原始 `g` 上实际构造。条件终端引理都保留了这些输入。

## 初次阶段一审查

初查基线为目标库 `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed`，发布前复核与构建使用同步主干 `88a480c880f0e77c33557b1231b2a0d4f98f9d0a` 加本窗口文件。论文固定 commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`，`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex` 的 Git blob 为 `c823daa54a9eac94ac2c2fc5926082c84ab415ab`。下列 TeX 行号均指这一版本。项目 `dag.json` 的 `frozen` 为 `false`。

## 主命题与非空性

| 待验项目 | 固定源码及结论 |
|---|---|
| 绝对阈值 | TeX 22、3719–3720。项目 `CriticalEmbedding/Foundations/Target.lean` 39–40 把 `∃ n₀ : ℕ` 写在 `∀ n`、`∀ M` 和 `∀ g` 之前。Lean 的 `u` 是声明的宇宙参数。从 `PrescribedMetricTarget.{u}` 的类型本身只能读到每个宇宙内的这个顺序。E01 宜先证明只含自然数及数值边界的闭合尾部引理，取其与宇宙无关的见证，再在任意 `u` 复用同一见证。可以是由经典选择得到的一个闭合自然数，无须猜具体数值。|
| 精确目标与同一映射 | `Target.lean` 18–21、24–36 给出 `EuclideanSpace ℝ (Fin (n*(n+1)/2))`。M 的范围由紧性、Hausdorff、图册与无边界光滑结构规定。g 为单列的全称参数。存在量词只绑定一个 F，光滑、拓扑嵌入、各处微分单射和拉回等式都使用这个 F。TeX 35、48–64 已将分离高度列入这批坐标；不能在取极限时另加高度分量。|
| 度量 | 固定 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 的 `Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean` 238–252 声明 `Bundle.ContMDiffRiemannianMetric`。正定条件是 `g.pos x v hv`，光滑条件在 g 上。`global-embedding-lean@3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` 的 `src/Foundations/GlobalEmbedding/Paper/InducedMetric.lean` 40–46、53–60 定义 `inducedMetric` 及 `inducedMetric_apply`，以同一个 F 的 `mfderiv` 在两个切向量上的欧氏内积求值。|
| 空源成立且可单独证明 | `Mathlib/Geometry/Manifold/ChartedSpace.lean` 333–340 给出 `ChartedSpace.empty`，可显式选择。`Mathlib/Geometry/Manifold/IsManifold/Basic.lean` 893 的空源实例和 `IsManifold/InteriorBoundary.lean` 185–186 的 `BoundarylessManifold.of_empty` 适用。度量结构的前三条性质及纤维有界条件逐点；`ContMDiff/Defs.lean` 211–212 把光滑性定义为逐点光滑。因此齐备的空源度量可以构造；`∀ g` 在此并非通过一个不可居留的度量类型蒙混过关。给定任一这样的 g，取到零的常值映射。光滑性来自常值光滑，微分条件与度量等式由空消去，函数单射也由空消去。连续单射的紧性引理给出嵌入。这里没有需要选取的基点。|
| 不连通、不可定向 | 签名没有 `Nonempty`、`ConnectedSpace`、定向或切丛平凡性前提。对非空流形，有限个分量来自流形局部连通且紧；同分量使用内在距离，跨分量使用欧氏高度的最小间距。仅在至少有两个分量时取跨分量正最小值；若只有一个分量，该条件为空。全局高度在整个源上控制。|

## 末端推论与缺失的供给端

对一个外部给定的通常意义的光滑正定张量，打包为上述度量还需有限维的 `isVonNBounded`。每个非零维切纤维任选参考欧氏范数，在单位球面上正二次型达到正的最小值 c，于是 g(v,v)<1 推出 ‖v‖<1/√c；零维纤维直接有界。因此该字段无需对所有 M 或所有 x 设置额外的一致正下界。与外部张量库做桥接时 F02 仍应提供正式打包声明，并保留原 g 的逐点评值。

上游使用可数图册时，可由紧性取有限的欧氏图册子覆盖，将每个开集上拉回的可数基取并。所得全空间的基仍可数。空源可直接使用空基。类似地，第 2043–2065 行在剩余法丛 E 上使用分区支撑的局部单位截面；证明若改用全局标架，就另加了拓扑限制。

**从第 3720 行反向审查，先遇到的未闭合 Lean 推论是从整套几何和数值条件得到适用于所有后继维数的同一个绝对阈值及 L05 的实际见证。** 基线的 G01、P02、L05、E01 等仅见于 DAG。基线没有相应的 Lean 证明声明。数值合取、有限最大值与极限的形式本身没有给出原文错误的证据。

| 连接 | 必须兑现的精确前提 | 核对及修补位置 |
|---|---|---|
| 各数值门 → 一个尾部 | 有限且与 M、g 无关的条件族，每个条件有适用于 **所有** `n ≥ bᵢ` 的自然数尾部，所有隐常数独立于几何数据。| 3720 所列三个首项只给出正余量。还需记录例如 48–50、352、409–444 的库存，623–625 的 `n-p-1-2m>0`，982–1009、1033–1037 的小/大秩和移动平面预算，1252–1285 的惯性，1312–1335、1348–1352、1381–1391、1423–1459 的秩/擦除，1497–1520 的 `e>n+5`，1582–1603、1610–1615 的选点，1622–1634、1896–1911 的拓扑检验及 1916–1923、1948 的实开片和同时选择。E01 应公开数值谓词与几何节点逐一消费这些谓词的定理；先证明每项的绝对尾部，再取有限 `max`。取值的层次是固定 `n` 后选几何参数、导数阶数、图册与迭代次数。|
| Q04、I02/I04 → L01/L02 | 3333–3376 要求对同一个比较映射和原始 g、在操作预选的有限级，得到同一实际 V 的速度与全张量残差估计。常数对规定低阶类及加权系数一致，不能读取未来未知迭代的未加权高阶范数。 | 首个具体分析接口见 2238–2249、2291–2306 与 2597–2614。先定首块低阶类、进入阈值和 h₀，再实现含高度余量及足够小原始残差的参考图。若只给 `∀ F*, ∃ t(F*)>0`，就不能据此在选 F* 之前定 h₀≤t。后续各块可依赖已经选好的同一参考及本块有限阶，见 3505–3516、3646–3659。这是交给 Installation、Correction 和 Convergence 的统一性义务；基线没有实现，本文没有由此断言论文数学命题为假。|
| L03/L04 → 同一极限与度量 | 当前未滤波位置的真实残差传递式 3520–3529 含交叉项 `−2G(d(W−S W),dV)`。需要每块在有限次实际操作后到达更高阶、所有阶使用同一序列，且 s、μ 全程固定。| 3589–3660 汇总块预算；3664–3676 把全阶可和性转到固定物理图册。先由 C⁰ 极限唯一性辨识各 Cᵏ 极限，再由物理 C¹ 收敛与原始残差趋零得 `γ(F∞)=g`。正定性推出微分单射：若微分消去 v，代入 (v,v) 得 g(v,v)=0。|
| L05 → 嵌入 | 对极限 F∞ 的固定高度投影，原始图与所有后续增量合计留有同分量严格弦下界，且跨分量两端的总位置误差严格小于原间距。| 327–336、2299–2306、3347–3349、3457–3469、3636–3646、3688–3715 给出传递链。设同分量微分误差 ≤η<c，沿曲线积分并取长度下确界得 `‖height∞(x)−height∞(y)‖ ≥ (c−η)dist(x,y)`。跨分量若每端位置误差 ≤ε 且 2ε<δ，下界为 δ−2ε。由同一 F∞ 的连续性和函数单射，`Mathlib/Topology/Separation/Hausdorff.lean` 685–687 的 `Continuous.isClosedEmbedding` 给出到像的嵌入。|

检查高度传递前提的反例可取两个标准球面的不交并。令两份球面分别映为 `(x,0)` 与 `(x,2⁻ʲ)`。各阶段都是光滑等距嵌入，各阶增量绝对可和，极限把两份球面重合。对 n≥3，按零坐标嵌入所需的临界目标即可。这说明即使有原始度量等式和全阶收敛，仍需证明本序列的严格跨分量余量。论文在 3701–3711 明确调用这项余量，此例只检验接口不能删去这一性质。

第 1148–1163 行还涉及整矩阵子式乘积的素因子，这个有限集合可以随 n 和矩阵变化。在 E01.2 可以直接统一其量词。令 p=⌊n/20⌋，L=⌊7n/5⌋。在第二批 2n 个随机读数中，检测数 < L 意味着至少 2n−L+1 个读数为零。只指定其中的 2n−L 个，对非零向量和子集取并，坏概率至多为 2^(2n) m^(p−(2n−L))。当 m>100，p−(2n−L)≤−11n/20 且 m>2⁶，此上界至多为 2^(−13n/10)，对每个 n>0 严格小于 1，同时适用于所有这些素数。小素数只需第 1123–1138 行固定有限的尾部。这一项无需按矩阵条目或素因子枚举建立 n₀。

## E03 审计范围与实际状态

- 初查读取了 `9e552c4e` 的完整树。该版本的两个 Lean 模块为 `CriticalEmbedding.lean` 与 `CriticalEmbedding/Foundations/Target.lean`；另有 `lakefile.lean`。前者仅导入后者。后者只声明 `criticalDim`、`E`、`PrescribedMetricAt`、`PrescribedMetricTarget`。直接导入的旧项目几何文件只导入五个 Mathlib 模块；旧项目 `MainTheorem.lean` 24–46 确有平行化与额外一个坐标，未在这个导入路径上使用。
- 在这些基线 Lean 文件上执行 `rg -n '\b(sorry|admit|sorryAx|axiom|unsafe|opaque)\b' CriticalEmbedding.lean CriticalEmbedding/Foundations/Target.lean lakefile.lean`，无匹配。该扫描覆盖的仅是所列文本，不能替代证明依赖审计。基线项目不存在结论类型为 `PrescribedMetricTarget` 的已证明主定理。对目标定义执行 `#print axioms` 无法完成 E03。
- 初查时在本地 PATH 查询 `lean`、`lake` 均未找到。基线 `BUILD_STATUS.md` 3–5 报告另一环境核对了 Lean 4.35.0、Lake 5.0.0-src+eb6cafb 并取得 2588 个缓存对象；该文件没有全库成功回执。上文属于固定源码和数学接口核查。本次没有取得主定理独立编译或 kernel 依赖列表。
- 冻结后发布前，在实际证明声明上执行 `#check` 核对精确结论，再执行 `#print axioms` 枚举依赖。适用名单为 `propext`、`Classical.choice`、`Quot.sound` 的子集；检视证明入口与所有显式参数，确认不带一个以外部类型类、结构字段、独立存在命题或空前提包装的目标定理。同步保留整个 `lake build`、独立入口编译的实际输出、退出码、toolchain、manifest 和对应 commit。

## 本窗口候选代码复核

### 数值声明

复核了 `DimensionChecks.lean` 的 Git blob `77046c1bfda42e591d2167e4bc75540dabf090f6`，以及从本版生成 .olean 后再导入的实录。两条命令均 exit 0。九个公开引理各仅打印 `[propext, Quot.sound]`。

| 声明 | 核对结果 |
|---|---|
| `fourPointCharge`、`simultaneousCubicCharge` | 1615 行 h=n−1 与 +1 相消，p=⌊n/20⌋，r=96，将费用移项得到精确的整数严格不等式。1948 行的 3916⌊n/1632⌋ 也保留取整。30000 是这两个条件的共同充分界。|
| `restrictedSchurCharge_of_budget`、`fullSchurCharge_of_budget` | 1599–1603 的组数分别为 64 与 2，费用分别为 J+128S+d 与 J+4S+d。两项均显式假设 50(J+128S+d)≤n，保留 n+⌊n/20⌋+1 的严格收费；前一项用 l≥⌊n/20⌋−1。|
| `dyadicPencilBudget`、`pencilDimensionBound_fits`、`pencilDimensionBound_small` | 对 k=⌊log₂ n⌋ 的整数上界，k≥40 时基例取 100 倍，归纳步使用非负仿射函数每步增长至多一倍。从中导出空间 `n/9` 的拟合及 100 倍该整数上界 ≤ n。|
| `jointSchurBudget` | 由 100A≤n 与 100d≤n 得 50(A+d)≤n。应用于 A=J+128S 仍需上游证明统一的 J 上界。若 J≤C·S 且 S=⌈√n⌉，则 S≤2√n（n≥1），可取 n≥(200(C+128))² 来支付 100A。不应对每个几何标记分别选 C。|
| `onTail_forall_mem` | 对给定有限列表取阈值的最大值。`Nat → Prop` 的闭包仍可捕获 M、g，实际条件表与每条对应的尾部证明须在这些变量之外定义。|

已复核 `LogarithmicChecks.lean` 最终 Git blob `1b056680493ff93566ad9e30688c4f8e54174e0e`，与 `validation/logarithmic-checks.log` 的源码哈希一致。其原式保留 3n、97、两个除以 log 2 的底数转换、求和后上取整及外加 20。由 3n<2^(k+3) 与 97<2⁷，得到所需整数上界，继而得到真 d(n)+2≤⌊n/9⌋ 与 100d(n)≤n，尾部起点为 2⁴⁰。文件还按原文精确定义 S=⌈√n⌉，证明在 n≥(200(C+128))² 且 J≤C·S 时，100(J+128S)≤n。组合为 `schurBudget_of_corankBound`；它显式保留对 J 的前提。核对到的五条声明（两条实数/整数对数桥、对数损失、平方根损失和共同预算）在同一编译命令中分别打印 `[propext, Classical.choice, Quot.sound]`，产出 .olean，exit 0。这一结论仍需上游交付独立于标记与几何数据的常数 C 及其界；它也没有证明 P02 的高余秩存在性或 P03 的实测试平面适用性。

### 同一映射与空源声明

发布前复核的 `InterfaceChecks.lean` Git blob 为 `b18fc14f80b22a5c6dcf313902841f8f429b8166`。唯一直接导入为 `CriticalEmbedding.Foundations.Phase1.Interfaces`，该模块在同步主干 `88a480c8` 上的 blob 为 `521440384e63d2e3a293a0243aa90bd47596174c`。

| Endpoint 适配 | 复用的 `CriticalEmbedding.Phase1` 声明与签名核对 |
|---|---|
| `injective_mfderiv_of_prescribedMetric`，27–33 行 | `mfderiv_injective_of_prescribed_metric`，Foundations 138–157 行。对于给定 `F : M → E N`，由原始 g 的拉回等式得每个 x 的微分单射。源证明在 v−w 上使用同一微分和 `g.pos`。|
| `sameMap_conclusion`，37–49 行 | `embedding_and_injective_mfderiv_of_prescribed_metric`，163–171 行。将 N 实例化为 `criticalDim n`，把给定 F、光滑性、全域单射与度量等式原样传入，按公开目标顺序打包四项。全域单射仍由 L05 负责。|
| `exists_witness_of_isEmpty`，51–60 行 | `empty_witness`，173–188 行。在 `[IsEmpty M]` 分支接受任一 g 并构造同一个零映射。`omit [IsManifold …]` 只精简此空源引理的前提。n=0 时空源可以嵌入零维目标，两点离散零维闭流形不能嵌入该单点目标。|

初版 blob `d128af3549c8e78a7984cb8ccabd597f65142b8f` 的独立复编 exit 0；该次记录仅对应改适配之前的文件。同步后，Foundations 的 `prescribed_metric_of_derivative_limit`（114–134 行）还可用于 L05 的点值度量等式。它要求证明同一序列的微分趋于 F 的微分，并且原始残差趋于零。选择序列及获得所需收敛仍属上游责任。

### Lake 验证范围

同步主干 `88a480c8` 加 Endpoint 文件的实际快照保留版本控制中的 lakefile 与 manifest。读取 `validation/lake-build-snapshot.log` 可复核默认命令 `lake build` 的 2608 jobs、exit 0 与模块系统警告。默认入口 `CriticalEmbedding.lean` 仅导入 `CriticalEmbedding.Foundations.Target`，所以该回执覆盖了目标命题定义及其依赖。Endpoint 的数值与几何辅助定理由另一个显式模块目标覆盖。公开入口仍没有类型为 `PrescribedMetricTarget` 的已证明定理。

回读 `validation/lake-build-endpoint.log` 的四份源码哈希及全部结束记录。`lake build CriticalEmbedding.Endpoint.AxiomChecks` 编译显式审计模块，3327 jobs，exit 0。随后 `lake env lean -j1 CriticalEmbedding/Endpoint/AxiomChecks.lean` 独立执行，17 条逐项打印、exit 0。9 条整数引理各使用 `[propext, Quot.sound]`；新版 3 条几何适配和 5 条实数对数/平方根引理各使用 `[propext, Classical.choice, Quot.sound]`。审计入口 blob 为 `4c128dae9446d11e5b6c679cac0c9bf30e44e405`。单独的 `lake env lean -j1 CriticalEmbedding.lean` 同样 exit 0，其内容是目标定义的导入。17 条辅助证明已有实际 kernel 公理回执；E03 对最终 Theorem 1 的门槛仍待实际证明声明出现。

### 失败与修复

初次获取依赖缓存曾因 ENOSPC 使包装进程退出 1，见 `validation/cache-fetch.log`；后续验证复用了已有的固定依赖。最初三个数值引理的 blob `0a281238e5bd0b22e9f8b50d5207e82b65faf9de` 在独立审查的两次运行中退出 0。另一个中间 blob `a2a99bbb6f9b0de9dbc1da2abe1667657585b0c6` 的 dyadic 归纳在第 56 行遇到 `maximum recursion depth has been reached`，独立六引理探针 exit 1，`pencilDimensionBound_fits` 的公理列表含 `sorryAx`。Lean 报错后继续处理后续打印，因此须同时核对退出码与公理列表。改为一般仿射倍增引理后，同一计算在后继 blob 经过七声明检查，最终上述 `77046c1b` 经过九声明检查。这些回执均属于各自列出的辅助声明。

## 第二次续接复核，实图残差、费用量词和实际调度

本次 Convergence 源码来自 `11a446c42aa3e3f0478be46a86e91dfe835e2d30`，Issue #1 评论 `7423945544` 登记了窗口 9 的交付。主干 `90140c44b701db4cfb968d1a412a27da9fa55cab` 的 `Reference/HeightExistence.lean` 第 149–156 行已经证明 `heightExists_of_compact`。对任一紧 Hausdorff 光滑源，它给同一个 `b : M → E (2*n+1)` 的光滑性、嵌入性及逐点微分单射。窗口 2 的高度余量定理可用此 b 与指定辅助度量。完整参考图、安装与随后实际修正仍需另行构造。

| 检查项 | 对应的输入和结论 |
|---|---|
| 原始 g 与同一极限 | `Convergence/PhysicalResidualBounds.lean` 第 79–104、132–156 行定义 `D_j=(μ²h_j)⁻¹(g−γ(F_j))`。每个 x 选择一张固定材料图，相同的坐标方向贯穿所有 j。每槽可各选常数和生效时间。逆图切映射满射给任意固定切向量对的界，且 `δ_j=μ√h_j→0`、`g−γ(F_j)=δ_j²D_j`。`NativeSeriesEndpoint.lean` 直接将三项交给固定依赖的 `smooth_repair_series_metric_limit`，用真实递推的函数等式识别有限和。结论对显式 `P x = F 0 x + ∑' j, U j x` 同时证明四项。 |
| 两种实图输入 | `fixedChartResidualBounds_of_native_gram` 从同一递推的光滑初值和增量推出所有实际 F_j 光滑。中心 c_j 属于固定图的 target，尺度 s>0 对历史固定，且 `c_j+s•y_j=e x`。原始 g 与实际 nativePosition 的导数在同一观测点和同两槽比较。`fixedChartResidualBounds_of_outgoing_estimates` 使用窗口 9 的下一步分量定理，逐槽将阈值 K 平移到 K+1，允许 A_j 随步变化，要求实际支付 `A_j h_j^(1/64) ≤ C`。`ErrorTransferJets.lean` 第 138、233–246 行的零阶出步估计针对 `F+μ•V`。调用者需用实际空间缩放和图转换，证明该映射就是 F(j+1)。 |
| 图册与预先定价 | `ChartBuffer.lean`、`ChartTransport.lean` 取覆盖 x 的实际材料图及一个紧缓冲。固定阶 k 的比较常数控制 0 至 k 阶，独立于操作 j。高阶适配仍须实际增量的局部等式和物理区域向原生区域的映射。`NativeHeightBudget.lean` 允许低阶材料图逐参数、操作及观测坐标变化，使用相同实际函数在邻域的等式。首选区域与 A,B,T 在这些选择前固定。`FiniteAtlasHeightBudget.lean` 在固定有限材料图族和源内闭缓冲上推出统一转图常数。`ChartBudgetClass.lean` 对固定 O,A,B 上全体合格 (f,w₀,w₁) 取 C>0，有了 ρ 再选 r=ρ/C，之后选 s,μ,t,U。位置和导数分别按 C(sμ)t_j 与 Cμt_j 付费。 |
| 实际调度及高度账 | `ScheduledSeries.lean` 取窗口 9 的同一 state 和 entry。操作区间均为 [entry_r,entry_{r+1})。位置和相邻状态步长 move 满足逐点更新。`ScheduledNativeSeries.lean` 的接口将同一个 move 用于各阶控制与增量账，残差取同一状态位置与原始 g。导数范数和分量内距离都用辅助度量。导数账、值账分别付一次投影算子范数，跨分量付两端的值误差。 |
| 安装和修正交界 | `HistorySplice.lean` 要求完整函数等式 G₀=F_K。安装前缀取 j<K，修正从 j=K 的 W₀ 开始，K=0 时直接取共同初值。逐点级数等式将两种起点写法识别为同一和。前缀费用命题要求逐项费用非负。从空 M 上对所有点的范数界不能推出实数费用非负。 |

这些终端消费者接受按同一组物理数据兑现的实图增量界、原始残差和高度费用。它们不产生任意给定 g 的合法修正操作、每块的强制退出和对应的全部付款。全域单射按分量内弦长和分量间分离两种情形证明。空源用已有的独立见证；非空情形的接口仍允许不连通、不可定向源。绝对整数门槛须在流形和度量选择之前真实获得。

### 本次逐项检验回执

`NativeSeriesEndpoint.lean` 的 Git blob 为 `06cef14677c2d5c757b8a0ac833d7de01b5dad2a`。显式 Lake 目标的 3810 jobs、独立 `lean -j1 -DwarningAsError=true` 源码检查和另起进程导入编译产物的四个 `#print axioms` 全部 exit 0，首次即通过。`FixedChartResidualBounds` 是一个定义，另外三项是定理。四项各自的完整公理清单均为 `propext, Classical.choice, Quot.sound`。回执 blob 为 `7d944b36721d2f8de28349c6496bc66b2f23d873`。[实图终端全日志](validation/continuation-native-series-endpoint.log)

`ChartTransport` 的最终源码 `48f1657046ce9889c43da92efde354f6e1943caf` 通过 2966 jobs、独立严格源码检查和一项公理查询。`ChartBuffer` 的首轮对局部模型记号进行字段查找时失败，另一处逆图等式的区域归约亦失败，退出 1。改为显式模型并在逆图化简前转写区域后，最终源码 `13581b5da125a407fff9d3c7b424f7300937a64e` 通过 2967 jobs、独立严格源码检查和两项公理查询。上述三项定理均只用同一组三个标准公理。[图变换日志](validation/continuation-chart-transport.log) · [缓冲区两轮日志](validation/continuation-chart-buffer.log)

`FiniteAtlasHeightBudget` 的第一次 Lake 进程因环境中断失去会话，没有可恢复的退出码。恢复后的严格源码、3616 jobs 的 Lake 目标、独立导入的两项公理查询均退出 0。`ScheduledSeries` 的四项调度定理也有单独的成功回执。本表中 `ScheduledNativeSeries` 和 `HistorySplice` 记录的是源码量词审查；它们的最终 kernel 结果应以各自的构建和统一审计回执为准。上述辅助模块的严格检查均不能替代公共目标的存在性证明。[中断的真实日志](validation/continuation-finite-atlas-height-budget-interrupted.log) · [恢复后的有限图册日志](validation/continuation-finite-atlas-height-budget.log) · [调度日志](validation/continuation-scheduled-series.log)


### 固定基准平移和真实零阶增量

论文 2296–2305、3310–3317 行对固定起点减去基准在中心的值。之后的物理增量在坐标中为 $U_j(c+sy)=sμV_j(y)$。若改为相邻两期各减自己的中心值，根据 `Installation/Bridges.lean` 第 31–32 行，可直接算出

$$
\operatorname{nativePosition}(F_{j+1},c,s)(y)-\operatorname{nativePosition}(F_j,c,s)(y)
=s^{-1}\big(U_j(c+sy)-U_j(c)\big).
$$

因此乘回 s 后还需要加回 $U_j(c)$ 才得到实际位置差。取非零常值平移 $U_j\equiv v$，公式左边恒为零，而真实位移处处为 v。若各期都减同一个基准中心值，则差中不丢 $U_j(c)$。`NativeSeriesEndpoint.lean` 的 Gram 界只读取物理位置的导数，`Convergence/Smoothing/PhysicalTransport.lean` 第 24–34 行证明固定中心平移在这一导数中消去。高度值费用以及所有包含 k=0 的增量估计要读取完整实际 $U_j$ 的邻域表示。`NativeHeightBudget` 和 `FiniteAtlasHeightBudget` 明确以该实际函数的 germ 等式为前提。这项区分保留了跨分量的两端距离付款。
