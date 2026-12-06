# 物理谱比值的横向导数与实际抽样坐标

核对了本地项目索引中 NewBatch06 的 68 份及 SignedPencils/P04 的 21 份 Lean 源，逐份匹配 Git blob。论文第 1952–1956 行由左二平面的横截变化开出真普通重根，再将区间识别为真应力符号的角标签；第 2801–2810、2825–2830、2849–2853 行在实际抽样的小球内沿这个角坐标切片。

| 已有 Lean 出口 | 所给横向变量或谱量 | 接 N01 时的边界 |
| --- | --- | --- |
| P04 `exists_smooth_schur_family_lift`、`exists_smooth_marked_phase_hessian`，B06 `exists_smooth_physical_hessian` | 前者由已给解析且微分满射的 S、光滑目标 Z 产生 ψ，满足 S(ψ(open,t))=Z(open,t)。后两者从给定位置和协向量列，产生对称且虚部正定的局部光滑 H，满足 HX=F。 | 需要将 S、Z 和 lift 的点识别为这次实际安装源的角 Schur 图、预定左右核以及其独立抽样坐标。仅有 t↦ψ(open,t) 是一条曲线。 |
| B06 `sqrtWeightedColumns_gram_eq_phaseRowGram`、`exists_uniform_physical_signed_spectral_bounds` | 对同一对列 X,F，有加权双列的 Gram 等于 `phaseRowGram X F`。后者在真实参数球和紧标记集上给两个谱值的正负、统一上下界与谱成员关系；参数 P 只需是伪度量空间。 | 标量谱比只读 `gramCross`、`gramDet`。因此若在所需邻域逐点识别同一行 Gram，便可传递比值；不必证明可选 H 全矩阵相等。这些正负谱界自身不产生导数。 |
| B06 `exists_elected_physical_spectral_chart`，`ElectedPhysicalSpectralChart.lean` 第 24、60 行 | 在已给 X、F 和秩/独立性输入上选右列及 a、c₀、c₁。在同一 s 窗中计算 `restrictPhysicalLeftPair X a (c₀+s•c₁)`，并证明 μ≤deriv actual s、实际谱比等于平面比值。 | 其导数属于所选左读数曲线，未提供这条曲线相对于实际提案法的坐标图或 Jacobian。 |
| B06 H31 `exists_fixedMaterial_physical_shifted_divisor_reserve`，`FixedMaterialDivisorReserve.lean` 第 16、30、90、100 行 | 在给定 j、Hmetric、Bhat、Dshape、基、约化和同一 crossing 证书后，对参数球中的每个 p 和 s∈[L,R] 证明 `μ/2 < deriv (fun u => actual (p,u)) s`。actual 是同一加权谱的 `λ₊/|λ₋|`。中心切片要求 ξ 与右读数 r 固定；第二左读数是 row(c₀+s c₁)。`Dshape (e i)` 是构造 F 的材料方向导数。另有光滑命中时间 τ(p) 和该时刻的分母下界。 | N01 可用整段严格导数界。固定材料方向、选中时间 τ(p)、指定左读数的标记 s 都没有自动成为给定随机样本的一条自由坐标。 |

**物理实例尚需的等式。** 固定材料点、一个标签和其余抽样坐标 y，令 u 为真抽样切片。足够在每个切片点的邻域识别 `Rsample(y,v) = actual(p(y),s(y,v))`，并证实际参数落在 H31 同一窗、`s(y,·)` 可微且 |∂ᵤs|≥a>0。链式法则即给 N01 所需的 |∂ᵤRsample|≥aμ/2。若 p 也随 u 变，必须计入 Dₚactual·∂ᵤp 并控制可能的抵消。广坐标到归一化坐标若另乘收缩尺度，应在真实导数中计入一次。测度端仍要把这一坐标图与同一有密度的抽样律识别；同一标签的不同分量无需概率独立。

T8-BC.J1（7462895300）已保留上述物理接口。现有 P04、B06 声明可供其用来识别实际谱与标记导数；本次核过的源码里尚未见从已安装普通重根和实际抽样律产出该坐标身份的声明。
