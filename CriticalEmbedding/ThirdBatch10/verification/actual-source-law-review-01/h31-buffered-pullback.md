# H31 同一实际谱比在缓冲盒上的直接推前

固定项目 29351dba8920dc806f96f2702897a6ad2dbf48f9。H31 为 CriticalEmbedding/NewBatch06/FixedMaterialDivisorReserve.lean，Git 8e3ca2629cd3ee5de2ea1b461309b290dc1a91f9，C5 为 1814 B 候选 992068d1a593bb67c255d200415579bb4af42cbc。以下为已有接口的源审和数学接线。

**直接使用 actual。** H31 第72–75行以同一 U,H,Z 定义 r(z)=spectralRatio(gramCross(Z(z)),gramDet(Z(z)))。第78、82、85–91行给 K=closedBall(p₀,ρ)×[L,R]、L<t₀<R，并给每个 (p,s)∈K 的环境 ContDiffAt ℝ ∞ r (p,s) 及 ∂ₛr(p,s)>G=μ/2。这已经是 C5 所需标量与整窗地板，两个端点包括在内。这里无需把原列 Gram 读数另认回 r，也无需求导正矩阵平方根。

   在 P 配自然 Borel 可测结构的模型上，令 O=int{z | ContDiffAt ℝ 1 r z}。在 K 每点将 ∞ 阶降至有限阶 1，再用 Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 的 Analysis/Calculus/ContDiff/Defs.lean:1035（c589e5644a4a5d3317e398c306ec04bea45041fd），可知 K⊆O。r 在 O 的子类型上连续和可测。MeasureTheory/Constructions/BorelSpace/Basic.lean:387–406、658–660（a7ed6e2bc514a11e0020534b4fdcbbcaeee21481）使 P×ℝ 的乘积可测结构等于 Borel，只需实因子第二可数。这里用有限阶的邻域性质，没有假设所有阶在共同邻域都光滑，也不需要 r 在 O 外可测。

   设 Y 只具可测结构，给定可测 p:Y→P、s₀:Y→ℝ，常数 a>0，横向测度 ν 任意，横向可测集 B，纵向闭区间 I。令 Ψ(y,v)=(p(y),s₀(y)+av)，并实际核定 Ψ(B×I)⊆K。则 W=Ψ⁻¹O 可测，(r∘Ψ)|W 联合可测；固定 y 时仿射时间映射连续，故对每个 (y,v)∈B×I，W 的该时间纤维含 v 的实线邻域。全域总函数 Φ=r∘Ψ 原字确定。在每个闭盒点，包括端点，其切片环境导数为 a∂ₛr(p(y),s₀(y)+av)，因此可取正地板 aμ/2。对 σ=(ν.prod volume).restrict(B×I)，C5 的结论为 AEMeasurable Φ σ，以及 σ.map Φ≤(ν B·ofReal(aμ/2)⁻¹)•volume，其中倒数在 ENNReal 中取。作为模型内结论，到此不需再提供一个全域可测的实际 r；C5 自身在 W 内保真取可测扩张。

**必须使用 raw 时。** 写 T=phaseRowGram U V，f=spectralRatio(Im T₀₁,Re det T)。H31 第91–99行给两列在 K 的环境光滑性、逐点 Re det T>0、r=f 于 K。由有限 Gram 收缩及 B06/SpectralRatioSmooth.lean:17–25 的 contDiffAt_spectralRatio，f 在 K 环境可微。固定 p 后在非退化 [L,R] 用两函数的 EqOn 先比较 derivWithin，再各自还原为环境导数，故连 L,R 处也有 ∂ₛf=∂ₛr>G。实际库接口为 Deriv/Basic.lean:628、471 与 TangentCone/Real.lean:100 的 uniqueDiffOn_Icc。这一步从两边已有的环境可微出发。单有 AE 等价不足以支持它。可用 f 代 r 重复上面的缓冲构造，另无统一正行列式下界的需求。

**已有 C3/C2 何时能用。** C3（5374 B，3e67b40dc3dbe0b8d6c095a89ebb094c76a1251e）的列 jet 式给 m²(p+m)r′=16J，这里 p=λ₊、m=|λ₋|、J=2db′−bd′。若输入是 |J|≥γ 且 0<p,m≤C，则 |r′|≥8γ/C³，点态 d>0 即够；C3 自己仍需各环境芽的正图关系。C2 v2 源 4510 B，19feae16c3b95fb42b29db383420e8cd8adfffa5。若需 C2 的归一化 u，H31 的 0<c<p,m<C 给 A=C/c、A⁻¹≤r≤A，故 u=√r−1/√r 满足 |u|≤√A−1/√A。du/dr=(r+1)/(2r^(3/2)) 在 r>0 递减，于是 |u′|≥G(A+1)/(2A^(3/2))。若已切换至 v，再乘一个 a。C2 头要求全域可测的 u，可从同一缓冲上可测的 u 作保芽扩张，然后将原盒上的 spectralRatio(u,4)=r 转给同源法则。C2、C3 是匿名检查；在直接 C5 路线上无需调用两者。

**与实际抽样的接点。** C5 在这里控制的是字面 Φ=r∘Ψ 那一份推前。要用于论文层面的 stratum，仍须提供其物理参数图、同一实际读数、固定切片时 p 不变或另有链式导数控制、收缩后整盒落入 guard，以及原先抽样法则的密度/支撑。若只在实际法则 Q 下有物理读数与 Φ 几乎处处相等，则先由 Q≤M•σ 控制 Q.map Φ，再在 Q 上传递。此处无新增声明，未运行 Lean。
