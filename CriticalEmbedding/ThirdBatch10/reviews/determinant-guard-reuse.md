# 从真实矩阵误差转移行列式下界

固定 Mathlib 已经给出定量的矩阵行列式增量控制。主库在 Analysis/Normed/Module/Alternating/Basic.lean 383 的 ContinuousAlternatingMap.norm_image_sub_le，对有限索引 i、连续交替型 D 与两组输入 A、B，给出

‖D A − D B‖ ≤ ‖D‖ · (Fintype.card i) · (max ‖A‖ ‖B‖)^(Fintype.card i − 1) · ‖A−B‖。

* 取 i 为带 Fintype、DecidableEq 的行、列索引，标量 ℝ，每个输入行为 i → ℝ 并取有限 Pi 的上确界范数。LinearAlgebra/Matrix/Determinant/Basic.lean 53、64 的 Matrix.detRowAlternating 是行上的交替多线性型，Matrix.det 的定义就是它的取值。Topology/Instances/Matrix.lean 212 的 Continuous.matrix_det 用恒等矩阵函数提供连续性。ContinuousAlternatingMap 的真实结构扩展写法按 Topology/Algebra/Module/Alternating/Basic.lean 111 为 { Matrix.detRowAlternating with cont := continuous_id.matrix_det }，类型固定成 (i → ℝ) [⋀^i]→L[ℝ] ℝ。这样不需额外有限维空间参数，也不需再证另一版 determinant Lipschitz。要求的是有限的行列和相应的实标量模型。
* 对矩阵采用 open scoped Matrix.Norms.Elementwise（Analysis/Matrix/Normed.lean 208–217）。Matrix.norm_def 在 84 行把该范数等同于两层 Pi 范数；其 Matrix.norm_le_iff (hr : 0 ≤ r) 在 94 行把 ∀j k, ‖A j k‖ ≤ r 合为矩阵范数界。MVT 之外所需的解析常数在两矩阵范数≤R 时就是 ‖D‖ n R^(n−1)，n 为实际方阵阶。它仅随固定维数、所选范数和半径 R 变化。若已有的是 ℓ² 算子范数或别的标架范数，须先给度量比较；不得用二层 Pi 范数的定义相等去改写。需要逐行细分时，同文件 375 行 norm_image_sub_le' 给出每行误差乘其余行范数最大值的总和。
* 原文 2523–2536, 2896–2909 行规定同图同一标架下的实际矩阵 M_x(ξ)c = Π_x(ξ⊙c)。J6d 估计同一抽样的复值实线性归一化余切场差。由 N02 的值恒等式它坐落在复嵌入的实余切空间；回到实协向量时可取 Complex.reCLM。Analysis/Complex/OperatorNorm.lean 37 给 Complex.reCLM_norm = 1，Analysis/Normed/Operator/Basic.lean 408 的 ContinuousLinearMap.opNorm_comp_le 控制后复合。随后仍须给真实 Π 的有界性、Π 从名义到实际的变化、实际或名义 κ 的零阶有界性，以及纤维标架和对称张积读数相应的固定范数比较。用双线性展开得到矩阵误差；w·Dφ/波长的 J6d 控制只支付其中协向量移动这一项。若不同标签图的真转移 Hessian 没有计入 Hessian 常数，J6d 的前提也未就绪。
* 给出名义的 |det B|≥2cΔ、两矩阵半径 R 以及上式误差≤cΔ 后，norm_sub_norm_le（Analysis/Normed/Group/Basic.lean 747–749，取 B、A，并用 norm_sub_rev）给实际 |det A|≥cΔ。此处不需要某个矩阵先可逆。原文 d₁/b=h^γ、保留 γ−ν−σ>2nβ+η 的严格量差，才可让名义→实际的 O(h^(γ−ν−σ)) 比 Δ=h^(2nβ+η) 小到上述预算，并要求常数均不依 h。
* 本地按 recon/tree.json 的 Git blob 逐一认同 1558/1558 份既有 Lean 文件，再查矩阵行列式扰动/均值同名出口；基准树中的 SignedPencils/P02/DeterminantBounds.lean 是特定 gapDeterminant 的绝对值界。固定 globalEmbedding 的主生产者文件中也未查得比上式更直接的有界半径矩阵增量出口。项目其余 N02 与 J6d 属当前窗口已注册接口。此项仅记录可直接复用的库出口，不认领几何实例、不提交新包装。没有运行原生 Lean。
