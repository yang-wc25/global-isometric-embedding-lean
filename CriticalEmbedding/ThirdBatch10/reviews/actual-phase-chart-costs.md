# 固定抽样相位经换图的 Hessian 与净载波导数

供原 #8 的 Q02.04/Q03.01 实例接线。固定论文第 2494–2496、2547–2551、2565–2573、2752–2755、2801–2807、2896–2909、2931–2956 行。下列换图公式、有限图册的转移导数界及正阶复合估计均可完全复用。把论文实际选定的物理标签和缓冲区代入这些接口，是剩余输入。

**1. 固定一次抽样，写出实际分子。** 在同一个观察模型中，令 χ 是观察坐标到该标签定义坐标的真实转移，v=χ(x)−z。对称矩阵 H=R+iQ 和 ξ、z 在观察点变化时固定。由 w_l=d_l²，实际单位载波是 exp(iψ_l/w_l)，其中 ψ_l(x)=ξ(v)+R(v,v)/2。Q 给高斯包络。取 `CriticalEmbedding.SignedPencils.P04.quadraticPhase` 的实部并复合平移。`quadraticPhase_contDiff`、`quadraticPhase_hasFDerivAt`、`quadraticPhase_hessian` 给出中心及中心外的源坐标数据：一阶 ξ+R(v,·)，二阶 R，更高阶由常值二阶导继续求导为零。见 `SignedPencils/P04/QuadraticPhase.lean` 第 22–55 行。

**2. 在整个比较区间上支付换图二阶项。** 将实标量相位和 χ 代入 `CriticalEmbedding.Phase1.phase_hessian_change_of_coordinates`（`Foundations/Phase1/ProjectionGeometry.lean` 第 44 行）。在 x 有

\[
D^2\psi_l[h,k]=R(D\chi h,D\chi k)
 +(\xi+R(v,\cdot))(D^2\chi[h,k]).
\]

若比较区间上 ‖Dχ‖≤A₁、‖D²χ‖≤A₂、‖ξ‖≤X、‖R‖≤B、‖v‖≤L，便有 ‖D²ψ_l‖≤BA₁²+(X+BL)A₂。将 `Convex.norm_image_sub_le_of_norm_fderiv_le` 用到实际协向量场 Dψ_l（Mathlib `Analysis/Calculus/MeanValue.lean` 第 500 行）。参考点到观察点的线段若在共同缓冲区内且长度 \(\le C d_1 h^{-\nu}\)，梯度漂移便是 \(O(d_1 h^{-\nu})\)。更一般可在已给长度界的分段路径上逐段累加。原 #8 须给出该路径及全程上界、各标签相位与物理因子在该区间的同一性。材料低数据延拓的 \(O(d_1 h^{-\nu}/b)\) 是论文第 2897–2903 行另行支付的费用。

**3. 固定有限阶可直接取表。** 对有限光滑图册、每对图的紧重叠块 Aᵢₗ 及其包含关系、同一正缩放 s≤1，`CriticalEmbedding.Convergence.Smoothing.exists_finite_nativeTransition_power_bound` 对任意两原点及所有 1≤i≤n 给真实转移 ‖Dⁱχ‖≤Jⁱ。`exists_nativeTransition_jet_bounds` 给出更精确的 sⁱ⁻¹Cᵢ。见 `Convergence/Smoothing/NativeChartTransitions.lean` 第 83、102 行。实例需识别两个实际图、指定紧块并证明评估点落入；两张图若采用不同缩放，应先计入缩放比。

在开观察域 U、开标签域 V、χ(U)⊆V 且两实际函数在各自域光滑时，固定 globalEmbedding 的 `GlobalEmbedding.Continuation.actual_positive_joint_chart_composition`（`src/Probes/Probes/ActualPositiveChartComposition.lean` 第 16 行）取 j=k+1。对 1≤i≤j，喂入两个输入函数的 ℓⁱ⁻¹ 加权真导数，得到 ℓᵏ‖Dᵏ⁺¹ψ_l‖≤actualFastChartTransferCost(T,j) K。取 ℓ=1，以上紧集的 Jⁱ 和二次多项式的一、二阶表给无波长损失的 H_k。净标签满足 Σ|m_l|≤4、0<w≤w_l 后，这就是 N02 消费者所需的每标签 H_k，从而 ‖Dᵏκ‖≤4H_k。取 ℓ=b 则直接给后续慢加权表；仅用此加权表在 k=1 时只能保证 O(1/b)，参考点的 O(1) Hessian 应取 ℓ=1 或直接使用第 2 步。

**4. 实际物理交接。** 还须原几何证明所选 (ξ,R) 的一致界、中心及相位的重叠识别、共同缓冲路径以及材料低数据和行列式余量。在给定局部标架中，`GlobalEmbedding.Continuation.slow_linear_jet_bound`、`slow_bilinear_jet_bound_norm`（`src/Analysis/Smoothing/WeightedActualOperations.lean` 第 20、32 行）可对**给定**慢系数场和协向量作固定张量收缩，产出标准 bʲ 加权界。若采用论文较强的 Dʲ[M_x(κ_x)]=O(b¹⁻ʲ)，还需同一标架中固定协向量的系数真导数表、零阶系数界，以及 κ 的无权固定阶界；在乘积规则中分别估计每个分配。若标架本身首阶已耗 b⁻¹，论文第 2953–2956 行采用含 d/(bΔ) 的预算。所有结论均在实际共同观察模型中比较，缓冲区的等式运输见同目录 `carrier-germ-transport.md`。

**整段匿名消费者的独立核对。** 已核 `notes/proof/carrier-segment-interface.lean.txt`（957 字节）。在本地项目及固定 globalEmbedding 可读源码中未找到同一实际 κ 的双点结论。N02 给单点 jet，现有两个匿名载波检查及 J6c 均给单点预算或整函数载波等式。Mathlib `Convex.norm_image_sub_le_of_norm_fderiv_le` 完整供应均值步。候选还要证明该具体 κ 在每个段点环境可微。由存活相位的 C²、有限和、`ContDiffAt.cexp` 得到实际 a 的 C²；`ContDiffAt.fderiv_right` 给 Da 的 C¹，`Complex.exp_ne_zero`、`DifferentiableAt.inv` 及 `DifferentiableAt.smul` 给 (-Iw/a)Da 的可微性。结合 N02 的 k=1、`norm_iteratedFDeriv_one`、w/w_l≤1 和绝对重数预算，在整段得到 ‖Dκ‖≤4H，然后取两端点。此接口是对同一真实协向量的匿名集成检查；H 与段长来自上列物理数据。后续跨图或仅局部比较原乘积时，先在一个观察模型、整个比较段的各点建立同一载波的邻域相等。
