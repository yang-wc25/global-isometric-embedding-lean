# 原 Correction 到 N02 的 Lean 接口

原 Correction 子树与本轮主控读回的 Git 树同为 `8638ad4d61391982e620bc92dc442fc6c646ad63`。其 Phase1 子树为 `3346d6e84c4e7ef7a7921f7223d456d564f05051`，26 份 Lean 源逐份匹配 Git blob。B03 手稿所在的 CompactParametrix 与 NewBatch10 在本地索引中的 44、56 份 Lean 源也逐份匹配各自记录的 blob。

| 接口 | 已实现的输入与输出 | 对物理实例的要求 |
| --- | --- | --- |
| 物理实相位 → N02 | `SignedPencils.P04.quadraticPhase`、`quadraticPhase_contDiff` 与 `quadraticPhase_hasFDerivAt` 给指定 ξ、H 的复多项式及导数。取实部，并代入本次抽样的实际坐标转移后，可作 `φ : Label → E → ℝ`。N02 的公开定理是 `ThirdBatch10.normalized_carrier_fderiv_and_jet_bound`。 | 仍须从同一次实际展开产生 `p : Occ →₀ ℤ`、`label : Occ → Label`、`wavelength`、支持上的实际相位与最快波长，以及 ℓ¹、正则性和导数预算。J6c、J6d 都是匿名测试；实例要调用公开 N02 或重演测试中的已有库步骤。 |
| N02 实协向量 → 点态符号 | N02 的第一结论是 `κ x = Complex.ofRealCLM.comp ρ`，其中 ρ 是带系数的实相位微分和。因此可直接取 `ρ = Complex.reCLM.comp (κ x) : StrongDual ℝ E`。在该观察模型中，`CriticalEmbedding.Phase1.normedMixedStressPencil j (B x) ρ` 输出从实余切空间到实际核 `(B x).ker` 之对偶的连续线性映射。给复振幅 b 时，`complexMixedStressPencil j (B x) ρ b` 输出核上的复值读数。 | 该接口的**方向槽为实协向量**，复值 b 是不同的槽。必须提供实际应力张量识别 `j` 和来自同一安装映射的形状映射 `B x`。文件为 `Foundations/Phase1/{WeightedPhysicalReading,ComplexPhysicalReading}.lean` 第 34、57 行。 |
| J6d 两点差 → 同框符号差 | `NewBatch01.mixedStressAngularPencil j C` 将方向槽打包为连续线性映射，`mixedStressAngularPencil_apply` 将其值识别为原符号。固定 C 时，作用于两个方向之差的范数至多为算子范数乘方向差。由两端的 N02 恒等式、`Complex.ofRealLI` 和 `LinearIsometry.norm_toContinuousLinearMap_comp`，两个实方向之差与两个 κ 之差范数相等，J6d 的常数原样保留。若 B 随点变化，`NewBatch01.exists_smooth_central_kernel_mixedStress_family` 接受开集上的光滑 B、中心满射等数据，产生同一中心核中的光滑算子族 L，且在其域上对每个方向精确识别行框及原核。 | 比较 L(y)ρ(y) 与 L(x)ρ(x) 时，J6d 只支付固定算子乘方向差的一项；另一项需要同一行框下 L(y)−L(x) 的定量界及相应方向的零阶界。行列式仍需统一方阵基和余量。见 `NewBatch01/Continuation/PhysicalPencil.lean` 第 25、32 行、`NewBatch01/MovingPencil/Family.lean` 第 39 行与 `Phase1.KernelAtlasChart.coordinatePencil_eq_reading`。 |

原 Correction 的 `affine_material_source_jet` 对给定 f 计算仿射源变换；`weighted_nativeVelocityOn_jet_le` 读取给定位置场的导数表；`weighted_quarticPosition_velocity_jet_le` 合并四个已给 `NativeVelocityTable` 的位置。B03 的整数标签/中性投影交接是 Markdown，B10 的 `hermiteWickEquiv_mem_restrictTotalDegree_iff`、`totalDegree_bind₁_le` 控制多项式次数。B08 的 `realCarrier_inner_split` 可在一个给定单位载波 u 上拆出中性项与 u² 项。以上均未从 Correction 的实际响应树产生带符号出现位置及其物理相位。

原蓝图第 72、83 行的 `actualCarrierGradient`、`actual_mixed_gap`、`mixedOneStep` 是 Q02.04/Q03.01 的预期接口。核过的 26 个实际 Lean 文件没有这些声明。当前可以把**已给**载波接到现有应力符号；尚缺同一抽样的物理响应词生产、保护区上的定量矩阵比较和实际混合解算器。
