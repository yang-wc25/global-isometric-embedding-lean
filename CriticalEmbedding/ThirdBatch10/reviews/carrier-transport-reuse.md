# 已抽取载波的梯度在共同缓冲区内的移动

固定论文第 2896–2908 行将两项误差分别估计。继续站点的低阶几何数据至参考点要付出 b⁻¹，移动同一次抽取的相位梯度依赖沿途的相位 Hessian。后一项可以直接调用已固定的 mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`，无需增加公共定理。

**现有接口。** `Mathlib/Analysis/Calculus/MeanValue.lean` 第 500 行的 `Convex.norm_image_sub_le_of_norm_fderiv_le` 依次接受集合 U 中每点 z 的 `DifferentiableAt ℝ f z`、每点的 `‖fderiv ℝ f z‖ ≤ C`、`Convex ℝ U` 及 x、y 的成员资格。结论是 `‖f y - f x‖ ≤ C * ‖y - x‖`。第 508 行的 `Convex.lipschitzOnWith_of_nnnorm_fderiv_le` 用非负实常数和非负实范数给出整个 U 上的 `LipschitzOnWith`。第 423 行的 `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le` 接受一个已指定的集合内真实导数。以上结论允许取目标为实连续线性映射空间 E →L[ℝ] ℂ。

**代入 N02。** 在一张观测图内固定抽样参数和净标签 m。所有 z 共用同一族波长、同一 w 和同一组函数 Fₗ=phaseₗ∘χₗ。取 H≥0，并在共同凸缓冲区 U 每点对每个存活标签要求 Fₗ 为 C² 且 ‖D²Fₗ(z)‖≤H。已知 ∑|mₗ|≤4、0<w≤wₗ 时，N02 的 k=1 界和有限求和给出 ‖Dκ(z)‖≤4H。`norm_iteratedFDeriv_one`（ContDiff/FTaylorSeries.lean 第 944 行）把同一实际余切场的一阶范数转换为 `fderiv` 范数。

均值定理另有逐点可微前提。把 S 取为 ∑mₗ(w/wₗ)Fₗ，S 在每个 z 处为 C²。有限阶连续可微性在 z 的某邻域保持，有限支撑允许在同一邻域对原标量指数作链式法则，取得 κ=D(ofReal∘S) 的邻域恒等式。`ContDiffAt.fderiv_right_succ`（ContDiff/Comp.lean 第 728 行）给出此导数场的 C¹ 性，再由 `Filter.EventuallyEq.differentiableAt_iff`（FDeriv/Congr.lean 第 138 行）得到 κ 的可微性。Lean 对不可微点的 `fderiv` 也有定义，单独的数值上界不能给出这一前提。

于是 ‖κ(y)−κ(x)‖≤4H·dist(y,x)。同一结论适用于提取出的实余切场，因为 N02 首项把它经 `Complex.ofRealLI` 等距嵌入；`LinearIsometry.norm_toContinuousLinearMap_comp` 保持后复合的算子范数。若两点之间的直线段在受控域内，只需把均值不等式用在该段上，`convex_segment` 提供凸性。对同一固定样本，‖y−x‖≤C₀d₁h⁻ν 给出 4HC₀d₁h⁻ν。若 H 与尺度无关，这正是原文相位梯度移动的阶。

**换图及支撑条件。** D²Fₗ(v,t) 等于 D²phaseₗ(Dχₗv,Dχₗt) 加上 Dphaseₗ(D²χₗ(v,t))，均在相应基点评价。原 #8 须从所选标签的真实图和共同缓冲区证明包括两项在内的统一 H。即使最终非凸支撑只含两个点，也不能仅凭这两处的 Hessian 估计控制梯度差。令 E=ℝ、m=w=wₗ=1、φ(t)=2t³−t⁴。在集合 {0,1} 上 φ″ 恒为 0，而 φ′(0)=0、φ′(1)=2，归一化载波的梯度在两点相差 2。两点间的线段上 φ″ 有非零值。若只有一条域内曲线受控，沿曲线的估计按弧长计，还需把弧长与材料坐标距离联系起来。

低阶几何数据的 b⁻¹ 代价、nominal determinant 的余量、从实际符号及系数得到的 Lipschitz 常数，以及误差能否保留 Δ 下界，仍属于原 #8 的实际实例。这份交接只查现成接口及其应用条件。
