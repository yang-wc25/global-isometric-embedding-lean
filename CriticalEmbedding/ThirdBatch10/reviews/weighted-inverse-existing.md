# TeX 2947–2959 的加权逆导数已有复用路径

在固定 `globalEmbedding@3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` 的本地源码中，欲议的任意固定阶“一次 Δ⁻¹”估计已经还原为现有声明。无需登记新的逆 jet 生产者。

- `GlobalEmbedding.Paper.inverse_derivative_bounds`，`src/Foundations/GlobalEmbedding/Paper/InverseDerivativeBounds.lean` 21 行，Git blob `6a85a21c51eb7b38029e36dabc50734517db001b`。在实 Banach 代数上直接对实际 P⁻¹ 求导，以零阶逆界及 P 的正阶导数为输入。
- `GlobalEmbedding.Continuation.actual_inverse_slow_weighted_jets`，`src/Analysis/Smoothing/WeightedActualInverse.lean` 81 行，Git `bd0cf1d7793ba87d0efa8f5a040382e5ab96b9e2`。对任意实正尺度 ell，直接输出 ell^r‖D^r(P⁻¹)‖ ≤ slowInverseMajorant B M k（r≤k≤j）。输入中从一阶才要求 ell^k‖D^kP‖≤M，零阶要求是 ‖P⁻¹‖≤B。
- `GlobalEmbedding.Continuation.actual_inverse_slow_weighted_jets_on_samples`，`src/Probes/Probes/ActualIncrementSampleInverse.lean` 141 行，Git `a04f40ba37e4657c83075006f5decc11abbff2a5`。P 只须在同一开 O 上光滑且可逆。上述两个定量界、相应的输出界均限制在任意给定的 S⊆O，可直接取实际闭支撑。无需 S 内部、S 的开性或闭性、逆的既有高阶表或 P 的零阶 upper bound。

**实际常数归一化。** 在每个已检验混合标签上固定 Δ>0，取 P̃=Δ⁻¹•P 和 ell=d。若 ‖P⁻¹‖≤B/Δ，且对 1≤k≤j 有 d^k‖D^kP‖≤M_jΔ，则 ‖P̃⁻¹‖≤B，P̃ 的正阶 d-加权导数有统一 M_j 界。固定实标量与求导交换的 Mathlib 声明是 `iteratedFDeriv_const_smul_apply` 及其展开函数版本，见 `Mathlib.Analysis.Calculus.ContDiff.Operations` 671–678 行。逆缩放可写成 `Algebra.smul_def` 下的中心标量乘法，使用单位性与 `Ring.inverse_mul`；因 Δ>0，P̃⁻¹=Δ•P⁻¹。上述 on-samples 声明遂给 d^r‖D^r(P⁻¹)‖≤Δ⁻¹·slowInverseMajorant B M_j j。该常数可以随固定 j 改变；其递推不再含 Δ。这里 Δ 是标签上固定的损失尺度，不能用材料点值函数 Δ(x) 代替而忽略它的导数。

对物理公式，精细原符号假设 ‖D^kP‖≤C_k b^(1−k) 时，归一化输入为 C_k(d/Δ)(d/b)^(k−1)；粗 coframe 假设 ‖D^kP‖≤C_k b^(−k) 时，输入为 C_k[d/(bΔ)](d/b)^(k−1)。在预检支撑上实际证明所需无量纲比值一致有界后，对 1≤k≤j 取最大。原符号含实际 κ、材料应力框架和比较图数据；这些输入须由各自几何生产者交付。

**已有所有权和较强形式。** B10 评论 7446143666 及仓内 `CriticalEmbedding/NewBatch10/NormalizedInverseReuse.md`（树中 Git `26e2b6d28f96255f69cee32871bac12101538a95`）已经逐项列出 Δ 常数归一化；`InverseDerivativeScopeAudit.md`（树中 Git `5ca99275e0468d991edc38db8579408db94a0b07`）区分它与其他分母估计。主项目从未因这份交接被认定已完成本论文 Q03.01。原 #8 的 `CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md` 还列出更细的按有序分割长度 l 保留 Δ⁻¹(d/Δ)^l(d/b)^(s−l) 的路线：`JanetCartan.norm_iteratedFDeriv_matrix_inv_le` 与 `JanetCartan.CompositionBounds.norm_iteratedFDeriv_comp_le_partition_sum`。这两项此次从原 #8 已缓存蓝图核对，未在本环境重新构建 JanetCartan；它也不是本项目直接 Lake 依赖。#8 明确保留实际 symbol 的 determinant-to-inverse、载频求导、张量范数、guard 本地化及误差返回。

若后继只要求从所述真实输入推出一次未配对损失，现成的固定依赖已足够。按 l 的逐项显式表达需要额外分割信息，并非该目的所必需。实质工作仍是原 owner 在同一实际比较图与预检支撑上验证符号的零阶逆界和真正规模的正阶导数，而不是另造一个假设这些输入的公共包装。
