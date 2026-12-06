# 原出现位置乘积经过净标签合并后的实际导数

## 冻结前的数学与 Mathlib 查验

原文 2832–2844 行把共轭记成负标签，把每个乘法树节点记成整数向量相加。最多四叶。2853–2863 行的尺度取自存活标签。3120–3135 行指出湮灭的标签会连同其 chirp 一起消失，原叶仍可限制外部包络的支撑。本项只处理有限乘积中的实际标量载频。真实树的幅度、支撑、相位的共同图域和 Hermitian 核不在这个等式中。

令 p : Occ →₀ ℤ，label : Occ → ι，m = p.mapDomain label。每个标签有一份同一函数 φ_l 和一份 wavelength(l)。出现位置 o 的函数必须正好由 label(o) 取这份数据；任意两份取值或导数相近的相位不能替代。组合 φ_l 可以本来就是图变换后的实际函数，不可舍去过渡函数 Hessian。没有假设 label 单射。对净支持外的标签，不请求 Cᵏ⁺¹、其 jet 界或 w ≤ wavelength(l)。指数载频每处非零。Lean 实数除法全定义；若某净抵消标签的 wavelength 取 0，Lean 的该相位求值仍有定义，而原文哨点的物理波长均为正。

## 细依赖图

1. **原产品等于净产品，在整个 E 上成立。** 对每个 y，记 t_l(y) = exp(I ↑(φ_l(y) / wavelength(l)))。取 h(l,n)=t_l(y)^n。固定库 Data/Finsupp/Basic.lean 409–412 的 Finsupp.prod_mapDomain_index 只需 h(l,0)=1 与 h(l,n₁+n₂)=h(l,n₁)h(l,n₂)。前者来自 zpow_zero，后者来自 Algebra/GroupWithZero/Basic.lean 507 的 zpow_add₀ (Complex.exp_ne_zero _) n₁ n₂；不能对任意可为零的复基底使用这个指数加法。此 API 的结论从净积指向原积，反向使用即得所需。Algebra/BigOperators/Finsupp/Basic.lean 48 的 Finsupp.prod 正是对 support 的字面积。对 y 作函数外延，所得等式足以在两次求导和倒数内改写。
2. **净整数权重的一范数收缩。** 取实数 σ_l，若 0 ≤ (m l : ℝ) 取 1，否则取 −1。形式 h(l,n)=σ_l (n : ℝ) 对整数 n 的零及加法分别保零、保加。固定库 Data/Finsupp/Basic.lean 408–422 的 Finsupp.sum_mapDomain_index 是上述乘法声明的 to_additive 版本，给出等式 ∑_l σ_l (m l : ℝ) = ∑_o σ_label(o) (p o : ℝ)，两边各用真实 support。由 abs_of_nonneg 或 abs_of_neg，左边就是 ∑_l |m l|。右边的每一项用 le_abs_self 或 neg_le_abs ≤ |p o|，Finset.sum_le_sum 推出 ∑_l |m l| ≤ ∑_o |p o| ≤ 4。这是每个纤维上整数三角不等式的符号形式。即使纤维非空而其净重数为零，也不要求该标签在净支持内。可选的逐纤维证明用 Finsupp.mapDomain_apply、Finset.abs_sum_le_sum_abs 和 Finset.sum_comm，但多两次支持比较。
3. **净积到同一指数。** 固定第一步中的输入与 m，使用 Complex.exp_int_mul、Complex.exp_sum、Complex.ofReal_sum 与有限和乘法分配律，可将净积作为整个函数写为 N02 producer 的具体指数 a(y)。这个恒等式是纯代数，对任何 φ_l 成立。
4. **调用真实 N02 及四叶界。** 由步骤 1、3 的全函数等式，|Dᵏ(y ↦ (−I)w a(y)⁻¹ D a(y))(x)| 的原积可整体改写为 N02 的 a。只有 m.support 上的 φ_l 才送入 N02 的 ContDiffAt ℝ (k+1) 与同一点 (k+1) 阶 jet 假设。由 0<w≤w_l 得 0< w_l、w/w_l≤1。逐项以 |m_l|H 控制，提取 H，步骤 2 与 H≥0 给 4H。
5. **空与完全抵消。** 若 m=0 且 p≠0，步骤 1 仍给原乘积恒为 1；其归一化导数所有阶均为零，k=0 亦成立，所有净支持假设真空。给定实数 H 时保留 0≤H。这保证完全抵消的产品也有 4H 上界。

此文为实现前的源代码审查和推导说明，不含 Lean 证明体，未执行原生构建。另一路 N02 的首轮输入和候选文件均保持各自既有内容。
