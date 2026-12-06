# 在共同缓冲区上传递载频的真实导数

固定 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 已经提供这里需要的全部局部等式接口。设 E 是一个固定的实赋范观察模型，x∈E，a、b 都已经写成这个模型上的复标量代表 `E → ℂ`。只要 `h : a =ᶠ[𝓝 x] b`，对每个自然数 k 都有下面的**多线性映射等式**。取范数即传递 N02 和 J6c 的实数上界。

\[
 D^k\!\left[y\mapsto(-i\,w\,a(y)^{-1})\,Da(y)\right](x)
 =D^k\!\left[y\mapsto(-i\,w\,b(y)^{-1})\,Db(y)\right](x).
\]

这里 D 是以 ℝ 为标量的 Fréchet 导数，方括号内的场取值于 `E →L[ℝ] ℂ`，复系数按点作用于该映射。

| 可直接调用的声明 | 输入与所得局部结论 |
| --- | --- |
| `IsOpen.mem_nhds`，`Mathlib/Topology/Neighborhoods.lean` 第 92 行；`Set.EqOn.eventuallyEq_of_mem`，`Mathlib/Order/Filter/Basic.lean` 第 1378 行 | 若 `e : Set.EqOn a b U`、`hU : IsOpen U`、`hx : x ∈ U`，则 `e.eventuallyEq_of_mem (hU.mem_nhds hx)` 给 `h`。一般 U 只需满足 `U ∈ 𝓝 x`。 |
| `Filter.EventuallyEq.fderiv`，`Mathlib/Analysis/Calculus/FDeriv/Congr.lean` 第 261 行 | `h.fderiv (𝕜 := ℝ)` 给 `fderiv ℝ a =ᶠ[𝓝 x] fderiv ℝ b`。同文件第 258 行的 `fderiv_eq` 只输出 x 处等式；后续要继续求导时使用第 261 行。 |
| `Filter.EventuallyEq.comp₂`，`Mathlib/Order/Filter/Basic.lean` 第 1032 行 | 取二元函数 `(z : ℂ, L : E →L[ℝ] ℂ) ↦ (-Complex.I * (w : ℂ) * z⁻¹) • L`。对 `h` 及上一步的导数场邻域等式使用 `comp₂`，直接得到两个实际归一化余切场的邻域等式 `hκ`。也可以对 `h` 用 `fun_comp` 传递系数，再用 `EventuallyEq.smul`（第 1064 行）与导数场合并。 |
| `Filter.EventuallyEq.iteratedFDeriv`，`Mathlib/Analysis/Calculus/ContDiff/FTaylorSeries.lean` 第 886 行；`Filter.EventuallyEq.eq_of_nhds`，`Mathlib/Topology/Neighborhoods.lean` 第 155 行 | `(hκ.iteratedFDeriv ℝ k).eq_of_nhds` 给所显示的完整等式，包括 k=0。上述局部性声明对 Lean 的全定义导数成立，`comp₂` 只传递函数值相等，也对全定义的复逆适用。这一步无需对 a 或 b 添加非零、光滑或一致导数界。原 N02 对存活相位的正则性仍用于生产可传递的估计。 |

## 实际图表和有限乘积

先把两条图路径都读为**同一观察变量上的标量函数**。若已知的标量等式位于另一张图，在 `χ` 趋向对应材料点时，`Filter.EventuallyEq.comp_tendsto`（`Mathlib/Order/Filter/Tendsto.lean` 第 294 行）可把标量的局部等式沿同一 `χ` 拉回。在同一观察坐标内形成两个余切场之后，上表的等式直接比较它们。若要把一个图中的余切场直接换算为另一图的读数，还须复合真实 `Dχ`；其高阶导数仍保留 `D²χ` 等换图项。

对 `p.support` 中的每个原始出现，需要确认其原标量与该标签的约定代表在 x 的某一邻域一致。每次出现可以有自己的邻域。第 1028 行的 `Filter.EventuallyEq.fun_comp` 能把这种局部等式传给该出现的固定整数次幂。对有限个出现使用 `eventuallyEq_prod`（`Mathlib/Topology/Algebra/Monoid.lean` 第 984 行）即得到实际原乘积和 J6c 字面乘积的邻域等式。该接口使用 `Filter.eventually_all_finset`（`Mathlib/Order/Filter/Finite.lean` 第 258 行）将有限个条件汇集，也可以显式取包含 x 的所有观察缓冲区的有限交。某标签虽在净支撑中消失，仍须在上一步识别这些原始出现的完整相位，包括其 chirp；已识别后精确消去，对这些出现无需另作微分正则性假设。

论文 2801–2807、2853–2856、2896–2908、2931–2944、3132–3136 要求已确定的各母图在更大的缓冲域上延拓。对任意待验证支撑点 x 在该域取邻域等式，才能传递全 Fréchet 导数。仅给出两个函数在某个集合 S 上的 `EqOn`，一般只得到相对于 S 的等式。以薄比较集合 S={0} 作一个独立的逻辑检验：在实数线上取 a(y)=1、b(y)=exp(iy)、w=1。二者在 S 上相同，零点的归一化余切场分别是零和实数的复嵌入。这个单点只用作比较集合；两个单位载频都在整条实数线上非零，此例也未指定任何强迫或其支撑。论文实际给的是观察缓冲上的等式。若 x 位于 S 内部，则 `mem_interior_iff_mem_nhds`（`Topology/Neighborhoods.lean` 第 78 行）已经给出足够的全邻域。实际几何仍负责每个相关 x 的缓冲和图路径识别。此说明没有增加公共定理。
