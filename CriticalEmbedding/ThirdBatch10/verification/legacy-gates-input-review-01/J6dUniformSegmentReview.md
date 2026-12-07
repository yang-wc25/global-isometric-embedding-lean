# J6d 闭线段的一致常数

匿名检查 `CriticalEmbedding/ThirdBatch10/IntegerCarrierSegmentCheck.lean` 为 3169 B，Git `f7652399472e924c84a3d0a1b29df3a43cdac85f`，SHA-256 `1f095066b0c04ef002a5e60b168f7bbc3b4e949796c91fc5721c820a93608779`。离线前从该源实读，离线后依据原字重建并复算同一身份。以下 Lean 围栏内的冻结头含末 LF，共 957 B，Git `3d192345da4d8c007f3cb8593d4a6af44b017d72`，SHA-256 `f041068565f194c9545458ba96c45842400b392cd2a71bfdd7fef68769c6fda9`。

```lean
import CriticalEmbedding.ThirdBatch10.IntegerCarrierJets

open scoped BigOperators

namespace CriticalEmbedding.ThirdBatch10

example {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ι →₀ ℤ) (φ : ι → E → ℝ) (wavelength : ι → ℝ)
    {w H : ℝ} (hw : 0 < w) (hH : 0 ≤ H)
    (hfast : ∀ l ∈ m.support, w ≤ wavelength l)
    (hm : (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4) (x y : E)
    (hφ : ∀ z ∈ segment ℝ x y, ∀ l ∈ m.support, ContDiffAt ℝ 2 (φ l) z)
    (hjet : ∀ z ∈ segment ℝ x y, ∀ l ∈ m.support,
      ‖iteratedFDeriv ℝ 2 (φ l) z‖ ≤ H) :
    let a : E → ℂ := fun z => Complex.exp (Complex.I *
      ((∑ l ∈ m.support, (m l : ℝ) * φ l z / wavelength l : ℝ) : ℂ))
    let κ : E → (E →L[ℝ] ℂ) := fun z =>
      (-Complex.I * (w : ℂ) * (a z)⁻¹) • fderiv ℝ a z
    ‖κ y - κ x‖ ≤ (4 * H) * dist y x

end CriticalEmbedding.ThirdBatch10
```

**同一个场和同一个上界。** 在选择线段点 z 之前，头已固定 m、φ、wavelength、w、H、x、y 以及实际函数 a、κ。第 40 行以 k=1 调用 `CriticalEmbedding.ThirdBatch10.normalized_carrier_fderiv_and_jet_bound` 的第二个结论。该生产者在固定项目提交 `4aeafd154522337ffeb11e53c3cb278ccea04c49` 的 `CriticalEmbedding/ThirdBatch10/IntegerCarrierJets.lean:39–54`，源 Git `a37c7b0978e710ce6af9c4ce8e98c7d459ec9cb0`。逐 z 代入的是同一组参数。固定 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 的 `Mathlib/Analysis/Calculus/ContDiff/FTaylorSeries.lean:944–947` 把一阶迭代导数范数等同于真实 fderiv 范数。

对每个存活标签有 0<w≤wavelength l，于是 0<w/wavelength l≤1。第 45–55 行在每个 z 得到
`‖Dκ(z)‖ ≤ ∑ |m_l|(w/wavelength_l)‖D²φ_l(z)‖ ≤ H ∑ |m_l| ≤ 4H`。
最右不等式用原头的 H≥0。此处 D² 代表原头中的二阶 iteratedFDeriv。没有逐 z 选择 H，没有从点态界再取上确界。

**可微性和端点。** 第 24–38 行独立证明每个线段点的环境可微性。有限和、实嵌入、复指数给 a 的二阶 ContDiffAt；exp 非零保证取逆可微，`ContDiffAt.fderiv_right` 给 fderiv a 的一阶正则性，标量乘法给 κ 的可微性。第 56–58 行用固定 Mathlib `Mathlib/Analysis/Calculus/MeanValue.lean:500–504` 的 `Convex.norm_image_sub_le_of_norm_fderiv_le`。它要求对同一凸集的每个点给出上述可微性和同一个导数上界 C。取 C=4H，代入左右端点的 `left_mem_segment`、`right_mem_segment`，最后由 `dist_eq_norm` 得到原式。

当 x=y 时，两端增量和距离均为 0。E 可为零维实赋范空间。m.support 为空时加和为零，a 恒等于 1，κ 恒等于 0，关于该支撑的相位条件均真空。H=0 也在范围内。生产者内部用到 k+1 非零仅是自然阶数事实。此审查不要求维数非零、标签存在或支撑外的波长为正。上述为固定源码数学审查，本票没有运行 Lean，未产生 J6d 的 elaboration、严格警告或公理结果。
