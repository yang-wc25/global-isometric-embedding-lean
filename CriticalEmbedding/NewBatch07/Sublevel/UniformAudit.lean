import CriticalEmbedding.NewBatch07.Sublevel.UniformAnalyticSublevel
import CriticalEmbedding.NewBatch07.Sublevel.Sublevel

/-! A compact family of quadratics whose two real roots coalesce at the
included parameter zero. The compact-family theorem and the direct curvature
bound are checked independently on the same functions. -/

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch07.Sublevel

/-- The angular curvature is two for every parameter, even at the double root. -/
theorem shifted_square_curvature (p x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ => y ^ 2 - p) x = 2 := by
  have hsq : ContDiffAt ℝ 2 (fun y : ℝ => y ^ 2) x := (contDiff_id.pow 2).contDiffAt
  have hconst : ContDiffAt ℝ 2 (fun _ : ℝ => p) x := contDiff_const.contDiffAt
  rw [iteratedDeriv_fun_sub hsq hconst, iteratedDeriv_pow, iteratedDeriv_const]
  norm_num [Nat.descFactorial]

/-- The outer compact-family theorem supplies one set of constants both for
positive parameters (two roots) and for parameter zero (a double root). -/
theorem uniform_sublevel_for_coalescing_roots :
    ∃ (C ε : ℝ) (A : ℕ), 0 < C ∧ 0 < ε ∧ 0 < A ∧
      ∀ p ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 < t → t < ε →
        volume {x ∈ Icc (-1 : ℝ) 1 | |x ^ 2 - p| ≤ t} ≤
          ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  apply exists_uniform_analytic_sublevel_bound_of_open_host (f := fun z : ℝ × ℝ => z.2 ^ 2 - z.1)
    (U := univ) volume isCompact_Icc isCompact_Icc isOpen_univ (subset_univ _)
  · fun_prop
  · intro p _ x _
    exact (analyticAt_id.pow 2).sub analyticAt_const
  · intro p _ x _ hzero
    have heq : (fun y : ℝ => y ^ 2 - p) =ᶠ[𝓝 x] (fun _ => 0) := hzero
    have h := (heq.iteratedDeriv 2).eq_of_nhds
    rw [shifted_square_curvature, iteratedDeriv_const] at h
    norm_num at h

/-- Directly using order two gives the explicit exponent one half on the
entire parameter line, including at zero. -/
theorem shifted_square_half_power_sublevel (p : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    volume {x ∈ Icc (-1 : ℝ) 1 | |x ^ 2 - p| ≤ t} ≤
      ENNReal.ofReal (sublevelConstant 2 2 * t ^ ((2 : ℝ)⁻¹)) := by
  apply volume_intervalSublevel_le_constant_mul_rpow
    (f := fun y : ℝ => y ^ 2 - p) (lo := -1) (hi := 1)
    (a := 2) (by decide) (c := 2) (by norm_num) ht
  · intro x _
    exact ((contDiff_id.pow 2).sub contDiff_const).contDiffAt
  · intro x _
    rw [shifted_square_curvature]
    norm_num

end CriticalEmbedding.NewBatch07.Sublevel
