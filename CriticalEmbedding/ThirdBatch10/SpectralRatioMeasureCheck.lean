import CriticalEmbedding.ThirdBatch10.SubmersionSlicing
import CriticalEmbedding.NewBatch06.SpectralRatio

open MeasureTheory Set
open scoped ENNReal

namespace CriticalEmbedding.ThirdBatch10

theorem map_spectralRatio_restrict_prod_Icc_le {Y : Type*} [MeasurableSpace Y] (μ : MeasureTheory.Measure Y)
    {B : Set Y} (hB : MeasurableSet B) {lo hi α U : ℝ}
    (hα : 0 < α) (hU : 0 ≤ U) (u : Y × ℝ → ℝ) (hu : Measurable u)
    (hbound : ∀ y ∈ B, ∀ t ∈ Set.Icc lo hi, |u (y, t)| ≤ U)
    (hfloor : ∀ y ∈ B, ∀ t ∈ Set.Icc lo hi,
      α ≤ |deriv (fun s : ℝ => u (y, s)) t|) :
    MeasureTheory.Measure.map
        (fun z : Y × ℝ => CriticalEmbedding.NewBatch06.spectralRatio (u z) 4)
        ((μ.prod MeasureTheory.volume).restrict (B ×ˢ Set.Icc lo hi)) ≤
      (μ B * (ENNReal.ofReal (α / (1 + U) ^ 3))⁻¹) • MeasureTheory.volume
 := by
  let s (v : ℝ) := Real.sqrt (v ^ 2 + 4)
  let β (v : ℝ) := (v + s v) / 2
  have hs (v : ℝ) : 0 < s v := Real.sqrt_pos.mpr (by positivity)
  have hfour : Real.sqrt 4 = 2 := by
    calc
      Real.sqrt 4 = Real.sqrt ((2 : ℝ) ^ 2) := by norm_num
      _ = 2 := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
  have heq : (fun v : ℝ => CriticalEmbedding.NewBatch06.spectralRatio v 4) =
      fun v => β v ^ 2 := by
    funext v
    simpa only [β, s, hfour] using
      (CriticalEmbedding.NewBatch06.spectralRatio_eq_square (a := v) (by norm_num : (0 : ℝ) < 4))
  have hder (v : ℝ) : HasDerivAt (fun t : ℝ => CriticalEmbedding.NewBatch06.spectralRatio t 4)
      (2 * β v ^ 2 / s v) v := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * v) v := by
      simpa using ((hasDerivAt_id v).fun_pow 2).add_const 4
    have hrad : HasDerivAt s ((2 * v) / (2 * s v)) v :=
      hsq.sqrt (show v ^ 2 + 4 ≠ 0 by positivity)
    have hb : HasDerivAt β ((1 + (2 * v) / (2 * s v)) / 2) v :=
      ((hasDerivAt_id v).add hrad).div_const 2
    rw [heq]
    apply (hb.fun_pow 2).congr_deriv
    change (2 : ℝ) * β v ^ 1 * ((1 + (2 * v) / (2 * s v)) / 2) = 2 * β v ^ 2 / s v
    dsimp only [β]
    field_simp [(hs v).ne']
    ring
  have hU₁ : 0 < 1 + U := by linarith
  have hlower (v : ℝ) (hv : |v| ≤ U) : 1 / (1 + U) ^ 3 ≤ 2 * β v ^ 2 / s v := by
    have hgap : |v| < s v := CriticalEmbedding.NewBatch06.spectral_gap (by norm_num : (0 : ℝ) < 4)
    have hβpos : 0 < β v := by
      change 0 < (v + s v) / 2
      linarith [(neg_le_abs v).trans_lt hgap]
    have hradCap : s v ≤ |v| + 2 := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith [sq_abs v, abs_nonneg v]
    have hdenCap : s v - v ≤ 2 * (1 + U) := by linarith [(neg_le_abs v).trans hv]
    have hsCap : s v ≤ 2 * (1 + U) := by linarith
    have hprod : β v * (s v - v) = 2 := by
      have hsq : s v ^ 2 = v ^ 2 + 4 := Real.sq_sqrt (by positivity)
      dsimp only [β]
      nlinarith
    have hbLower : 1 / (1 + U) ≤ β v := by
      apply (div_le_iff₀ hU₁).mpr
      have hmul := mul_le_mul_of_nonneg_left hdenCap hβpos.le
      nlinarith
    calc
      1 / (1 + U) ^ 3 = 2 * (1 / (1 + U)) ^ 2 / (2 * (1 + U)) := by
        field_simp [hU₁.ne']
      _ ≤ 2 * (1 / (1 + U)) ^ 2 / s v := div_le_div_of_nonneg_left (by positivity) (hs v) hsCap
      _ ≤ 2 * β v ^ 2 / s v := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbLower 2) (by norm_num))
          (hs v).le
  have hcont : Continuous (fun v : ℝ => CriticalEmbedding.NewBatch06.spectralRatio v 4) :=
    continuous_iff_continuousAt.mpr fun v => (hder v).continuousAt
  have hc : 0 < α / (1 + U) ^ 3 := div_pos hα (pow_pos hU₁ _)
  apply map_restrict_prod_Icc_le_of_abs_deriv_ge μ hB hc (hcont.measurable.comp hu)
  intro y hy t ht
  let v (z : ℝ) := u (y, z)
  have hvfloor : α ≤ |deriv v t| := hfloor y hy t ht
  have hvdiff : DifferentiableAt ℝ v t := differentiableAt_of_deriv_ne_zero fun he => by
    rw [he, abs_zero] at hvfloor
    exact (not_le_of_gt hα) hvfloor
  have hr := hlower (v t) (hbound y hy t ht)
  have hratio : 0 ≤ 2 * β (v t) ^ 2 / s (v t) := (by positivity : 0 ≤ 1 / (1 + U) ^ 3).trans hr
  change α / (1 + U) ^ 3 ≤ |deriv ((fun q : ℝ => CriticalEmbedding.NewBatch06.spectralRatio q 4) ∘ v) t|
  rw [((hder (v t)).comp t hvdiff.hasDerivAt).deriv, abs_mul, abs_of_nonneg hratio]
  calc
    α / (1 + U) ^ 3 = (1 / (1 + U) ^ 3) * α := by ring
    _ ≤ _ := mul_le_mul hr hvfloor hα.le hratio

end CriticalEmbedding.ThirdBatch10
