import CriticalEmbedding.ThirdBatch10.SubmersionSlicing
import CriticalEmbedding.NewBatch07.Sublevel.InverseChartMeasure

#check CriticalEmbedding.ThirdBatch10.map_restrict_prod_Icc_le_of_abs_deriv_ge
#print axioms CriticalEmbedding.ThirdBatch10.map_restrict_prod_Icc_le_of_abs_deriv_ge

open MeasureTheory Set
open scoped ENNReal NNReal

theorem CriticalEmbedding.ThirdBatch10.map_affine_restrict_prod_withDensity_le {d : ℕ}
    {B : Set (Fin d → ℝ)} (hB : MeasurableSet B) {lo hi : ℝ}
    (b : Fin d → ℝ) (s : ℝ) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (f : (Fin d → ℝ) × ℝ → ℝ) (hf : Measurable f)
    (hfloor : ∀ y ∈ B, ∀ t ∈ Icc lo hi,
      c ≤ |deriv (fun u : ℝ => f (b + δ • y, u)) (s + δ * t)|)
    (w : (Fin d → ℝ) × ℝ → ℝ≥0∞) (D : ℝ≥0)
    (hw : ∀ᵐ p ∂((volume.prod volume).restrict (B ×ˢ Icc lo hi)),
      w p ≤ (D : ℝ≥0∞)) :
    Measure.map (fun p : (Fin d → ℝ) × ℝ =>
      f (b + δ • p.1, s + δ * p.2))
      (((volume.prod volume).restrict (B ×ˢ Icc lo hi)).withDensity w) ≤
      ((D : ℝ≥0∞) * (volume B * (ENNReal.ofReal (δ * c))⁻¹)) • volume
 := by
  let A (p : (Fin d → ℝ) × ℝ) : (Fin d → ℝ) × ℝ :=
    (b + δ • p.1, s + δ * p.2)
  have hA : Continuous A := by
    dsimp [A]
    fun_prop
  have hmeas : Measurable (f ∘ A) := hf.comp hA.measurable
  have hscaled (y : Fin d → ℝ) (hy : y ∈ B) (t : ℝ) (ht : t ∈ Icc lo hi) :
      δ * c ≤ |deriv (fun u : ℝ => (f ∘ A) (y, u)) t| := by
    let g (u : ℝ) := f (b + δ • y, u)
    have hgc : c ≤ |deriv g (s + δ * t)| := hfloor y hy t ht
    have hg : DifferentiableAt ℝ g (s + δ * t) :=
      differentiableAt_of_deriv_ne_zero (abs_pos.mp (lt_of_lt_of_le hc hgc))
    have ha : HasDerivAt (fun u : ℝ => s + δ * u) δ t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).const_mul δ).const_add s)
    change δ * c ≤ |deriv (g ∘ fun u : ℝ => s + δ * u) t|
    rw [(hg.hasDerivAt.comp t ha).deriv, abs_mul, abs_of_pos hδ, mul_comm δ c]
    exact mul_le_mul_of_nonneg_right hgc hδ.le
  exact CriticalEmbedding.NewBatch07.Sublevel.map_withDensity_le_of_map_le_smul
    ((volume.prod volume).restrict (B ×ˢ Icc lo hi)) volume (f ∘ A)
    hmeas.aemeasurable w D hw
    (CriticalEmbedding.ThirdBatch10.map_restrict_prod_Icc_le_of_abs_deriv_ge
      volume hB (mul_pos hδ hc) hmeas hscaled)
