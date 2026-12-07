import CriticalEmbedding.ThirdBatch10.IntegerCarrierJets

open scoped BigOperators

namespace CriticalEmbedding.ThirdBatch10

theorem normalized_integer_carrier_segment_bound {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
 := by
  classical
  intro a κ
  let u (t : E) : ℝ := ∑ l ∈ m.support, (m l : ℝ) * φ l t / wavelength l
  have hdiff (z : E) (hz : z ∈ segment ℝ x y) : DifferentiableAt ℝ κ z := by
    have hu : ContDiffAt ℝ 2 u z := by
      apply ContDiffAt.sum
      intro l hl
      exact (contDiffAt_const.mul (hφ z hz l hl)).div_const (wavelength l)
    have hcomplex : ContDiffAt ℝ 2 (fun t => (u t : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z hu
    have ha : ContDiffAt ℝ 2 a z := (contDiffAt_const.mul hcomplex).cexp
    have hnz : a z ≠ 0 := Complex.exp_ne_zero _
    have hgrad : DifferentiableAt ℝ (fderiv ℝ a) z :=
      (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
    have hcoef : DifferentiableAt ℝ (fun t => (-Complex.I * (w : ℂ)) * (a t)⁻¹) z :=
      ((ha.differentiableAt (by norm_num)).inv hnz).const_mul _
    change DifferentiableAt ℝ (fun t => (-Complex.I * (w : ℂ) * (a t)⁻¹) • fderiv ℝ a t) z
    simpa only [Pi.smul_def'] using hcoef.smul hgrad
  have hbound (z : E) (hz : z ∈ segment ℝ x y) : ‖fderiv ℝ κ z‖ ≤ 4 * H := by
    have hN := (normalized_carrier_fderiv_and_jet_bound m φ wavelength hw hfast 1 z (hφ z hz)).2
    change ‖iteratedFDeriv ℝ 1 κ z‖ ≤ ∑ l ∈ m.support, |(m l : ℝ)| * (w / wavelength l) *
      ‖iteratedFDeriv ℝ 2 (φ l) z‖ at hN
    rw [norm_iteratedFDeriv_one] at hN
    apply hN.trans
    calc
      ∑ l ∈ m.support, |(m l : ℝ)| * (w / wavelength l) * ‖iteratedFDeriv ℝ 2 (φ l) z‖
          ≤ ∑ l ∈ m.support, |(m l : ℝ)| * H := by
        apply Finset.sum_le_sum
        intro l hl
        have hratio : w / wavelength l ≤ 1 :=
          (div_le_one₀ (hw.trans_le (hfast l hl))).2 (hfast l hl)
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hratio) (hjet z hz l hl)
          (norm_nonneg _) (abs_nonneg _)
      _ = (∑ l ∈ m.support, |(m l : ℝ)|) * H := (Finset.sum_mul ..).symm
      _ ≤ 4 * H := mul_le_mul_of_nonneg_right hm hH
  simpa only [dist_eq_norm] using
    (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_fderiv_le
      hdiff hbound (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

end CriticalEmbedding.ThirdBatch10
