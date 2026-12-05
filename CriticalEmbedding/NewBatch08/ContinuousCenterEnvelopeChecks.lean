import CriticalEmbedding.NewBatch08.ContinuousCenterEnvelope
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The real Haar mass in dimension zero and a nonzero translated profile in dimension one. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch08

open MeasureTheory

private abbrev ZeroChart := EuclideanSpace ℝ (Fin 0)

example (μ : Measure ZeroChart) [μ.IsAddHaarMeasure] (x : ZeroChart) :
    Integrable (fun p : ZeroChart ↦ (packetWeight 3 x p ^ 1)⁻¹) μ ∧
      (∫ p : ZeroChart, (packetWeight 3 x p ^ 1)⁻¹ ∂μ) = μ.real Set.univ := by
  have hdim : Module.finrank ℝ ZeroChart = 0 := finrank_euclideanSpace_fin
  obtain ⟨hw, hm⟩ := packetWeight_normalized_center_integral μ
    (d := 3) (by norm_num) x 1 (by omega)
  have hz (y : ZeroChart) : y = 0 := by
    ext i
    exact Fin.elim0 i
  have hone (y : ZeroChart) : ((1 + ‖y‖) ^ 1)⁻¹ = 1 := by rw [hz y]; norm_num
  exact ⟨hw, by simpa only [hdim, pow_zero, inv_one, one_mul, hone, integral_const,
    smul_eq_mul, mul_one] using hm⟩

example (μ : Measure ℝ) [μ.IsAddHaarMeasure] (x : ℝ) {d : ℝ} (hd : 0 < d) :
    let F := fun p : ℝ ↦ 3 * (packetWeight d x p ^ 2)⁻¹
    F x = 3 ∧ Integrable F μ ∧
      d⁻¹ * (∫ p : ℝ, F p ∂μ) = 3 * (∫ y : ℝ, ((1 + ‖y‖) ^ 2)⁻¹ ∂μ) ∧
      d⁻¹ * ‖∫ p : ℝ, F p ∂μ‖ ≤ 3 * (∫ y : ℝ, ((1 + ‖y‖) ^ 2)⁻¹ ∂μ) := by
  intro F
  have hdim : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  obtain ⟨hw, hm⟩ := packetWeight_normalized_center_integral μ hd x 2 (by omega)
  have hb : ∀ᵐ p ∂μ, packetWeight d x p ^ 2 * ‖F p‖ ≤ 3 := by
    apply ae_of_all
    intro p
    have hp := packetWeight_pos hd x p
    have hF : 0 ≤ F p := by dsimp [F]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hF]
    dsimp [F]
    rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 2 hp.ne'), mul_one]
  obtain ⟨hf, hnorm⟩ := normalized_center_integral_norm_le μ hd x 2 (by omega)
    F (hw.const_mul 3).aestronglyMeasurable hb
  rw [hdim, pow_one] at hm hnorm
  refine ⟨by simp [F, packetWeight], hf, ?_, hnorm⟩
  change d⁻¹ * (∫ p : ℝ, 3 * (packetWeight d x p ^ 2)⁻¹ ∂μ) = _
  rw [integral_const_mul, ← hm]
  ring

#check @packetWeight_normalized_center_integral
#check @normalized_center_integral_norm_le
#print axioms packetWeight_normalized_center_integral
#print axioms normalized_center_integral_norm_le

end CriticalEmbedding.NewBatch08
