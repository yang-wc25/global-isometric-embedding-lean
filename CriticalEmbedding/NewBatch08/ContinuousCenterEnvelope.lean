import CriticalEmbedding.NewBatch08.PacketWeights
import GlobalEmbedding.Offline.MomentKernel
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# A normalized spatial-center integral

The density in TeX 2987–2992 uses the actual real dimension of the chart.
For a polynomial envelope stronger than that dimension, its normalized
integral is independent of the observer and the positive width. The same
additive Haar normalization occurs on both sides. These estimates concern
one spatial integral of a supplied field.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open GlobalEmbedding.Offline

namespace CriticalEmbedding.NewBatch08

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The center weight is integrable and its normalized mass is the
reference mass at unit width. The existing Haar scaling formula includes
the zero-dimensional case. -/
theorem packetWeight_normalized_center_integral
    (μ : Measure E) [μ.IsAddHaarMeasure] {d : ℝ} (hd : 0 < d)
    (x : E) (K : ℕ) (hK : Module.finrank ℝ E < K) :
    Integrable (fun p : E => (packetWeight d x p ^ K)⁻¹) μ ∧
      (d ^ Module.finrank ℝ E)⁻¹ *
        (∫ p : E, (packetWeight d x p ^ K)⁻¹ ∂μ) =
          ∫ y : E, ((1 + ‖y‖) ^ K)⁻¹ ∂μ := by
  let g : E → ℝ := fun y => ((1 + ‖y‖) ^ K)⁻¹
  have hg : Integrable g μ := by
    have hg' := integrable_one_add_norm (E := E) (μ := μ) (r := (K : ℝ))
      (by exact_mod_cast hK)
    apply hg'.congr
    exact ae_of_all μ fun p => by
      change (1 + ‖p‖) ^ (-(K : ℝ)) = ((1 + ‖p‖) ^ K)⁻¹
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hw (p : E) : (packetWeight d x p ^ K)⁻¹ = g (d⁻¹ • (p-x)) := by
    unfold packetWeight g
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd, norm_sub_rev x p,
      div_eq_mul_inv, mul_comm ‖p-x‖ d⁻¹]
  constructor
  · exact ((hg.comp_smul (R := d⁻¹) (inv_ne_zero hd.ne')).comp_sub_right x).congr
      (ae_of_all μ fun p => (hw p).symm)
  · rw [← integral_const_mul]
    calc
      _ = ∫ p : E, scaledMomentKernel d g (p-x) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ fun p => congrArg (fun t : ℝ => (d ^ Module.finrank ℝ E)⁻¹ * t) (hw p)
      _ = ∫ p : E, scaledMomentKernel d g p ∂μ := integral_sub_right_eq_self _ _
      _ = _ := scaledMomentKernel_integral μ g hd

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An actual measurable vector field dominated almost everywhere by the
spatial envelope is integrable and has the stated normalized Bochner
integral price, including for a noncanonical Haar normalization. -/
theorem normalized_center_integral_norm_le [CompleteSpace V]
    (μ : Measure E) [μ.IsAddHaarMeasure] {d : ℝ} (hd : 0 < d)
    (x : E) (K : ℕ) (hK : Module.finrank ℝ E < K)
    (F : E → V) (hF : AEStronglyMeasurable F μ) {B : ℝ}
    (hB : ∀ᵐ p ∂μ, packetWeight d x p ^ K * ‖F p‖ ≤ B) :
    Integrable F μ ∧
      (d ^ Module.finrank ℝ E)⁻¹ * ‖∫ p : E, F p ∂μ‖ ≤
        B * (∫ y : E, ((1 + ‖y‖) ^ K)⁻¹ ∂μ) := by
  obtain ⟨hw, hm⟩ := packetWeight_normalized_center_integral μ hd x K hK
  have hbound : ∀ᵐ p ∂μ, ‖F p‖ ≤ B * (packetWeight d x p ^ K)⁻¹ := by
    filter_upwards [hB] with p hp
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos (packetWeight_pos hd x p) K)).mpr ((mul_comm _ _).le.trans hp)
  have hg := hw.const_mul B
  refine ⟨hg.mono' hF hbound, ?_⟩
  calc
    _ ≤ (d ^ Module.finrank ℝ E)⁻¹ * (∫ p : E, B * (packetWeight d x p ^ K)⁻¹ ∂μ) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hg hbound) (by positivity)
    _ = B * ((d ^ Module.finrank ℝ E)⁻¹ * (∫ p : E, (packetWeight d x p ^ K)⁻¹ ∂μ)) := by
      rw [integral_const_mul]
      ring
    _ = _ := by rw [hm]

#print axioms packetWeight_normalized_center_integral
#print axioms normalized_center_integral_norm_le

end CriticalEmbedding.NewBatch08
