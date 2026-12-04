import GlobalEmbedding.Paper.FrameProjectionGap
import NormalPolar.ExplicitGapOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
TeX 2228–2241: a uniform zero-order part of the actual normal-frame
difference quotient. The constant depends on a prescribed first-jet lower
bound, and is independent of the later positive scale mu. Every normal
space and polar below is computed from the displayed actual linear map.
The spatial derivative of this quotient remains a separate obligation.
-/

noncomputable section

namespace CriticalEmbedding.Installation.PolarGap

open GlobalEmbedding.Paper GlobalEmbedding.NormalPolar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

abbrev firstJetNormal (A : E →L[ℝ] F) : Submodule ℝ F :=
  (LinearMap.range A.toLinearMap)ᗮ

/-- A prescribed first-jet floor survives the actual additive perturbation. -/
theorem perturbed_frame_lower (A D : E →L[ℝ] F) (a μ : ℝ)
    (hμ : 0 ≤ μ) (hA : ∀ v, a * ‖v‖ ≤ ‖A v‖)
    (hsmall : μ * ‖D‖ ≤ a / 2) :
    ∀ v, (a / 2) * ‖v‖ ≤ ‖(A + μ • D) v‖ := by
  intro v
  have hDv : ‖μ • D v‖ ≤ (a / 2) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]
    calc
      μ * ‖D v‖ ≤ μ * (‖D‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (D.le_opNorm v) hμ
      _ = (μ * ‖D‖) * ‖v‖ := by ring
      _ ≤ (a / 2) * ‖v‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg v)
  have htri : ‖A v‖ ≤ ‖(A + μ • D) v‖ + ‖μ • D v‖ := by
    simpa only [add_apply, smul_apply,
      add_sub_cancel_right] using norm_sub_le ((A + μ • D) v) (μ • D v)
  nlinarith [hA v]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Normal projections of the two actual frames have a gap linear in mu. -/
theorem normal_projection_gap (A D : E →L[ℝ] F) (a μ : ℝ)
    (ha : 0 < a) (hμ : 0 ≤ μ) (hA : ∀ v, a * ‖v‖ ≤ ‖A v‖)
    (hsmall : μ * ‖D‖ ≤ a / 2) :
    ‖(firstJetNormal (A + μ • D)).starProjection -
      (firstJetNormal A).starProjection‖ ≤ (μ * ‖D‖) * (3 / a) := by
  have hB := perturbed_frame_lower A D a μ hμ hA hsmall
  have h := frame_normal_projection_gap A (A + μ • D) a (a / 2) ha
    (by positivity) hA hB
  have hd : ‖A - (A + μ • D)‖ = μ * ‖D‖ := by
    rw [show A - (A + μ • D) = -(μ • D) by abel, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]
  have hi : 1 / a + 1 / (a / 2) = 3 / a := by
    field_simp
    ring
  simpa only [firstJetNormal, hd, hi] using h

/-- Swapping the two actual polar endpoints gives the old-to-new direction.
The extra projection difference is explicitly paid. -/
theorem forward_polar_gap (K L : Submodule ℝ F)
    (hgap : ‖L.starProjection - K.starProjection‖ ≤ (1 / 2 : ℝ)) :
    ‖actualPolarOperator L.starProjection K.starProjection - K.starProjection‖ ≤
      (7 / 3 : ℝ) * ‖L.starProjection - K.starProjection‖ := by
  have h := norm_actualPolarOperator_sub_projection_le_explicit L K (1 / 2 : ℝ)
    (by norm_num) hgap
  norm_num at h
  have hsq := mul_le_mul_of_nonneg_right hgap
    (norm_nonneg (L.starProjection - K.starProjection))
  have htri :
      ‖actualPolarOperator L.starProjection K.starProjection - K.starProjection‖ ≤
        ‖actualPolarOperator L.starProjection K.starProjection - L.starProjection‖ +
          ‖L.starProjection - K.starProjection‖ := by
    calc
      _ = ‖(actualPolarOperator L.starProjection K.starProjection - L.starProjection) +
          (L.starProjection - K.starProjection)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  nlinarith

/-- The same genuine old-to-new normal isometry has a divided difference
bounded independently of mu. No lower bound on mu is introduced. -/
theorem exists_normal_transport_divided_bound
    (A D : E →L[ℝ] F) (a μ : ℝ) (ha : 0 < a)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hA : ∀ v, a * ‖v‖ ≤ ‖A v‖)
    (hD : ‖D‖ ≤ a / 6) :
    ∃ e : firstJetNormal A ≃ₗᵢ[ℝ] firstJetNormal (A + μ • D),
      (∀ v, (e v : F) = actualAmbientPolar
        (firstJetNormal (A + μ • D)).starProjection
        (firstJetNormal A).starProjection (v : F)) ∧
      ∀ v, ‖μ⁻¹ • ((e v : F) - (v : F))‖ ≤ (7 / a) * ‖D‖ * ‖v‖ := by
  let K := firstJetNormal A
  let L := firstJetNormal (A + μ • D)
  have hsmall6 : μ * ‖D‖ ≤ a / 6 := by
    calc
      μ * ‖D‖ ≤ 1 * ‖D‖ := mul_le_mul_of_nonneg_right hμ1 (norm_nonneg D)
      _ ≤ a / 6 := by simpa using hD
  have hsmall : μ * ‖D‖ ≤ a / 2 := by linarith
  have hproj : ‖L.starProjection - K.starProjection‖ ≤ (μ * ‖D‖) * (3 / a) :=
    normal_projection_gap A D a μ ha hμ.le hA hsmall
  have hgap : ‖L.starProjection - K.starProjection‖ ≤ (1 / 2 : ℝ) := by
    calc
      _ ≤ (μ * ‖D‖) * (3 / a) := hproj
      _ ≤ (a / 6) * (3 / a) := mul_le_mul_of_nonneg_right hsmall6 (by positivity)
      _ = (1 / 2 : ℝ) := by field_simp; ring
  have hclose : ‖L.starProjection - K.starProjection‖ < 1 :=
    hgap.trans_lt (by norm_num)
  let e := actualNormalPolarEquiv L K hclose
  refine ⟨e, ?_, ?_⟩
  · intro v
    rfl
  · intro v
    have hop : ‖actualPolarOperator L.starProjection K.starProjection - K.starProjection‖ ≤
        μ * ((7 / a) * ‖D‖) := by
      calc
        _ ≤ (7 / 3 : ℝ) * ‖L.starProjection - K.starProjection‖ := forward_polar_gap K L hgap
        _ ≤ (7 / 3 : ℝ) * ((μ * ‖D‖) * (3 / a)) :=
          mul_le_mul_of_nonneg_left hproj (by norm_num)
        _ = _ := by ring
    have happly :
        (actualPolarOperator L.starProjection K.starProjection - K.starProjection) (v : F) =
          (e v : F) - (v : F) := by
      rw [← actualNormalPolarEquiv_operator L K hclose]
      simp [e, ContinuousLinearMap.comp_apply]
    have hv := (actualPolarOperator L.starProjection K.starProjection - K.starProjection).le_opNorm
      (v : F)
    rw [happly] at hv
    have hv' : ‖(e v : F) - (v : F)‖ ≤ μ * ((7 / a) * ‖D‖) * ‖v‖ :=
      hv.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg (v : F)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ)]
    calc
      _ ≤ μ⁻¹ * (μ * ((7 / a) * ‖D‖) * ‖v‖) :=
        mul_le_mul_of_nonneg_left hv' (inv_nonneg.mpr hμ.le)
      _ = _ := by field_simp

#print axioms perturbed_frame_lower
#print axioms normal_projection_gap
#print axioms forward_polar_gap
#print axioms exists_normal_transport_divided_bound

end CriticalEmbedding.Installation.PolarGap
