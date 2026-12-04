import CriticalEmbedding.Installation.NormalResponse
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Value and first spatial derivative of a response operator applied to a
moving column. The column and the operator are differentiated at the same
point, with a separate bound for each contribution to the derivative. -/

noncomputable section

namespace CriticalEmbedding.Installation.NormalColumns

variable {X V W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The value and derivative bounds retain the contribution from variation
of the column itself, even if its norm is pointwise one. -/
theorem moving_column_bounds (Q : X → V →L[ℝ] W) (ν : X → V) (x : X)
    (hQ : DifferentiableAt ℝ Q x) (hν : DifferentiableAt ℝ ν x)
    (Q₀ Q₁ : ℝ) (h₀ : ‖Q x‖ ≤ Q₀) (h₁ : ‖fderiv ℝ Q x‖ ≤ Q₁) :
    DifferentiableAt ℝ (fun y => Q y (ν y)) x ∧
      ‖Q x (ν x)‖ ≤ Q₀ * ‖ν x‖ ∧
      ‖fderiv ℝ (fun y => Q y (ν y)) x‖ ≤ Q₁ * ‖ν x‖ + Q₀ * ‖fderiv ℝ ν x‖ := by
  refine ⟨hQ.clm_apply hν, ((Q x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)), ?_⟩
  rw [fderiv_clm_apply hQ hν, add_comm (Q₁ * ‖ν x‖)]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact ((Q x).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))
  · have h := (fderiv ℝ Q x).flip.le_opNorm (ν x)
    rw [ContinuousLinearMap.opNorm_flip] at h
    exact h.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))

section ActualColumns

open Filter Set GlobalEmbedding.NormalPolar
open FirstJetClass PolarGap NormalResponse
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Transport the old column by the actual polar for the perturbed position,
subtract that same column and divide by the positive scale. -/
def actualColumnResponse (f u : E → F) (μ : ℝ) (ν : E → F) (y : E) : F :=
  μ⁻¹ • (actualPolarOperator (firstJetNormal (fderiv ℝ (f + μ • u) y)).starProjection
    (firstJetNormal (fderiv ℝ f y)).starProjection (ν y) - ν y)

/-- Inside the polar gap, this ambient formula transports an old normal by
the constructed isometry from the old normal space to the new one. -/
theorem actualColumnResponse_eq_equiv (f u ν : E → F) (μ : ℝ) (x : E)
    (hn : ν x ∈ firstJetNormal (fderiv ℝ f x))
    (hgap : ‖(firstJetNormal (fderiv ℝ (f + μ • u) x)).starProjection -
      (firstJetNormal (fderiv ℝ f x)).starProjection‖ < 1) :
    actualColumnResponse f u μ ν x = μ⁻¹ •
      ((actualNormalPolarEquiv (firstJetNormal (fderiv ℝ (f + μ • u) x))
        (firstJetNormal (fderiv ℝ f x)) hgap ⟨ν x, hn⟩ : F) - ν x) := by
  let K := firstJetNormal (fderiv ℝ f x)
  let L := firstJetNormal (fderiv ℝ (f + μ • u) x)
  change μ⁻¹ • (actualPolarOperator L.starProjection K.starProjection (ν x) - ν x) = _
  rw [← actualNormalPolarEquiv_operator L K hgap]
  have hproj : K.orthogonalProjectionOnto (ν x) = ⟨ν x, hn⟩ :=
    Subtype.ext (K.starProjection_eq_self_iff.mpr hn)
  simp only [ContinuousLinearMap.comp_apply, hproj]
  rfl

omit [FiniteDimensional ℝ F] in
/-- A column lies in its old normal space throughout a neighborhood. Hence
the ambient operator response applied to the column is the same spatial
germ as the actual transported-column difference. -/
theorem actualColumnResponse_eventuallyEq (f u ν : E → F) (μ : ℝ) (x : E)
    (hnormal : ∀ᶠ y in 𝓝 x, ν y ∈ firstJetNormal (fderiv ℝ f y)) :
    actualColumnResponse f u μ ν =ᶠ[𝓝 x] fun y => actualNormalResponse f u μ y (ν y) := by
  filter_upwards [hnormal] with y hy
  simp only [actualColumnResponse, actualNormalResponse, smul_apply, sub_apply,
    (firstJetNormal (fderiv ℝ f y)).starProjection_eq_self_iff.mpr hy]

/-- One pair of constants for the numerical first-jet class controls each
moving old normal column. Its derivative is allowed to be nonzero, and the
column need not have unit length. -/
theorem exists_uniform_actual_column_bounds (B a : ℝ) (ha : 0 < a) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (f u : E → F) (Ω : Set E), IsOpen Ω →
      ContDiffOn ℝ 2 f Ω → ContDiffOn ℝ 2 u Ω → ∀ x ∈ Ω,
      fderiv ℝ f x ∈ firstJets B a → ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ‖fderiv ℝ u x‖ ≤ a / 6 →
      ∀ ν : E → F, DifferentiableAt ℝ ν x →
      (∀ᶠ y in 𝓝 x, ν y ∈ firstJetNormal (fderiv ℝ f y)) →
      DifferentiableAt ℝ (actualColumnResponse f u μ ν) x ∧
        ‖actualColumnResponse f u μ ν x‖ ≤ C₁ * ‖fderiv ℝ u x‖ * ‖ν x‖ ∧
        ‖fderiv ℝ (actualColumnResponse f u μ ν) x‖ ≤
          (C₂ * ‖fderiv ℝ u x‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ +
            C₁ * ‖fderiv ℝ (fderiv ℝ u) x‖) * ‖ν x‖ +
          (C₁ * ‖fderiv ℝ u x‖) * ‖fderiv ℝ ν x‖ := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hresp⟩ :=
    exists_uniform_actual_normal_response_bounds (E := E) (F := F) B a ha
  refine ⟨C₁, hC₁, C₂, hC₂, ?_⟩
  intro f u Ω hΩ hf hu x hx hfx μ hμ hμ1 hdu ν hν hnormal
  obtain ⟨hd, h₀, h₁⟩ := hresp f u Ω hΩ hf hu x hx hfx μ hμ hμ1 hdu
  obtain ⟨hd', h₀', h₁'⟩ := moving_column_bounds (actualNormalResponse f u μ) ν x hd hν _ _ h₀ h₁
  have heq := actualColumnResponse_eventuallyEq f u ν μ x hnormal
  refine ⟨heq.differentiableAt_iff.mpr hd', ?_, ?_⟩
  · rw [heq.eq_of_nhds]
    exact h₀'
  · rw [heq.fderiv_eq]
    exact h₁'

end ActualColumns

#print axioms moving_column_bounds
#print axioms actualColumnResponse_eq_equiv
#print axioms actualColumnResponse_eventuallyEq
#print axioms exists_uniform_actual_column_bounds

end CriticalEmbedding.Installation.NormalColumns
