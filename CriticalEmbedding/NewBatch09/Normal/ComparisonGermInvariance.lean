import CriticalEmbedding.NewBatch09.Normal.SupportedNormalField

/-! On the support of the forcing the normal coefficient depends only on
the germ of the comparison map, through its first and second derivatives. -/

noncomputable section
open Set Filter
open scoped Topology

namespace CriticalEmbedding.NewBatch09
set_option autoImplicit false

variable {n p q : ℕ}
local notation "D" => E n
local notation "V" => E p
local notation "Form" => E n →L[ℝ] E n →L[ℝ] ℝ

/-- Equal comparison germs at nonzero forcing, with identical columns,
give the same global coefficient function and the same normal displacement. -/
theorem inImageNormalCoefficient_displacement_eq_of_comparison_germs
    (μ : ℝ) (Fbar₁ Fbar₂ : D → V) (U : Fin q → D → V) (W : D → Form)
    (hcomp : ∀ x ∈ Function.support W, Fbar₁ =ᶠ[𝓝 x] Fbar₂) :
    inImageNormalCoefficient μ Fbar₁ U W = inImageNormalCoefficient μ Fbar₂ U W ∧
    inImageNormalDisplacement μ Fbar₁ U W = inImageNormalDisplacement μ Fbar₂ U W := by
  have hc : inImageNormalCoefficient μ Fbar₁ U W = inImageNormalCoefficient μ Fbar₂ U W := by
    funext x
    by_cases hW : W x = 0
    · rw [inImageNormalCoefficient_eq_zero_of_forcing_eq_zero μ Fbar₁ U W x hW,
        inImageNormalCoefficient_eq_zero_of_forcing_eq_zero μ Fbar₂ U W x hW]
    · have hd := (hcomp x hW).fderiv (𝕜 := ℝ)
      have h₁ := hd.eq_of_nhds
      have h₂ := hd.fderiv_eq (𝕜 := ℝ)
      simp only [inImageNormalCoefficient, normalRowEntryMap, normalRowSynthesis,
        normalizedNormalShapeRow, Installation.nativeSecondFormArray, h₁, h₂]
  refine ⟨hc, ?_⟩
  funext x
  simp only [inImageNormalDisplacement, hc]

end CriticalEmbedding.NewBatch09
