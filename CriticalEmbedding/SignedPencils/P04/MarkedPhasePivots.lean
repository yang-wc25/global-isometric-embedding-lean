import CriticalEmbedding.SignedPencils.P04.MarkedPhaseSpan
import CriticalEmbedding.SignedPencils.P04.LagrangianExtension
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Interpolation of the actual marked columns and the resulting full
column-rank position pivot. -/

namespace CriticalEmbedding.SignedPencils.P04

open Matrix
open scoped ComplexOrder Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "V" => ((ι → ℂ) × (ι → ℂ))

def markedPosition (Z : κ → V) : Matrix ι κ ℂ := fun i j => (Z j).1 i
def markedCovector (Z : κ → V) : Matrix ι κ ℂ := fun i j => (Z j).2 i

/-- The pointwise phase pairing is exactly the matrix expression for the
physical row Gram, with the same positions, covectors and sign. -/
theorem markedPhaseGram_eq_matrix (Z : κ → V) :
    markedPhaseGram Z = (2 * Complex.I)⁻¹ •
      ((markedPosition Z).conjTranspose * markedCovector Z -
        (markedCovector Z).conjTranspose * markedPosition Z) := by
  ext i j
  change ((star (Z i).1 ⬝ᵥ (Z j).2) - (star (Z i).2 ⬝ᵥ (Z j).1)) / (2 * Complex.I) = _
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, markedPosition, markedCovector, dotProduct,
    Pi.star_apply, div_eq_mul_inv]
  exact mul_comm _ _

/-- Positivity of the actual Hermitian array forces the position columns to
be independent, which provides an actual left inverse at the elected mark. -/
theorem exists_marked_position_pivot (Z : κ → V) (h : (markedPhaseGram Z).PosDef) :
    ∃ V₀ : Matrix κ ι ℂ, V₀ * markedPosition Z = 1 := by
  let A := markedPosition Z
  have hker : (Matrix.toLin' A).ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro c hc
    change A *ᵥ c = 0 at hc
    by_contra hn
    have hcneq : c ≠ 0 := hn
    have hscore := (Matrix.posDef_iff_dotProduct_mulVec.mp h).2 hcneq
    rw [markedPhaseGram_pairing] at hscore
    have hfst : (∑ i, c i • Z i).1 = 0 := by
      rw [← hc]
      ext i
      simp [A, markedPosition, Matrix.mulVec, dotProduct, Prod.fst_sum, Finset.sum_apply, mul_comm]
    simp only [phaseHermitianValue, hfst, star_zero, zero_dotProduct, Complex.zero_im,
      Complex.ofReal_zero, lt_self_iff_false] at hscore
  obtain ⟨g,hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective hker
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] using
    congrArg LinearMap.toMatrix' hg

/-- A positive Hermitian Gram and vanishing symplectic pairings on the
marked columns produce a symmetric, strictly positive imaginary Hessian
mapping every actual position column to its marked covector. -/
theorem exists_marked_phase_hessian (Z : κ → V) (h : (markedPhaseGram Z).PosDef)
    (hi : ∀ i j, phaseSymplectic (Z i) (Z j) = 0) :
    ∃ H : Matrix ι ι ℂ, H.transpose = H ∧ H * markedPosition Z = markedCovector Z ∧
      ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ ((fun i j => (H i j).im : Matrix ι ι ℝ) *ᵥ x) := by
  let S := Submodule.span ℂ (Set.range Z)
  obtain ⟨hpos,hiso⟩ := markedPhaseSpan_positive_isotropic Z h hi
  obtain ⟨H, hsym, hmap, hp⟩ := exists_positive_interpolating_hessian S hpos hiso
  refine ⟨H, hsym, ?_, hp⟩
  ext i j
  exact congrFun (hmap (Z j) (Submodule.subset_span ⟨j,rfl⟩)) i

#print axioms markedPhaseGram_eq_matrix
#print axioms exists_marked_position_pivot
#print axioms exists_marked_phase_hessian

end CriticalEmbedding.SignedPencils.P04
