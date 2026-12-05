import CriticalEmbedding.SignedPencils.P04.PhaseOrthogonal
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order

/-! The Hermitian matrix in manuscript line 1946 and the positive isotropic
subspace spanned by the actual marked phase vectors in line 1956. -/

namespace CriticalEmbedding.SignedPencils.P04

open Matrix
open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "V" => ((ι → ℂ) × (ι → ℂ))

/-- The `ac` entry is `(f_c(conj X_a) - conj(f_a(conj X_c)))/(2i)`. -/
noncomputable def markedPhaseGram (Z : κ → V) : Matrix κ κ ℂ :=
  fun i j => phaseForm (star (Z i)) (Z j) / (2 * Complex.I)

theorem markedPhaseGram_pairing (Z : κ → V) (c : κ → ℂ) :
    star c ⬝ᵥ (markedPhaseGram Z *ᵥ c) =
      ((phaseHermitianValue (∑ i, c i • Z i) : ℝ) : ℂ) := by
  let z := ∑ i, c i • Z i
  have h : phaseForm (star z) z / (2*Complex.I) = (phaseHermitianValue z : ℂ) := by
    rw [phaseForm_star_self]
    push_cast
    field_simp [Complex.I_ne_zero]
  rw [← h]
  simp only [z, star_sum, star_smul, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, markedPhaseGram, Pi.star_apply]
  simp only [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Positivity and compatibility of the actual marked arrays are enough to
make their entire complex span positive and isotropic. -/
theorem markedPhaseSpan_positive_isotropic (Z : κ → V) (hpos : (markedPhaseGram Z).PosDef)
    (hiso : ∀ i j, phaseSymplectic (Z i) (Z j) = 0) :
    let S := Submodule.span ℂ (Set.range Z)
    (∀ z ∈ S, z ≠ 0 → 0 < phaseHermitianValue z) ∧
    (∀ z ∈ S, ∀ w ∈ S, phaseSymplectic z w = 0) := by
  constructor
  · intro z hz hne
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hz
    have hc : c ≠ 0 := fun h => hne (by simp [h])
    have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 hc
    rw [markedPhaseGram_pairing] at hp
    exact Complex.zero_lt_real.mp hp
  · intro z hz w hw
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hz
    obtain ⟨d,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
    change phaseForm _ _ = 0
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, phaseForm_apply,
      hiso, smul_zero, Finset.sum_const_zero]

#print axioms markedPhaseGram_pairing
#print axioms markedPhaseSpan_positive_isotropic

end CriticalEmbedding.SignedPencils.P04
