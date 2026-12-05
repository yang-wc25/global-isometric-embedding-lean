import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A definite subspace selected from the rank of the actual symmetric form

At line 1952 of the manuscript conjugation can change the sign of the real
symmetric form. The argument below selects this sign and produces the
subspace, allowing the symmetric form to have a nontrivial radical.
-/

namespace CriticalEmbedding.NewBatch06

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

/-- The positive and negative indices exhaust the rank of the original row map. -/
theorem signature_sum_eq_form_rank (S : LinearMap.BilinForm ℝ X) (hS : S.IsSymm) :
    sigPos S.toQuadraticMap + sigNeg S.toQuadraticMap = Module.finrank ℝ S.range := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero (NeZero.ne _)
  have hrad : S.toQuadraticMap.radical = S.ker := by
    rw [QuadraticMap.radical_eq_ker_associated]
    change (QuadraticMap.associatedHom ℝ S.toQuadraticMap).ker = S.ker
    rw [QuadraticMap.associated_left_inverse ℝ hS.eq]
  have hs := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := S.toQuadraticMap)
  rw [hrad] at hs
  have hr := S.finrank_range_add_finrank_ker
  omega

/-- A symmetric real form of rank at least 2k+1 has a signed positive
subspace of dimension at least k+1. -/
theorem exists_signed_positive_subspace (S : LinearMap.BilinForm ℝ X) (hS : S.IsSymm)
    (k : ℕ) (h : 2 * k + 1 ≤ Module.finrank ℝ S.range) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ P : Submodule ℝ X,
      k + 1 ≤ Module.finrank ℝ P ∧ ∀ x ∈ P, x ≠ 0 → 0 < ε * S x x := by
  have hsum := signature_sum_eq_form_rank S hS
  by_cases hp : k + 1 ≤ sigPos S.toQuadraticMap
  · obtain ⟨P,hP,hdef⟩ := exists_finrank_eq_sigPos_and_posDef S.toQuadraticMap
    refine ⟨1, Or.inl rfl, P, hP ▸ hp, ?_⟩
    intro x hx hn
    have hpos := hdef (⟨x,hx⟩ : P) (by simpa using hn)
    simpa [QuadraticMap.restrict_apply] using hpos
  · have hn : k + 1 ≤ sigNeg S.toQuadraticMap := by omega
    obtain ⟨P,hP,hdef⟩ := exists_finrank_eq_sigNeg_and_negDef S.toQuadraticMap
    refine ⟨-1, Or.inr rfl, P, hP ▸ hn, ?_⟩
    intro x hx hx0
    have hpos := hdef (⟨x,hx⟩ : P) (by simpa using hx0)
    simpa [QuadraticMap.restrict_apply] using hpos

/-- The rank-nine threshold used in the crossing-frame election. -/
theorem exists_five_dimensional_signed_positive_subspace
    (S : LinearMap.BilinForm ℝ X) (hS : S.IsSymm) (h : 9 ≤ Module.finrank ℝ S.range) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ P : Submodule ℝ X,
      5 ≤ Module.finrank ℝ P ∧ ∀ x ∈ P, x ≠ 0 → 0 < ε * S x x :=
  exists_signed_positive_subspace S hS 4 h

end CriticalEmbedding.NewBatch06
