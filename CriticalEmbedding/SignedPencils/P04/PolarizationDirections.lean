import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic

/-! The real directions `c₀` and `c₁` selected in manuscript line 1952. -/

namespace CriticalEmbedding.SignedPencils.P04

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Four prescribed covectors have a common nonzero null direction in any
finite-dimensional subspace of dimension at least five. -/
theorem exists_common_null_direction (P : Submodule ℝ X) [FiniteDimensional ℝ P]
    (hd : 5 ≤ Module.finrank ℝ P) (L : Fin 4 → X →ₗ[ℝ] ℝ) :
    ∃ c : X, c ∈ P ∧ c ≠ 0 ∧ ∀ i, L i c = 0 := by
  let f : P →ₗ[ℝ] (Fin 4 → ℝ) := LinearMap.pi fun i => (L i).comp P.subtype
  have him : Module.finrank ℝ f.range ≤ 4 := by
    simpa using (Submodule.finrank_le f.range)
  have hker : 0 < Module.finrank ℝ f.ker := by
    have hsum := f.finrank_range_add_finrank_ker
    omega
  have : Nontrivial f.ker := Module.nontrivial_of_finrank_pos hker
  obtain ⟨w, hw⟩ := exists_ne (0 : f.ker)
  refine ⟨(w : P), (w : P).property, ?_, ?_⟩
  · intro eq
    exact hw (Subtype.ext (Subtype.ext eq))
  · intro i
    exact congrFun (show f (w : P) = 0 from w.property) i

/-- Three independent covectors can be separated at any specified coordinate:
the other two vanish while the selected covector takes the value one. -/
theorem exists_separating_direction (L : Fin 3 → X →ₗ[ℝ] ℝ)
    (hL : LinearIndependent ℝ L) (j : Fin 3) :
    ∃ c : X, L j c = 1 ∧ ∀ i : Fin 3, i ≠ j → L i c = 0 := by
  let I := {i : Fin 3 // i ≠ j}
  let p : Submodule ℝ X := ⨅ i : I, (L i.val).ker
  have hnot : ¬ p ≤ (L j).ker := by
    intro hh
    have hm := mem_span_of_iInf_ker_le_ker (L := fun i : I => L i.val) hh
    apply hL.notMem_span_image (s := {i | i ≠ j}) (x := j) (by simp)
    have hsubset : Set.range (fun i : I => L i.val) ⊆ L '' {i | i ≠ j} := by
      rintro _ ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    exact Submodule.span_mono hsubset hm
  obtain ⟨v, hp, hj⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  change L j v ≠ 0 at hj
  refine ⟨(L j v)⁻¹ • v, ?_, ?_⟩
  · simp [hj]
  · intro i hi
    have hzero : L i v = 0 := (Submodule.mem_iInf _).mp hp (⟨i, hi⟩ : I)
    simp [hzero]

/-- The two constraints remain zero on the affine line, and the third
contraction equals its parameter. The normalization fixes the crossing speed. -/
theorem exists_normalized_crossing_direction (L : Fin 3 → X →ₗ[ℝ] ℝ)
    (hL : LinearIndependent ℝ L) (c₀ : X) (hc₀ : ∀ i, L i c₀ = 0) :
    ∃ c₁ : X, ∀ t : ℝ, L 0 (c₀ + t • c₁) = 0 ∧
      L 1 (c₀ + t • c₁) = 0 ∧ L 2 (c₀ + t • c₁) = t := by
  obtain ⟨c₁, h₂, hz⟩ := exists_separating_direction L hL 2
  refine ⟨c₁, fun t => ?_⟩
  simp [hc₀, hz 0 (by decide), hz 1 (by decide), h₂]

#print axioms exists_common_null_direction
#print axioms exists_separating_direction
#print axioms exists_normalized_crossing_direction

end CriticalEmbedding.SignedPencils.P04
