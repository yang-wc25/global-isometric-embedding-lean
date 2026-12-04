import CriticalEmbedding.Stress.NonpolarHeights
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Joint scalar heights at different marks. The rank assumption is used
only to keep the radial vector outside the span of the two Riesz tensors. -/

noncomputable section
open scoped InnerProductSpace BigOperators

namespace CriticalEmbedding.Stress

/-- Independent Riesz vectors admit simultaneous scalar readings. The
representing vector is chosen in their finite span, even in an incomplete
ambient inner product space. -/
theorem exists_inner_readings_of_independent {F I : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fintype I] (u : I → F) (hu : LinearIndependent ℝ u)
    (d : I → ℝ) : ∃ H : F, ∀ i, ⟪u i, H⟫_ℝ = d i := by
  classical
  let S := Submodule.span ℝ (Set.range u)
  let : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  let f : S →ₗ[ℝ] ℝ := (Finsupp.linearCombination ℝ d).comp hu.repr
  let v : S := (InnerProductSpace.toDual ℝ S).symm f.toContinuousLinearMap
  refine ⟨(v : F), ?_⟩
  intro i
  let x : S := ⟨u i, Submodule.subset_span (Set.mem_range_self i)⟩
  change ⟪x, v⟫_ℝ = d i
  rw [real_inner_comm v x]
  calc
    ⟪v, x⟫_ℝ = f x := InnerProductSpace.toDual_symm_apply
    _ = Finsupp.linearCombination ℝ d (hu.repr x) := rfl
    _ = d i := by rw [hu.repr_eq_single i x rfl, Finsupp.linearCombination_single, one_smul]

/-- Free variation of both real heights in the tangent hyperplane follows
from independence of the two heights and exclusion of the radial vector
from their span. -/
theorem exists_two_height_tangent {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : F) (u : Fin 2 → F) (hu : LinearIndependent ℝ u)
    (hA : A ∉ Submodule.span ℝ (Set.range u)) (d : Fin 2 → ℝ) :
    ∃ H : F, ⟪A, H⟫_ℝ = 0 ∧ ∀ i, ⟪u i, H⟫_ℝ = d i := by
  obtain ⟨v, hv⟩ := exists_inner_readings_of_independent (Fin.cons A u)
    (linearIndependent_finCons.mpr ⟨hu, hA⟩) (Fin.cons 0 d)
  exact ⟨v, hv 0, fun i => hv i.succ⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If the columns of A belong to the span of the physical rank-one Riesz
tensors, the image of A lies in the span of their target vectors. -/
theorem rank_le_of_mem_heightRiesz_span {I : Type*} [Fintype I]
    (A : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (l : I → E) (r : I → EuclideanSpace ℝ (Fin 4))
    (hA : fourEnergyColumns A ∈ Submodule.span ℝ (Set.range fun i => heightRieszColumns (l i) (r i))) :
    Module.finrank ℝ A.range ≤ Fintype.card I := by
  let W := Submodule.span ℝ (Set.range l)
  let : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range l)
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have hcol (j : Fin 4) : A (e j) ∈ W := by
    change fourEnergyColumns A j ∈ W
    refine Submodule.span_induction (p := fun x _ => x j ∈ W) ?_ W.zero_mem ?_ ?_ hA
    · rintro _ ⟨i, rfl⟩
      exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
    · exact fun _ _ _ _ hx hy => W.add_mem hx hy
    · exact fun c _ _ hx => W.smul_mem c hx
  have hle : A.range ≤ W := by
    rintro _ ⟨x, rfl⟩
    have hexpand : ∑ j, ⟪e j, x⟫_ℝ • A (e j) = A x := by
      simpa only [map_sum, map_smul] using congrArg A (e.sum_repr' x)
    rw [← hexpand]
    exact W.sum_mem fun j _ => W.smul_mem _ (hcol j)
  exact (Submodule.finrank_mono hle).trans (finrank_range_le_card (R := ℝ) l)

/-- Two independently nominated scalar Riesz tensors at two marks give
arbitrary joint real readings on the *same* tangent coefficient. Rank at
least three rules out the radial direction lying in their rank-two span. -/
theorem exists_two_mark_fourColumn_tangent (A : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (l : Fin 2 → E) (r : Fin 2 → EuclideanSpace ℝ (Fin 4))
    (hu : LinearIndependent ℝ fun i => heightRieszColumns (l i) (r i))
    (hr : 3 ≤ Module.finrank ℝ A.range) (d : Fin 2 → ℝ) :
    ∃ H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) A H = 0 ∧
      ∀ i, ⟪l i, H (r i)⟫_ℝ = d i := by
  have hspan : fourEnergyColumns A ∉ Submodule.span ℝ
      (Set.range fun i => heightRieszColumns (l i) (r i)) := by
    intro h
    have hle := rank_le_of_mem_heightRiesz_span A l r h
    rw [Fintype.card_fin] at hle
    exact (not_le_of_gt (show 2 < Module.finrank ℝ A.range from hr)) hle
  obtain ⟨v, ht, hv⟩ := exists_two_height_tangent (fourEnergyColumns A) _ hu hspan d
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let H := e.toBasis.constr ℝ fun i => v i
  have hc : fourEnergyColumns H = v := by
    ext i
    exact e.toBasis.constr_basis ℝ _ i
  refine ⟨H, ?_, ?_⟩
  · change ⟪fourEnergyColumns A, fourEnergyColumns H⟫_ℝ = 0
    rwa [hc]
  · intro i
    rw [← inner_heightRieszColumns, hc]
    exact hv i

#print axioms exists_inner_readings_of_independent
#print axioms exists_two_height_tangent
#print axioms rank_le_of_mem_heightRiesz_span
#print axioms exists_two_mark_fourColumn_tangent

end CriticalEmbedding.Stress
