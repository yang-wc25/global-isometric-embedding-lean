import CriticalEmbedding.NewBatch01.Continuation.PhysicalPencil
import CriticalEmbedding.Foundations.Phase1.WeightedPhysicalReading

/-! The actual stress represented by a left row of the Riesz pencil. -/

noncomputable section
open GlobalEmbedding.Paper CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01

namespace CriticalEmbedding.NewBatch06

/-- Left evaluation reads the mixed stress of the Riesz representative. It
vanishes on the pencil range exactly when contraction with the angle is zero. -/
theorem mixedStressRiesz_left_reading
    {V S N : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : S →L[ℝ] N)
    (ξ : StrongDual ℝ V) («λ₀» : StrongDual ℝ B.ker) :
    let Q : B.ker := (InnerProductSpace.toDual ℝ B.ker).symm «λ₀»
    (∀ β : StrongDual ℝ V, «λ₀» (mixedStressRieszPencil j B ξ β) =
      mixedStressCovector j ξ β (Q : S)) ∧
    ((∀ β : StrongDual ℝ V, «λ₀» (mixedStressRieszPencil j B ξ β) = 0) ↔
      contractionKernelCovectorEval (j (Q : S)) ξ = 0) := by
  let Q : B.ker := (InnerProductSpace.toDual ℝ B.ker).symm «λ₀»
  have hscalar (β : StrongDual ℝ V) : «λ₀» (mixedStressRieszPencil j B ξ β) =
      mixedStressCovector j ξ β (Q : S) := by
    let m := mixedStressPencil j B ξ β
    let w : B.ker := (InnerProductSpace.toDual ℝ B.ker).symm m
    calc
      «λ₀» (mixedStressRieszPencil j B ξ β) = inner ℝ Q w :=
        (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := w) (y := «λ₀»)).symm
      _ = inner ℝ w Q := real_inner_comm w Q
      _ = m Q := InnerProductSpace.toDual_symm_apply
      _ = mixedStressCovector j ξ β (Q : S) := rfl
  have hreading (β : StrongDual ℝ V) : «λ₀» (mixedStressRieszPencil j B ξ β) =
      β (contractionKernelCovectorEval (j (Q : S)) ξ) :=
    (hscalar β).trans (contractionKernelCovectorEval_symmetric (j (Q : S)) ξ β)
  refine ⟨hscalar, ?_, ?_⟩
  · intro hzero
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro φ
    exact (hreading φ.toContinuousLinearMap).symm.trans (hzero φ.toContinuousLinearMap)
  · intro hzero β
    rw [hreading, hzero, map_zero]

end CriticalEmbedding.NewBatch06
