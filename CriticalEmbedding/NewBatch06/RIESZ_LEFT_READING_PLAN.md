# H28. Left evaluation of the physical Riesz pencil

The proposed module `MixedStressLeftReading.lean` exports one theorem. A left functional on the true shape kernel has a Riesz representative in that same kernel. Evaluating it on the actual angular pencil yields the mixed stress reading of its representative. Its annihilation of the pencil range is equivalent to a vector equation in the material space.

## Complete proposed Lean signature

```lean
import CriticalEmbedding.NewBatch01.Continuation.PhysicalPencil
import CriticalEmbedding.Foundations.Phase1.WeightedPhysicalReading

noncomputable section
open GlobalEmbedding.Paper CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01

namespace CriticalEmbedding.NewBatch06

theorem mixedStressRiesz_left_reading
    {V S N : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : S →L[ℝ] N)
    (ξ : StrongDual ℝ V) (λ₀ : StrongDual ℝ B.ker) :
    let Q : B.ker := (InnerProductSpace.toDual ℝ B.ker).symm λ₀
    (∀ β : StrongDual ℝ V, λ₀ (mixedStressRieszPencil j B ξ β) =
      mixedStressCovector j ξ β (Q : S)) ∧
    ((∀ β : StrongDual ℝ V, λ₀ (mixedStressRieszPencil j B ξ β) = 0) ↔
      contractionKernelCovectorEval (j (Q : S)) ξ = 0)

end CriticalEmbedding.NewBatch06
```

## Calculation and existing results

For a fixed continuous right covector β, put `m := mixedStressPencil j B ξ β` in the strong dual of `B.ker`. The B01 definition gives `mixedStressRieszPencil j B ξ β = (InnerProductSpace.toDual ℝ B.ker).symm m`. With `Q` as displayed, `InnerProductSpace.toDual_symm_apply` identifies the left evaluation with the inner product of `Q` and the Riesz representative of `m`. Apply `real_inner_comm` and the same Riesz identity a second time to get `m Q`. The existing `mixedStressPencil_apply` and `mixedStressCovector_apply` identify this scalar with the displayed physical mixed reading.

The existing `CriticalEmbedding.Phase1.contractionKernelCovectorEval_symmetric (j (Q : S)) ξ β` changes that reading into β applied to the material vector `contractionKernelCovectorEval (j (Q : S)) ξ`. In a finite-dimensional normed real space every algebraic linear functional has its continuous realization `l.toContinuousLinearMap`. Hence `Module.forall_dual_apply_eq_zero_iff ℝ` recovers the material vector's vanishing from the annihilation of the range. In the reverse direction its zero value evaluates to zero under every β.

[Physical Riesz pencil and right kernel](../NewBatch01/Continuation/PhysicalPencil.lean#L43) · [Physical pencil evaluation](../Foundations/Phase1/PhysicalReading.lean#L54) · [Mixed stress covector](../Foundations/Phase1/WeightedPhysicalReading.lean#L25) · [Symmetry of the quotient stress](../Foundations/Phase1/ProjectionGeometry.lean#L71)

## Geometric scope

The kernel membership of `Q` follows from its type. The row target `N` has exactly the classes of the existing Riesz pencil and may be infinite-dimensional. The algebraic identity holds for the zero functional, zero-dimensional kernels and the zero angular covector. It requires neither rank nor surjectivity of the shape, and the prescribed metric's row inverse does not enter this calculation.

An application to an opened frame must supply the identified pencil, angle and same lifted left functional, together with its actual annihilation of that pencil's range. The conclusion then gives the vector equation for precisely that row's Riesz stress. The original Schur dual-coordinate and frame-lift constructions keep ownership of the annihilation premise. This plan records the proposed signature before its Lean implementation and build.
