import CriticalEmbedding.NewBatch08.TangentCovectorCutoff
import CriticalEmbedding.Foundations.Phase1.CovectorReading

/-!
# The same projected coefficient before and after a covector cutoff

The forcing is unchanged when the covector is cut. The concrete weighted
row inverse therefore retains both the differentiated-cutoff term and the
forcing term proportional to `χ - 1`. The output is a covector on the
row target. Identifying it with the paper's physical normal position
requires the same normalized row `A Eᵀ II / μ`, normal Riesz map and `EA`.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Phase1 GlobalEmbedding.Paper

section Row

variable {S W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The reconstructed component of an arbitrary stress reading. No
annihilator assumption discards its kernel component. -/
theorem metricRowCoefficient_comp_eq_sub_kernelProjection
    (H : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W) (l : StrongDual ℝ S) :
    (metricRowCoefficient H B l).comp B =
      l - l.comp (metricKernelProjection H B) := by
  ext q
  change l (metricRowRightInverse H B (B q)) =
    l q - l (q - metricRowRightInverse H B (B q))
  rw [map_sub, sub_sub_cancel]

/-- The unmatched part, complementary to the reconstructed component,
is the reading on the actual weighted kernel projection. -/
theorem metricRowCoefficient_residual_eq_kernelProjection
    (H : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W) (l : StrongDual ℝ S) :
    l - (metricRowCoefficient H B l).comp B = l.comp (metricKernelProjection H B) := by
  rw [metricRowCoefficient_comp_eq_sub_kernelProjection, sub_sub_cancel]

end Row

section Tangent

variable {S E V W : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Apply the existing row coefficient to the actual symmetrized
tangential derivative with the original forcing subtracted once. -/
def projectedCovectorCoefficient (H : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W)
    (j : S ≃ₗ[ℝ] SymmetricSquare E) (P : E → V) (c : E → StrongDual ℝ E)
    (T : StrongDual ℝ S) (x : E) : StrongDual ℝ W :=
  metricRowCoefficient H B (tangentCovectorStrain j P c x - (1/2:ℝ) • T)

/-- Cutting the original covector before applying the same projected
coefficient produces the full differentiated-cutoff and forcing error. -/
theorem projectedCovectorCoefficient_cutoff
    (H : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W)
    (j : S ≃ₗ[ℝ] SymmetricSquare E) (P : E → V) (c : E → StrongDual ℝ E)
    (T : StrongDual ℝ S) (χ : E → ℝ) (x : E)
    (hP : ContDiffAt ℝ 2 P x) (hc : DifferentiableAt ℝ c x)
    (hχ : DifferentiableAt ℝ χ x) (hinj : Function.Injective (fderiv ℝ P x)) :
    projectedCovectorCoefficient H B j P (fun y ↦ χ y • c y) T x -
        χ x • projectedCovectorCoefficient H B j P c T x =
      metricRowCoefficient H B
        (mixedStressCovector j (fderiv ℝ χ x) (c x) + ((χ x - 1)/2) • T) := by
  dsimp only [projectedCovectorCoefficient, metricRowCoefficient]
  rw [tangentCovectorStrain_cutoff j P c χ x hP hc hχ hinj]
  ext w
  simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply, smul_eq_mul]
  ring

end Tangent

#print axioms metricRowCoefficient_comp_eq_sub_kernelProjection
#print axioms metricRowCoefficient_residual_eq_kernelProjection
#print axioms projectedCovectorCoefficient
#print axioms projectedCovectorCoefficient_cutoff

end CriticalEmbedding.NewBatch08
