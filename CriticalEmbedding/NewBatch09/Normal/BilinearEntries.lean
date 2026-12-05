import CriticalEmbedding.Foundations.Target
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.BilinearForm.Hom

/-! Reading all ordered coordinate entries of a bilinear form on the
material Euclidean space gives an injective continuous linear map. -/

noncomputable section

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000

private local instance dualNorm (n : ℕ) : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance dualSpace (n : ℕ) : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance formNorm (n : ℕ) : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace (n : ℕ) : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance

/-- Evaluate on each ordered pair of Euclidean basis vectors. -/
def bilinearEntries (n : ℕ) :
    (E n →L[ℝ] E n →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  (EuclideanSpace.equiv (Fin n × Fin n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun p : Fin n × Fin n =>
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p.2 (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) (EuclideanSpace.single p.1 (1 : ℝ))))

@[simp] theorem bilinearEntries_apply (n : ℕ) (T : E n →L[ℝ] E n →L[ℝ] ℝ) (i j : Fin n) :
    bilinearEntries n T (i, j) = T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

/-- The two applications of basis extensionality also cover an empty basis. -/
theorem bilinearEntries_injective (n : ℕ) : Function.Injective (bilinearEntries n) := by
  intro T S h
  apply (ContinuousLinearMap.toLinearMap₁₂_inj T S).mp
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis fun i j => ?_
  change T (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j) =
    S (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)
  simp only [EuclideanSpace.basisFun_apply]
  exact congrArg (fun z : EuclideanSpace ℝ (Fin n × Fin n) => z (i, j)) h

end CriticalEmbedding.NewBatch09
