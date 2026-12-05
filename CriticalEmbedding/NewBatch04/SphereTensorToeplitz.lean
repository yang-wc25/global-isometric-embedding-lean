import CriticalEmbedding.NewBatch04.SphereMatrixToeplitz
import CriticalEmbedding.CompactParametrix.TensorEuclidean

/-! Continuous rectangular Toeplitz symbols acting on the actual finite-factor Hilbert tensor. -/

noncomputable section

namespace CriticalEmbedding.NewBatch04

open scoped TensorProduct
open CriticalEmbedding.CompactParametrix

variable {m : ℕ} {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

private def sphereTensorCoordinates (hm : 0 < m) (A : Type*) [Fintype A] :
    SphereHardySpace hm ⊗[ℂ] EuclideanSpace ℂ A ≃L[ℂ] (A → SphereHardySpace hm) :=
  (tensorEuclideanEquivPiLp ℂ (SphereHardySpace hm) A).toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : A => SphereHardySpace hm))

/-- Transport the entrywise rectangular compression to the original Hilbert tensor factors. -/
def sphereTensorToeplitz (hm : 0 < m) (F : C(ComplexUnitSphere m, Matrix I J ℂ)) :
    (SphereHardySpace hm ⊗[ℂ] EuclideanSpace ℂ J) →L[ℂ]
      (SphereHardySpace hm ⊗[ℂ] EuclideanSpace ℂ I) :=
  (sphereTensorCoordinates hm I).symm.toContinuousLinearMap.comp
    ((sphereMatrixToeplitz hm F).comp (sphereTensorCoordinates hm J).toContinuousLinearMap)

/-- Use the ordinary pointwise CLM subtraction with the concrete tensor source and target. -/
private abbrev sphereTensorMapSub (hm : 0 < m) (A B : Type*) [Fintype A] [Fintype B] :
    Sub ((SphereHardySpace hm ⊗[ℂ] EuclideanSpace ℂ A) →L[ℂ]
      (SphereHardySpace hm ⊗[ℂ] EuclideanSpace ℂ B)) :=
  ContinuousLinearMap.sub (R := ℂ) (R₂ := ℂ) (σ₁₂ := RingHom.id ℂ)
    (M := SphereHardySpace hm ⊗[ℂ] EuclideanSpace ℂ A)
    (M₂ := SphereHardySpace hm ⊗[ℂ] EuclideanSpace ℂ B)

attribute [local instance] sphereTensorMapSub

theorem sphereTensorToeplitz_comp_sub_compact (hm : 0 < m)
    (F : C(ComplexUnitSphere m, Matrix I J ℂ))
    (G : C(ComplexUnitSphere m, Matrix J K ℂ)) :
    IsCompactOperator
      ((sphereTensorToeplitz hm F).comp (sphereTensorToeplitz hm G) -
        sphereTensorToeplitz hm
          (⟨fun z => F z * G z, F.continuous.matrix_mul G.continuous⟩ :
            C(ComplexUnitSphere m, Matrix I K ℂ))) := by
  let P : C(ComplexUnitSphere m, Matrix I K ℂ) :=
    ⟨fun z => F z * G z, F.continuous.matrix_mul G.continuous⟩
  let D := (sphereMatrixToeplitz hm F).comp (sphereMatrixToeplitz hm G) - sphereMatrixToeplitz hm P
  have hd : IsCompactOperator D := sphereMatrixToeplitz_comp_sub_compact hm F G
  have he :
      (fun x => ((sphereTensorToeplitz hm F).comp (sphereTensorToeplitz hm G) -
        sphereTensorToeplitz hm P) x) =
      (sphereTensorCoordinates hm I).symm ∘ D ∘ sphereTensorCoordinates hm K := by
    funext x
    change (sphereTensorCoordinates hm I).symm
        (sphereMatrixToeplitz hm F ((sphereTensorCoordinates hm J)
          ((sphereTensorCoordinates hm J).symm
            (sphereMatrixToeplitz hm G (sphereTensorCoordinates hm K x))))) -
      (sphereTensorCoordinates hm I).symm (sphereMatrixToeplitz hm P (sphereTensorCoordinates hm K x)) =
      (sphereTensorCoordinates hm I).symm
        (sphereMatrixToeplitz hm F (sphereMatrixToeplitz hm G (sphereTensorCoordinates hm K x)) -
          sphereMatrixToeplitz hm P (sphereTensorCoordinates hm K x))
    rw [ContinuousLinearEquiv.apply_symm_apply, map_sub]
  change IsCompactOperator (fun x => ((sphereTensorToeplitz hm F).comp (sphereTensorToeplitz hm G) -
    sphereTensorToeplitz hm P) x)
  rw [he]
  exact (hd.comp_clm (sphereTensorCoordinates hm K).toContinuousLinearMap).clm_comp
    (sphereTensorCoordinates hm I).symm.toContinuousLinearMap

end CriticalEmbedding.NewBatch04
