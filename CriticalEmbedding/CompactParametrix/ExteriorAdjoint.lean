module

public import CriticalEmbedding.CompactParametrix.ExteriorMatrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The actual creation and contraction operators become adjoints on the complex
Euclidean blade-coordinate Hilbert space. -/

@[expose] public noncomputable section

namespace CriticalEmbedding.CompactParametrix

/-- Transport through the genuine blade coordinates preserves the coefficient matrix. -/
theorem exteriorHilbertOperator_toMatrix {m : ℕ}
    (A : Module.End ℂ (ExteriorAlgebra ℂ (Fin m → ℂ))) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Finset (Fin m)) ℂ).toBasis
        (EuclideanSpace.basisFun (Finset (Fin m)) ℂ).toBasis
        (exteriorHilbertOperator A).toLinearMap =
      LinearMap.toMatrix (exteriorBladeBasis m) (exteriorBladeBasis m) A := by
  ext s t : 1
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  change (exteriorHilbertOperator A (EuclideanSpace.single t 1)) s =
    (exteriorBladeBasis m).repr (A (exteriorBladeBasis m t)) s
  calc
    _ = exteriorHilbertEquiv m (A (exteriorBladeBasis m t)) s := by
      rw [← exteriorHilbertEquiv_basis, exteriorHilbertOperator_apply_equiv]
    _ = _ := rfl

/-- An actual conjugate-transpose coefficient identity gives the genuine Hilbert adjoint. -/
theorem exteriorHilbertOperator_adjoint_of_toMatrix {m : ℕ}
    (A B : Module.End ℂ (ExteriorAlgebra ℂ (Fin m → ℂ)))
    (h : LinearMap.toMatrix (exteriorBladeBasis m) (exteriorBladeBasis m) B =
      (LinearMap.toMatrix (exteriorBladeBasis m) (exteriorBladeBasis m) A).conjTranspose) :
    ContinuousLinearMap.adjoint (exteriorHilbertOperator A) = exteriorHilbertOperator B := by
  apply ContinuousLinearMap.coe_injective
  apply (LinearMap.toMatrix (EuclideanSpace.basisFun (Finset (Fin m)) ℂ).toBasis
    (EuclideanSpace.basisFun (Finset (Fin m)) ℂ).toBasis).injective
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Finset (Fin m)) ℂ).toBasis
      (EuclideanSpace.basisFun (Finset (Fin m)) ℂ).toBasis
      (LinearMap.adjoint (exteriorHilbertOperator A).toLinearMap) = _
  rw [LinearMap.toMatrix_adjoint, exteriorHilbertOperator_toMatrix,
    exteriorHilbertOperator_toMatrix, h]

/-- Left wedge by a coordinate vector has the given coordinate contraction as its adjoint. -/
theorem exteriorHilbertOperator_adjoint_creation {m : ℕ} (j : Fin m) :
    ContinuousLinearMap.adjoint (exteriorHilbertOperator
      (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ ((Pi.single j (1 : ℂ)) : Fin m → ℂ)))) =
      exteriorHilbertOperator
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin m → ℂ)))
          (LinearMap.proj j)) :=
  exteriorHilbertOperator_adjoint_of_toMatrix _ _
    (exteriorContract_toMatrix_eq_wedge_conjTranspose j)

end CriticalEmbedding.CompactParametrix
