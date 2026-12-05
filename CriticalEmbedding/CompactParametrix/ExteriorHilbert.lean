module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-! Complex Euclidean coordinates for the exterior algebra on a finite ordered
coordinate basis. The Euclidean target supplies the inner product for operators
transported from that algebra. -/

@[expose] public noncomputable section

namespace CriticalEmbedding.CompactParametrix

/-- One complex coordinate for each ordered exterior basis blade. -/
abbrev ExteriorHilbert (m : ℕ) := EuclideanSpace ℂ (Finset (Fin m))

/-- The basis of actual blades in the exterior algebra of the coordinate space. -/
def exteriorBladeBasis (m : ℕ) :
    Module.Basis (Finset (Fin m)) ℂ (ExteriorAlgebra ℂ (Fin m → ℂ)) :=
  (Pi.basisFun ℂ (Fin m)).ExteriorAlgebra

/-- Express exterior-algebra elements in their blade coordinates with the Euclidean norm. -/
def exteriorHilbertEquiv (m : ℕ) :
    ExteriorAlgebra ℂ (Fin m → ℂ) ≃ₗ[ℂ] ExteriorHilbert m :=
  (exteriorBladeBasis m).equivFun.trans (WithLp.linearEquiv 2 ℂ _).symm

@[simp] theorem exteriorHilbertEquiv_basis (m : ℕ) (s : Finset (Fin m)) :
    exteriorHilbertEquiv m (exteriorBladeBasis m s) = EuclideanSpace.single s 1 := by
  apply (WithLp.linearEquiv 2 ℂ (Finset (Fin m) → ℂ)).injective
  change (exteriorBladeBasis m).equivFun (exteriorBladeBasis m s) = Pi.single s 1
  funext t
  simp [Pi.single_apply, eq_comm]

/-- Transport an operator on the exterior algebra to its finite-dimensional Hilbert space. -/
def exteriorHilbertOperator {m : ℕ} (A : Module.End ℂ (ExteriorAlgebra ℂ (Fin m → ℂ))) :
    ExteriorHilbert m →L[ℂ] ExteriorHilbert m :=
  LinearMap.toContinuousLinearMap ((exteriorHilbertEquiv m).arrowCongr (exteriorHilbertEquiv m) A)

@[simp] theorem exteriorHilbertOperator_apply_equiv {m : ℕ}
    (A : Module.End ℂ (ExteriorAlgebra ℂ (Fin m → ℂ)))
    (ω : ExteriorAlgebra ℂ (Fin m → ℂ)) :
    exteriorHilbertOperator A (exteriorHilbertEquiv m ω) = exteriorHilbertEquiv m (A ω) := by
  change exteriorHilbertEquiv m (A ((exteriorHilbertEquiv m).symm (exteriorHilbertEquiv m ω))) = _
  rw [LinearEquiv.symm_apply_apply]

end CriticalEmbedding.CompactParametrix
