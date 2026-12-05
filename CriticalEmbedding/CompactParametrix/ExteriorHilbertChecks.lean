module

import CriticalEmbedding.CompactParametrix.ExteriorAdjoint

/-! Independent consumers on the complex Euclidean coordinates of the actual blades. -/

namespace CriticalEmbedding.CompactParametrix

-- In dimension zero there is exactly one blade, indexed by the empty set.
example (s : Finset (Fin 0)) :
    exteriorHilbertEquiv 0 (exteriorBladeBasis 0 s) =
      EuclideanSpace.single (∅ : Finset (Fin 0)) (1 : ℂ) := by
  have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i _ ↦ Fin.elim0 i
  simpa only [hs] using exteriorHilbertEquiv_basis 0 s

-- Creation on the vacuum is the original degree-one generator.
example {m : ℕ} (j : Fin m) :
    exteriorHilbertOperator (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ))))
        (exteriorHilbertEquiv m 1) =
      exteriorHilbertEquiv m (ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ))) := by
  rw [exteriorHilbertOperator_apply_equiv, LinearMap.mulLeft_apply, mul_one]

-- In dimension one the coordinate generator has top degree. A second creation kills it.
example (j : Fin 1) :
    exteriorHilbertOperator (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ))))
        (exteriorHilbertEquiv 1 (ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ)))) = 0 := by
  rw [exteriorHilbertOperator_apply_equiv, LinearMap.mulLeft_apply, ExteriorAlgebra.ι_sq_zero,
    map_zero]

-- Every coordinate creation vanishes on the full ordered blade in arbitrary dimension.
example {m : ℕ} (j : Fin m) :
    exteriorHilbertOperator (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ))))
        (EuclideanSpace.single (Finset.univ : Finset (Fin m)) 1) = 0 := by
  rw [← exteriorHilbertEquiv_basis, exteriorHilbertOperator_apply_equiv,
    exteriorCreate_blade_of_mem j Finset.univ (Finset.mem_univ j), map_zero]

-- Contraction of the vacuum is zero for the original Clifford contraction.
example {m : ℕ} (j : Fin m) :
    exteriorHilbertOperator
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin m → ℂ))) (LinearMap.proj j))
        (exteriorHilbertEquiv m 1) = 0 := by
  rw [exteriorHilbertOperator_apply_equiv, CliffordAlgebra.contractLeft_one, map_zero]

-- Deleting the second generator from the ordered two-blade contributes a negative sign.
example :
    exteriorHilbertOperator
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin 2 → ℂ)))
          (LinearMap.proj (1 : Fin 2)))
        (exteriorHilbertEquiv 2
          (ExteriorAlgebra.ι ℂ (Pi.single (0 : Fin 2) (1 : ℂ)) *
           ExteriorAlgebra.ι ℂ (Pi.single (1 : Fin 2) (1 : ℂ)))) =
      -exteriorHilbertEquiv 2 (ExteriorAlgebra.ι ℂ (Pi.single (0 : Fin 2) (1 : ℂ))) := by
  rw [exteriorHilbertOperator_apply_equiv, ← map_neg]
  apply congrArg (exteriorHilbertEquiv 2)
  change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin 2 → ℂ))) _
    (CliffordAlgebra.ι _ _ * CliffordAlgebra.ι _ _) = _
  rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι]
  simp

-- The manuscript's differential contains contraction, so its adjoint uses creation.
example {m : ℕ} (j : Fin m) :
    ContinuousLinearMap.adjoint (exteriorHilbertOperator
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin m → ℂ))) (LinearMap.proj j))) =
      exteriorHilbertOperator (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ)))) := by
  rw [← exteriorHilbertOperator_adjoint_creation j, ContinuousLinearMap.adjoint_adjoint]

-- The coefficient of an actual creation operator is conjugated by complex adjunction.
example {m : ℕ} (j : Fin m) (z : ℂ) :
    ContinuousLinearMap.adjoint
        (z • exteriorHilbertOperator (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ))))) =
      star z • exteriorHilbertOperator
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin m → ℂ))) (LinearMap.proj j)) := by
  simp only [map_smulₛₗ, starRingEnd_apply, exteriorHilbertOperator_adjoint_creation]

#print axioms ExteriorHilbert
#print axioms exteriorBladeBasis
#print axioms exteriorHilbertEquiv
#print axioms exteriorHilbertEquiv_basis
#print axioms exteriorHilbertOperator
#print axioms exteriorHilbertOperator_apply_equiv
#print axioms exteriorCreate_blade_of_mem
#print axioms exteriorContract_toMatrix_eq_wedge_conjTranspose
#print axioms exteriorHilbertOperator_toMatrix
#print axioms exteriorHilbertOperator_adjoint_of_toMatrix
#print axioms exteriorHilbertOperator_adjoint_creation

end CriticalEmbedding.CompactParametrix
