module

public import CriticalEmbedding.NewBatch04.HilbertKoszul

/-! The actual constant Hardy vector tensored with the exterior algebra unit. -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

open scoped TensorProduct

open CriticalEmbedding.CompactParametrix

attribute [local instance] hardyKoszulSpace_complete

/-- The vacuum in the same complete Hardy–Koszul tensor space, in every dimension. -/
def hardyKoszulVacuum (m : ℕ) : HardyKoszulSpace m :=
  lp.single 2 (0 : HardyIndex m) (1 : ℂ) ⊗ₜ[ℂ] exteriorHilbertEquiv m 1

private theorem exteriorHilbertEquiv_one (m : ℕ) :
    exteriorHilbertEquiv m (1 : ExteriorFiber m) =
      EuclideanSpace.single (∅ : Finset (Fin m)) (1 : ℂ) := by
  have h : exteriorBladeBasis m ∅ = (1 : ExteriorFiber m) := by
    change (Pi.basisFun ℂ (Fin m)).ExteriorAlgebra ∅ = _
    rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_empty)]
    simp [ExteriorAlgebra.ιMulti_family]
  rw [← h, exteriorHilbertEquiv_basis]

/-- The same exterior unit has precisely the empty-blade coordinate. -/
theorem hardyKoszulVacuum_eq_tmul_single (m : ℕ) :
    hardyKoszulVacuum m =
      lp.single 2 (0 : HardyIndex m) (1 : ℂ) ⊗ₜ[ℂ]
        EuclideanSpace.single (∅ : Finset (Fin m)) (1 : ℂ) := by
  rw [hardyKoszulVacuum, exteriorHilbertEquiv_one]

theorem norm_hardyKoszulVacuum (m : ℕ) : ‖hardyKoszulVacuum m‖ = 1 := by
  rw [hardyKoszulVacuum_eq_tmul_single, TensorProduct.norm_tmul,
    lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
  simp

theorem hilbertKoszulDelta_hardyKoszulVacuum (m : ℕ) :
    hilbertKoszulDelta m (hardyKoszulVacuum m) = 0 := by
  rw [hardyKoszulVacuum, hilbertKoszulDelta_tmul]
  apply Finset.sum_eq_zero
  intro j _
  rw [exteriorHilbertOperator_apply_equiv]
  have hj : exteriorContract j (1 : ExteriorFiber m) = 0 :=
    CliffordAlgebra.contractLeft_one (Q := (0 : QuadraticForm ℂ (Fin m → ℂ)))
      (d := LinearMap.proj j)
  rw [hj, map_zero, TensorProduct.tmul_zero]

theorem hilbertKoszulDelta_adjoint_hardyKoszulVacuum (m : ℕ) :
    (hilbertKoszulDelta m).adjoint (hardyKoszulVacuum m) = 0 := by
  rw [hilbertKoszulDelta_adjoint]
  simp only [sum_apply, hardyKoszulVacuum, TensorProduct.mapL_tmul]
  apply Finset.sum_eq_zero
  intro j _
  rw [hardyShift_adjoint_single_zero j (0 : HardyIndex m) (1 : ℂ) rfl,
    TensorProduct.zero_tmul]

theorem hilbertKoszulDirac_hardyKoszulVacuum (m : ℕ) :
    hilbertKoszulDirac m (hardyKoszulVacuum m) = 0 := by
  simp [hilbertKoszulDirac, hilbertKoszulDelta_hardyKoszulVacuum,
    hilbertKoszulDelta_adjoint_hardyKoszulVacuum]

end CriticalEmbedding.NewBatch04
