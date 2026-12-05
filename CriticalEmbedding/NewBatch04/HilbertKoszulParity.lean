module

public import CriticalEmbedding.NewBatch04.HilbertVacuum
public import CriticalEmbedding.CompactParametrix.ExteriorScalar

/-! Exterior grading on the complete Hardy–Koszul tensor space. -/

@[expose] public section
noncomputable section

namespace CriticalEmbedding.NewBatch04

open scoped TensorProduct
open CriticalEmbedding.CompactParametrix

attribute [local instance] hardyKoszulSpace_complete

private abbrev parityAction (m : ℕ) :=
  ExteriorAlgebra.map (-(LinearMap.id : Module.End ℂ (Fin m → ℂ)))

private abbrev parityFiber (m : ℕ) :=
  exteriorHilbertOperator (parityAction m).toLinearMap

/-- The identity on Hardy coefficients tensored with the actual exterior sign action. -/
def hilbertKoszulParity (m : ℕ) : HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m :=
  TensorProduct.mapL (ContinuousLinearMap.id ℂ (HardySpace m))
    (exteriorHilbertOperator
      (ExteriorAlgebra.map (-(LinearMap.id : Module.End ℂ (Fin m → ℂ)))).toLinearMap)

private theorem parityAction_blade {m : ℕ} (s : Finset (Fin m)) :
    parityAction m (exteriorBladeBasis m s) = (-1 : ℂ) ^ s.card • exteriorBladeBasis m s := by
  let t := Set.powersetCard.ofCard (s := s) rfl
  let b := Pi.basisFun ℂ (Fin m)
  have hb : exteriorBladeBasis m s = (b.exteriorPower s.card t : ExteriorFiber m) :=
    ExteriorAlgebra.basis_eq_coe_basis b t
  rw [hb]
  change ExteriorAlgebra.map (-(LinearMap.id : Module.End ℂ (Fin m → ℂ))) _ = _
  rw [← exteriorPower.coe_map, exteriorPower_map_neg_id]
  rfl

private theorem parityFiber_adjoint (m : ℕ) : (parityFiber m).adjoint = parityFiber m := by
  apply exteriorHilbertOperator_adjoint_of_toMatrix
  have hd : LinearMap.toMatrix (exteriorBladeBasis m) (exteriorBladeBasis m)
      (parityAction m).toLinearMap = Matrix.diagonal (fun s => (-1 : ℂ) ^ s.card) := by
    ext s t
    rw [LinearMap.toMatrix_apply]
    change ((exteriorBladeBasis m).repr (parityAction m (exteriorBladeBasis m t))) s = _
    rw [parityAction_blade, map_smul, Module.Basis.repr_self, Finsupp.smul_single_one,
      Finsupp.single_eq_pi_single, Matrix.diagonal_apply, Pi.single_apply]
    split_ifs with h
    · subst t
      rfl
    · rfl
  rw [hd, Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  simp

theorem hilbertKoszulParity_adjoint (m : ℕ) :
    (hilbertKoszulParity m).adjoint = hilbertKoszulParity m := by
  change (TensorProduct.mapL (ContinuousLinearMap.id ℂ (HardySpace m)) (parityFiber m)).adjoint = _
  rw [TensorProduct.adjoint_mapL, ContinuousLinearMap.adjoint_id, parityFiber_adjoint]
  rfl

private theorem parityFiber_square (m : ℕ) :
    (parityFiber m).comp (parityFiber m) = ContinuousLinearMap.id ℂ (ExteriorHilbert m) := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨ω, rfl⟩ := (exteriorHilbertEquiv m).surjective v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, parityFiber, exteriorHilbertOperator_apply_equiv, AlgHom.toLinearMap_apply]
  apply congrArg (exteriorHilbertEquiv m)
  change ((parityAction m).comp (parityAction m)) ω = ω
  have hneg : (-(LinearMap.id : Module.End ℂ (Fin m → ℂ))).comp (-LinearMap.id) =
      LinearMap.id := by ext v i; simp
  rw [parityAction, ExteriorAlgebra.map_comp_map, hneg, ExteriorAlgebra.map_id]
  rfl

theorem hilbertKoszulParity_square (m : ℕ) :
    (hilbertKoszulParity m).comp (hilbertKoszulParity m) =
      ContinuousLinearMap.id ℂ (HardyKoszulSpace m) := by
  change (TensorProduct.mapL (ContinuousLinearMap.id ℂ (HardySpace m)) (parityFiber m)).comp
    (TensorProduct.mapL (ContinuousLinearMap.id ℂ (HardySpace m)) (parityFiber m)) = _
  rw [← TensorProduct.mapL_comp, parityFiber_square, ContinuousLinearMap.id_comp,
    TensorProduct.mapL_id_id]

private theorem parityFiber_create {m : ℕ} (j : Fin m) :
    (parityFiber m).comp (exteriorHilbertOperator (exteriorCreate j)) =
      -((exteriorHilbertOperator (exteriorCreate j)).comp (parityFiber m)) := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨ω, rfl⟩ := (exteriorHilbertEquiv m).surjective v
  simp only [ContinuousLinearMap.comp_apply, neg_apply, parityFiber,
    exteriorHilbertOperator_apply_equiv]
  have hraw : parityAction m (exteriorCreate j ω) =
      -(exteriorCreate j (parityAction m ω)) := by
    change parityAction m (ExteriorAlgebra.ι ℂ (exteriorCoord j) * ω) =
      -(ExteriorAlgebra.ι ℂ (exteriorCoord j) * parityAction m ω)
    rw [map_mul, parityAction, ExteriorAlgebra.map_apply_ι]
    simp
  exact (congrArg (exteriorHilbertEquiv m) hraw).trans
    (map_neg (exteriorHilbertEquiv m) (exteriorCreate j (parityAction m ω)))

private theorem parityFiber_contract {m : ℕ} (j : Fin m) (v : ExteriorHilbert m) :
    parityFiber m (exteriorHilbertOperator (exteriorContract j) v) =
      -(exteriorHilbertOperator (exteriorContract j) (parityFiber m v)) := by
  have hw : (exteriorHilbertOperator (exteriorCreate j)).adjoint =
      exteriorHilbertOperator (exteriorContract j) := exteriorHilbertOperator_adjoint_creation j
  have h := congrArg (fun T : ExteriorHilbert m →L[ℂ] ExteriorHilbert m => T.adjoint)
    (parityFiber_create j)
  change ((parityFiber m).comp (exteriorHilbertOperator (exteriorCreate j))).adjoint =
    (-((exteriorHilbertOperator (exteriorCreate j)).comp (parityFiber m))).adjoint at h
  rw [map_neg, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    hw, parityFiber_adjoint] at h
  have hv := congrArg (fun T : ExteriorHilbert m →L[ℂ] ExteriorHilbert m => T v) h
  change exteriorHilbertOperator (exteriorContract j) (parityFiber m v) =
    -(parityFiber m (exteriorHilbertOperator (exteriorContract j) v)) at hv
  simpa only [neg_neg] using (congrArg Neg.neg hv).symm

theorem hilbertKoszulParity_delta (m : ℕ) :
    (hilbertKoszulParity m).comp (hilbertKoszulDelta m) =
      -((hilbertKoszulDelta m).comp (hilbertKoszulParity m)) := by
  apply ContinuousLinearMap.coe_inj.mp
  apply TensorProduct.ext'
  intro x v
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, neg_apply,
    hilbertKoszulDelta_tmul, hilbertKoszulParity, map_sum, TensorProduct.mapL_tmul,
    ContinuousLinearMap.id_apply]
  change (∑ j : Fin m, hardyShift j x ⊗ₜ[ℂ]
      parityFiber m (exteriorHilbertOperator (exteriorContract j) v)) = _
  simp only [parityFiber_contract, TensorProduct.tmul_neg, Finset.sum_neg_distrib]

theorem hilbertKoszulParity_dirac (m : ℕ) :
    (hilbertKoszulParity m).comp (hilbertKoszulDirac m) =
      -((hilbertKoszulDirac m).comp (hilbertKoszulParity m)) := by
  have hstar : (hilbertKoszulParity m).comp (hilbertKoszulDelta m).adjoint =
      -((hilbertKoszulDelta m).adjoint.comp (hilbertKoszulParity m)) := by
    rw [hilbertKoszulDelta_adjoint]
    apply ContinuousLinearMap.coe_inj.mp
    apply TensorProduct.ext'
    intro x v
    have hj (j : Fin m) : parityFiber m (exteriorHilbertOperator (exteriorCreate j) v) =
        -(exteriorHilbertOperator (exteriorCreate j) (parityFiber m v)) :=
      congrArg (fun T : ExteriorHilbert m →L[ℂ] ExteriorHilbert m => T v) (parityFiber_create j)
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, neg_apply,
      sum_apply, hilbertKoszulParity, map_sum, TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply]
    change (∑ j : Fin m, (hardyShift j).adjoint x ⊗ₜ[ℂ]
        parityFiber m (exteriorHilbertOperator (exteriorCreate j) v)) = _
    simp only [hj, TensorProduct.tmul_neg, Finset.sum_neg_distrib]
  rw [hilbertKoszulDirac, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    hilbertKoszulParity_delta, hstar]
  exact (neg_add ((hilbertKoszulDelta m).comp (hilbertKoszulParity m))
    ((hilbertKoszulDelta m).adjoint.comp (hilbertKoszulParity m))).symm

theorem hilbertKoszulParity_vacuum (m : ℕ) :
    hilbertKoszulParity m (hardyKoszulVacuum m) = hardyKoszulVacuum m := by
  simp [hilbertKoszulParity, hardyKoszulVacuum]

end CriticalEmbedding.NewBatch04
