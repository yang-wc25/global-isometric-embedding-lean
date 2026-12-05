module

public import CriticalEmbedding.NewBatch04.HardyDegreeInvolution
public import CriticalEmbedding.NewBatch04.HilbertKoszulParity

/-! The joint sign action on Hardy coefficients and exterior blades. -/

@[expose] public section
noncomputable section

namespace CriticalEmbedding.NewBatch04

open scoped TensorProduct
open CriticalEmbedding.CompactParametrix

attribute [local instance] hardyKoszulSpace_complete

/-- The group action changes sign on each Hardy coordinate and on each exterior generator. -/
def hilbertKoszulJointInvolution (m : ℕ) : HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m :=
  TensorProduct.mapL (hardyDegreeInvolution m)
    (exteriorHilbertOperator
      (ExteriorAlgebra.map (-(LinearMap.id : Module.End ℂ (Fin m → ℂ)))).toLinearMap)

private def hardyLift (m : ℕ) : HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m :=
  TensorProduct.mapL (hardyDegreeInvolution m) (ContinuousLinearMap.id ℂ (ExteriorHilbert m))

private theorem joint_eq_lift_parity (m : ℕ) :
    hilbertKoszulJointInvolution m = (hardyLift m).comp (hilbertKoszulParity m) := by
  rw [hardyLift, hilbertKoszulParity, ← TensorProduct.mapL_comp,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, hilbertKoszulJointInvolution]

private theorem joint_eq_parity_lift (m : ℕ) :
    hilbertKoszulJointInvolution m = (hilbertKoszulParity m).comp (hardyLift m) := by
  rw [hardyLift, hilbertKoszulParity, ← TensorProduct.mapL_comp,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, hilbertKoszulJointInvolution]

private theorem lift_adjoint (m : ℕ) : (hardyLift m).adjoint = hardyLift m := by
  rw [hardyLift, TensorProduct.adjoint_mapL, hardyDegreeInvolution_adjoint, ContinuousLinearMap.adjoint_id]

private theorem lift_square (m : ℕ) :
    (hardyLift m).comp (hardyLift m) = ContinuousLinearMap.id ℂ (HardyKoszulSpace m) := by
  rw [hardyLift, ← TensorProduct.mapL_comp, hardyDegreeInvolution_square,
    ContinuousLinearMap.id_comp, TensorProduct.mapL_id_id]

theorem hilbertKoszulJointInvolution_adjoint (m : ℕ) :
    (hilbertKoszulJointInvolution m).adjoint = hilbertKoszulJointInvolution m := by
  calc
    (hilbertKoszulJointInvolution m).adjoint = ((hardyLift m).comp (hilbertKoszulParity m)).adjoint :=
      congrArg (fun B : HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m => B.adjoint) (joint_eq_lift_parity m)
    _ = (hilbertKoszulParity m).comp (hardyLift m) := by
      rw [ContinuousLinearMap.adjoint_comp, hilbertKoszulParity_adjoint, lift_adjoint]
    _ = _ := (joint_eq_parity_lift m).symm

theorem hilbertKoszulJointInvolution_square (m : ℕ) :
    (hilbertKoszulJointInvolution m).comp (hilbertKoszulJointInvolution m) =
      ContinuousLinearMap.id ℂ (HardyKoszulSpace m) := by
  calc
    _ = ((hardyLift m).comp (hilbertKoszulParity m)).comp ((hilbertKoszulParity m).comp (hardyLift m)) :=
      congrArg₂ (fun B C : HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m => B.comp C)
        (joint_eq_lift_parity m) (joint_eq_parity_lift m)
    _ = (hardyLift m).comp (((hilbertKoszulParity m).comp (hilbertKoszulParity m)).comp (hardyLift m)) := rfl
    _ = _ := by rw [hilbertKoszulParity_square, ContinuousLinearMap.id_comp, lift_square]

theorem hilbertKoszulJointInvolution_parity (m : ℕ) :
    (hilbertKoszulJointInvolution m).comp (hilbertKoszulParity m) =
      (hilbertKoszulParity m).comp (hilbertKoszulJointInvolution m) := by
  calc
    _ = ((hilbertKoszulParity m).comp (hardyLift m)).comp (hilbertKoszulParity m) :=
      congrArg (fun B : HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m => B.comp (hilbertKoszulParity m))
        (joint_eq_parity_lift m)
    _ = (hilbertKoszulParity m).comp ((hardyLift m).comp (hilbertKoszulParity m)) := rfl
    _ = _ := by rw [← joint_eq_lift_parity]

private theorem lift_delta (m : ℕ) :
    (hardyLift m).comp (hilbertKoszulDelta m) = -((hilbertKoszulDelta m).comp (hardyLift m)) := by
  apply ContinuousLinearMap.coe_inj.mp
  apply TensorProduct.ext'
  intro x v
  have hj (j : Fin m) : hardyDegreeInvolution m (hardyShift j x) = -(hardyShift j (hardyDegreeInvolution m x)) :=
    congrArg (fun B : HardySpace m →L[ℂ] HardySpace m => B x) (hardyDegreeInvolution_shift j)
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, neg_apply,
    hilbertKoszulDelta_tmul, hardyLift, map_sum, TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply]
  simp only [hj, TensorProduct.neg_tmul, Finset.sum_neg_distrib]

theorem hilbertKoszulJointInvolution_delta (m : ℕ) :
    (hilbertKoszulJointInvolution m).comp (hilbertKoszulDelta m) =
      (hilbertKoszulDelta m).comp (hilbertKoszulJointInvolution m) := by
  apply ContinuousLinearMap.ext
  intro x
  have hg : hilbertKoszulParity m (hilbertKoszulDelta m x) = -(hilbertKoszulDelta m (hilbertKoszulParity m x)) :=
    congrArg (fun B : HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m => B x) (hilbertKoszulParity_delta m)
  have ha : hardyLift m (hilbertKoszulDelta m (hilbertKoszulParity m x)) =
      -(hilbertKoszulDelta m (hardyLift m (hilbertKoszulParity m x))) :=
    congrArg (fun B : HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m => B (hilbertKoszulParity m x)) (lift_delta m)
  simp only [joint_eq_lift_parity, ContinuousLinearMap.comp_apply, hg, map_neg, ha, neg_neg]

theorem hilbertKoszulJointInvolution_dirac (m : ℕ) :
    (hilbertKoszulJointInvolution m).comp (hilbertKoszulDirac m) =
      (hilbertKoszulDirac m).comp (hilbertKoszulJointInvolution m) := by
  have h := congrArg (fun B : HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m => B.adjoint)
    (hilbertKoszulJointInvolution_delta m)
  have hstar : (hilbertKoszulJointInvolution m).comp (hilbertKoszulDelta m).adjoint =
      (hilbertKoszulDelta m).adjoint.comp (hilbertKoszulJointInvolution m) := by
    simpa only [ContinuousLinearMap.adjoint_comp, hilbertKoszulJointInvolution_adjoint] using h.symm
  rw [hilbertKoszulDirac, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    hilbertKoszulJointInvolution_delta, hstar]

theorem hilbertKoszulJointInvolution_vacuum (m : ℕ) :
    hilbertKoszulJointInvolution m (hardyKoszulVacuum m) = hardyKoszulVacuum m := by
  rw [joint_eq_lift_parity, ContinuousLinearMap.comp_apply, hilbertKoszulParity_vacuum]
  simp [hardyLift, hardyKoszulVacuum, hardyDegreeInvolution_single, degree]

end CriticalEmbedding.NewBatch04
