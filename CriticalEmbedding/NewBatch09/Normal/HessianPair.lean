import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Contraction of an ambient Hessian against a normal vector, as a
continuous bilinear operator on the full Hessian and vector spaces.
Both coordinate slots remain available in the resulting tensor. -/

noncomputable section

namespace CriticalEmbedding.NewBatch09

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

local notation "First" => X →L[ℝ] H
local notation "Hess" => X →L[ℝ] X →L[ℝ] H
local notation "Dual" => X →L[ℝ] ℝ
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ

private local instance firstNorm : NormedAddCommGroup First := inferInstance
private local instance firstSpace : NormedSpace ℝ First := inferInstance
private local instance hessNorm : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
private local instance hessSpace : NormedSpace ℝ Hess := inferInstance
private local instance dualNorm : NormedAddCommGroup Dual := inferInstance
private local instance dualSpace : NormedSpace ℝ Dual := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance
private local instance pairedNorm : NormedAddCommGroup (Hess →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pairedSpace : NormedSpace ℝ (Hess →L[ℝ] Form) := inferInstance
private local instance operatorNorm : NormedAddCommGroup (H →L[ℝ] Hess →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Pair the ambient vector with the value of the Hessian on both tangent slots. -/
def normalHessianPair : H →L[ℝ] Hess →L[ℝ] Form :=
  ContinuousLinearMap.precompR X (ContinuousLinearMap.precompR X (innerSL ℝ (E := H)))

@[simp] theorem normalHessianPair_apply (z : H) (Q : Hess) (v w : X) :
    normalHessianPair z Q v w = inner ℝ z (Q v w) := rfl

/-- Cauchy–Schwarz and the two operator evaluations give a norm bound of one. -/
theorem norm_normalHessianPair_le_one : ‖normalHessianPair (X := X) (H := H)‖ ≤ 1 := by
  unfold normalHessianPair
  apply (ContinuousLinearMap.norm_precompR_le X _).trans
  exact (ContinuousLinearMap.norm_precompR_le X _).trans (norm_innerSL_le ℝ)

end CriticalEmbedding.NewBatch09
