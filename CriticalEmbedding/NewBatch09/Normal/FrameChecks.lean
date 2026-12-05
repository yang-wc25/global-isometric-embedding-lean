import CriticalEmbedding.NewBatch09.Normal.FrameShapeRows
import CriticalEmbedding.NewBatch09.Normal.StrengthenedFrameShape
import CriticalEmbedding.NewBatch09.Normal.FrameNormalStrain
import CriticalEmbedding.NewBatch09.Normal.WeightedFrameStrain

/-! Independent checks of the absolute divided shape, the adjoint of the
strength map and the literal finite normal displacement. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace CriticalEmbedding.NewBatch09

private local instance checkDualNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance checkDualSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance checkFormNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance checkFormSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance

/-- An empty family produces zero actual displacement and zero normalized
mixed tensor, for every comparison map and every value of the parameter. -/
theorem empty_frame_normal_strain {n p : ℕ} (μ : ℝ) (F U : E n → E p)
    (c : E n → ℝ) (x : E n) :
    μ⁻¹ • normalMixedTensor F (fun y => ∑ _i ∈ (∅ : Finset Unit), c y • U y) x = 0 := by
  have hz : (fun y : E n => ∑ _i ∈ (∅ : Finset Unit), c y • U y) = fun _ => (0 : E p) := by
    funext y
    simp
  rw [hz]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change μ⁻¹ * (inner ℝ (fderiv ℝ F x v) (fderiv ℝ (fun _ : E n => (0 : E p)) x w) +
    inner ℝ (fderiv ℝ (fun _ : E n => (0 : E p)) x v) (fderiv ℝ F x w)) = 0
  simp

#check @Installation.DonorJets.dividedRowError
#check @normalizedNormalShapeRow
#check @normalizedNormalShapeRow_apply_eq_dividedRowError
#check @normalizedNormalShapeRow_eqOn_hessian
#check @contDiffOn_normalizedNormalShapeRow
#check @normalizedNormalShapeRow_frame_apply
#check @normalizedNormalShapeRow_selfAdjoint_frame_apply
#check @finite_normal_strain_eqOn
#check @finite_normal_strain_jet_le
#check @finite_normal_strain_weighted_jet_le
#check @finite_normal_strain_weightedJetBound

#print axioms Installation.DonorJets.dividedRowError
#print axioms CriticalEmbedding.NewBatch08.weighted_finset_sum_jet_le
#print axioms normalizedNormalShapeRow
#print axioms normalizedNormalShapeRow_apply_eq_dividedRowError
#print axioms normalizedNormalShapeRow_eqOn_hessian
#print axioms contDiffOn_normalizedNormalShapeRow
#print axioms normalizedNormalShapeRow_frame_apply
#print axioms normalizedNormalShapeRow_selfAdjoint_frame_apply
#print axioms finite_normal_strain_eqOn
#print axioms finite_normal_strain_jet_le
#print axioms finite_normal_strain_weighted_jet_le
#print axioms finite_normal_strain_weightedJetBound
#print axioms empty_frame_normal_strain

end CriticalEmbedding.NewBatch09
