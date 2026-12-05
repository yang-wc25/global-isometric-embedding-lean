import CriticalEmbedding.NewBatch09.Normal.HessianPair
import CriticalEmbedding.NewBatch09.Normal.NormalStrainJets
import CriticalEmbedding.NewBatch09.Normal.ChartNormalStrain
import Mathlib.Analysis.Normed.Operator.Mul

/-! Independent checks of the complete tensor, its sign and its hypotheses. -/

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace

namespace CriticalEmbedding.NewBatch09

/-- The Hessian pairing of two unit real vectors has the negative factor two
in the normal mixed tensor. These are the nonzero Hessian and normal entries
at the origin of the parabola with normal field $(-t,1)$. -/
theorem normal_hessian_sign_at_unit :
    ((-2 : ℝ) • normalHessianPair (1 : ℝ) (ContinuousLinearMap.mul ℝ ℝ)) 1 1 = -2 := by
  norm_num

/-- The zero value of the field N(t)=t is normal at the origin of the
straight curve F(t)=t. Its actual mixed derivative Gram there is two. -/
theorem normal_value_at_one_point_insufficient :
    ((id : ℝ → ℝ) 0) ∈ (LinearMap.range (fderiv ℝ (id : ℝ → ℝ) 0).toLinearMap)ᗮ ∧
      let D := fderiv ℝ (id : ℝ → ℝ) 0
      orderedGram D D 1 1 + orderedGram D D 1 1 = 2 := by
  constructor
  · exact Submodule.zero_mem _
  · norm_num [orderedGram_apply]

/-- Velocities of Fbar(t)=(t,0), N(t)=(0,t) and Werr(t)=(0,t).
The comparison mixed tensor vanishes, while both the historical mixed
tensor and the quadratic self-Gram are nonzero. -/
theorem normal_history_and_self_gram_survive :
    let A := ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    let B := ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    orderedGram A B 1 1 + orderedGram B A 1 1 = 0 ∧
      orderedGram (A + B) B 1 1 + orderedGram B (A + B) 1 1 = 2 ∧
      orderedGram B B 1 1 = 1 := by
  dsimp only
  simp only [orderedGram_apply, add_apply,
    ContinuousLinearMap.toSpanSingleton_apply_one, inner_add_left, inner_add_right,
    EuclideanSpace.inner_single_left]
  norm_num [PiLp.single_apply]

#check @Installation.NormalStrain.mixed_terms_hessian
#check @normalHessianPair_apply
#check @normalMixedTensor_eqOn_hessian
#check @normalMixedTensor_jet_le
#check @normalMixedTensor_weighted_jet_le
#check @chartLinearStrain_eqOn_normalMixed
#check @chartLinearStrain_normal_weighted_jet_le

#print axioms Installation.NormalStrain.mixed_terms_hessian
#print axioms normalHessianPair
#print axioms normalHessianPair_apply
#print axioms norm_normalHessianPair_le_one
#print axioms normalMixedTensor
#print axioms normalMixedTensor_eqOn_hessian
#print axioms normalMixedTensor_jet_le
#print axioms normalMixedTensor_weighted_jet_le
#print axioms normalField_chart_mem_orthogonal
#print axioms chartLinearStrain_eqOn_normalMixed
#print axioms chartLinearStrain_jet_eq
#print axioms chartLinearStrain_normal_jet_le
#print axioms chartLinearStrain_normal_weighted_jet_le
#print axioms normal_hessian_sign_at_unit
#print axioms normal_value_at_one_point_insufficient
#print axioms normal_history_and_self_gram_survive

end CriticalEmbedding.NewBatch09
