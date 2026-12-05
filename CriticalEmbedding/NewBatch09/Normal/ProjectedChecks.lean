import CriticalEmbedding.NewBatch09.Normal.ProjectedHessianPair
import CriticalEmbedding.NewBatch09.Normal.ProjectedNormalStrain
import CriticalEmbedding.NewBatch09.Normal.InitialShapeStrain

/-! Independent checks of both slots of the true projected Hessian, the
regularity of its field and the quantifier order of the initial radius. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch09

/-- A tangential entry of the actual Hessian disappears under the
projection made from the derivative of the same map at the same point. -/
theorem projected_native_tangential_entry {n p : ℕ} (F : E n → E p) (x v w : E n)
    (h : fderiv ℝ (fderiv ℝ F) x v w ∈ LinearMap.range (fderiv ℝ F x).toLinearMap) :
    Installation.nativeSecondFormArray F x v w = 0 := by
  change (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ.starProjection
    (fderiv ℝ (fderiv ℝ F) x v w) = 0
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr h,
    sub_self]

/-- A normal entry of the same actual Hessian survives the projection,
including its sign and the specified order of the two input directions. -/
theorem projected_native_normal_entry {n p : ℕ} (F : E n → E p) (x v w : E n)
    (h : fderiv ℝ (fderiv ℝ F) x v w ∈ (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ) :
    Installation.nativeSecondFormArray F x v w = fderiv ℝ (fderiv ℝ F) x v w := by
  change (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ.starProjection
    (fderiv ℝ (fderiv ℝ F) x v w) = _
  exact Submodule.starProjection_eq_self_iff.mpr h

#check @normalHessianPair_nativeSecondFormArray
#check @contDiffOn_nativeSecondFormArray_of_immersion
#check @normalMixedTensor_eqOn_projectedHessian
#check @normalMixedTensor_projected_jet_le
#check @normalMixedTensor_projected_weighted_jet_le
#check @Installation.exists_finite_native_initial_shape_radius
#check @exists_finite_native_initial_normal_strain_radius

#print axioms normalHessianPair_nativeSecondFormArray
#print axioms contDiffOn_nativeSecondFormArray_of_immersion
#print axioms normalMixedTensor_eqOn_projectedHessian
#print axioms normalMixedTensor_projected_jet_le
#print axioms normalMixedTensor_projected_weighted_jet_le
#print axioms Installation.nativeSecondFormArray_eq_scaled
#print axioms Installation.exists_finite_native_initial_shape_radius
#print axioms exists_finite_native_initial_normal_strain_radius
#print axioms projected_native_tangential_entry
#print axioms projected_native_normal_entry

end CriticalEmbedding.NewBatch09
