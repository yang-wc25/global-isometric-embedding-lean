import CriticalEmbedding.NewBatch09.Normal.LocalShapeRegularity
import CriticalEmbedding.NewBatch09.Normal.LocalNormalStrain
import CriticalEmbedding.NewBatch09.Normal.InitialWeightedStrain

/-! Independent checks of the local immersion and finite weighted grade. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch09

/-- The original weighted-jet predicate keeps its nonnegative budget even
when there are no material points, at any grade and any positive width. -/
theorem weighted_normal_empty_window {n p : ℕ} (J : ℕ)
    (δ : {r : ℝ // 0 < r}) (Z : E n → E p) (B : ℝ) :
    Installation.WeightedJetBound J δ ∅ Z B ↔ 0 ≤ B := by
  simp [Installation.WeightedJetBound]

#check @GlobalEmbedding.Paper.smooth_normed_frame_normal_projection
#check @Installation.WeightedJetBound
#check @contDiffOn_nativeSecondFormArray_of_injective_fderiv
#check @normalMixedTensor_projected_jet_le_of_immersion
#check @normalMixedTensor_projected_weighted_jet_le_of_immersion
#check @exists_finite_native_initial_weighted_normal_strain_radius

#print axioms GlobalEmbedding.Paper.smooth_normed_frame_normal_projection
#print axioms Installation.WeightedJetBound
#print axioms Nat.sum_range_choose
#print axioms contDiffOn_nativeSecondFormArray_of_injective_fderiv
#print axioms normalMixedTensor_projected_jet_le_of_immersion
#print axioms normalMixedTensor_projected_weighted_jet_le_of_immersion
#print axioms exists_finite_native_initial_weighted_normal_strain_radius
#print axioms weighted_normal_empty_window

end CriticalEmbedding.NewBatch09
