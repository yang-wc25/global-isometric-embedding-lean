import CriticalEmbedding.NewBatch09.Normal.InImageVelocityBudgets

/-! Independent checks of the full derivative and full quadratic Gram of
the same generated position at the original positive material width. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch09

open Installation.NativeAccelerationJets

/-- The first-position-jet price gives the zeroth velocity price on the
entire zero-dimensional source at any positive width. -/
example (N : E 0 → ℝ) (δ : {r : ℝ // 0 < r}) (P : ℝ)
    (hN : JetBudget 1 δ Set.univ Set.univ N P) :
    JetBudget 0 δ Set.univ Set.univ (fderiv ℝ N) (P / (δ : ℝ)) :=
  (velocity_selfGram_jetBudget N isOpen_univ Set.Subset.rfl 0 δ hN).1

/-- Two equal nonzero velocities give four when the complete Gram is
read on the unit direction, including both ordered mixed terms. -/
example :
    orderedGram (ContinuousLinearMap.id ℝ ℝ + ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.id ℝ ℝ + ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) 1 = 4 := by
  change inner ℝ ((1 : ℝ) + 1) (1 + 1) = 4
  norm_num [real_inner_self_eq_norm_sq]

#check @inImageNormalDisplacement_frame_jetBudget
#check @velocity_selfGram_jetBudget
#check @inImage_frame_position_jetBudget
#check @inImage_frame_velocity_selfGram_jetBudgets
#check @inImage_frame_global_velocity_selfGram_jetBudgets

#print axioms CriticalEmbedding.Installation.NativeAccelerationJets.JetBudget.bilinear
#print axioms _root_.norm_iteratedFDeriv_fderiv
#print axioms inImageNormalCoefficient_weightedJetBound
#print axioms norm_orderedGram_le_one
#print axioms inImageNormalDisplacement_frame_jetBudget
#print axioms velocity_selfGram_jetBudget
#print axioms inImage_frame_position_jetBudget
#print axioms inImage_frame_velocity_selfGram_jetBudgets
#print axioms inImage_frame_global_velocity_selfGram_jetBudgets

end CriticalEmbedding.NewBatch09
