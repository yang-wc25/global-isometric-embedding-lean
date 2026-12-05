import CriticalEmbedding.NewBatch09.Normal.InImageCoefficientBudgets

/-! Independent checks of the numerical input class, the same half-Gram
coefficient and its explicit whole-window weighted budget. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch09

/-- A zero row budget gives a zero coefficient budget at every grade. -/
theorem halfCoefficientJetBudget_zero_rows (J : ℕ) (a W : ℝ) :
    halfCoefficientJetBudget J a 0 W = 0 := by
  simp [halfCoefficientJetBudget]

/-- At grade zero the price retains the half factor and the inverse
reserve from the base case of the original inverse majorant. -/
theorem halfCoefficientJetBudget_grade_zero (a M W : ℝ) :
    halfCoefficientJetBudget 0 a M W =
      (1 / 2 : ℝ) * (M * (1 + (a ^ 2)⁻¹)) * W := by
  simp [halfCoefficientJetBudget, GlobalEmbedding.Continuation.slowInverseMajorant]

#check @bilinearEntries_weightedJetBound
#check @normalRowEntryMap_weightedJetBound
#check @halfCoefficientJetBudget
#check @halfCoefficientJetBudget_nonneg
#check @halfFrameCoefficient_eq_adjoint_freeGram
#check @halfFrameCoefficient_weightedJetBound
#check @inImageNormalCoefficient_weightedJetBound
#check @inImage_normal_strain_with_coefficient_budget

#print axioms CriticalEmbedding.Installation.WeightedJetBound
#print axioms CriticalEmbedding.Installation.FirstJetClass.firstJets
#print axioms GlobalEmbedding.Continuation.actual_freeGramRightInverse_slow_jets
#print axioms GlobalEmbedding.Continuation.actual_adjoint_slow_jets
#print axioms GlobalEmbedding.Paper.freeGramRightInverse_adjoint
#print axioms GlobalEmbedding.Paper.scaled_clm_apply
#print axioms bilinearEntries_weightedJetBound
#print axioms normalRowEntryMap_weightedJetBound
#print axioms halfCoefficientJetBudget
#print axioms halfCoefficientJetBudget_nonneg
#print axioms halfFrameCoefficient_eq_adjoint_freeGram
#print axioms halfFrameCoefficient_weightedJetBound
#print axioms inImageNormalCoefficient_weightedJetBound
#print axioms inImage_normal_strain_with_coefficient_budget
#print axioms halfCoefficientJetBudget_zero_rows
#print axioms halfCoefficientJetBudget_grade_zero

end CriticalEmbedding.NewBatch09
