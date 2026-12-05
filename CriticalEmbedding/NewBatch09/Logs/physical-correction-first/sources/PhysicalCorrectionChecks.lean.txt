import CriticalEmbedding.NewBatch09.Normal.PlacedPhysicalCorrection

/-! Full physical correction interfaces and concrete scale and coordinate readings. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch09

open Convergence.Smoothing

/-- For the actual family of line maps with slope μ, the old map at zero has
zero Gram. The signed residual change at μ=2 is -4. Testing a second nonzero
error also distinguishes the raw and divided scales. -/
example (g : ℝ) :
    let R := fun μ : ℝ => g - (fderiv ℝ (ContinuousLinearMap.toSpanSingleton ℝ μ) 0 1) ^ 2
    let change := fun μ : ℝ => R μ - R 0
    let err := fun μ t : ℝ => (μ ^ 2)⁻¹ * change μ - t
    let raw := fun μ t : ℝ => change μ - μ ^ 2 * t
    change 2 = -4 ∧ err 2 (-1) = 0 ∧ raw 2 (-1) = 0 ∧
      err 2 (-2) = 1 ∧ raw 2 (-2) = 4 ∧ err 0 (-1) = 1 ∧ raw 0 (-1) = 0 := by
  dsimp only
  have hd (μ : ℝ) : fderiv ℝ (ContinuousLinearMap.toSpanSingleton ℝ μ) 0 1 = μ := by
    rw [(ContinuousLinearMap.toSpanSingleton ℝ μ).fderiv]
    exact one_smul ℝ μ
  simp only [hd]
  have h (μ : ℝ) : (g - μ ^ 2) - (g - (0 : ℝ) ^ 2) = -(μ ^ 2) := by ring
  simp only [h]
  norm_num

/-- The inverse coordinate dilation with slope two acts in both slots of the
same positive bilinear form. Its unit-vector reading rises from one to four. -/
example :
    let B := nativeRealInner ℝ
    let A := ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ)
    B 1 1 = 1 ∧ B.bilinearComp A A 1 1 = 4 := by
  change (1 : ℝ) * 1 = 1 ∧ (1 * 2 : ℝ) * (1 * 2) = 4
  norm_num

set_option pp.deepTerms true
set_option pp.maxSteps 100000

#check @chartTensorField_normalizedOriginalMetricChange
#check @chartTensorField_eventuallyEq_zero_off_carrier
#check @chartSourceTensor_change_weightedJetBound_target
#check @originalResidual_change_weightedJetBound_of_divided
#check @chartSourceTensor_originalResidual_physical_budget

#print axioms CriticalEmbedding.Convergence.Smoothing.chartTensorField_sub
#print axioms _root_.ContinuousLinearEquiv.iteratedFDeriv_comp_left
#print axioms chartHistoryTensor_update_jets_off_tsupport
#print axioms chartSourceTensor_contMDiff_of_support_buffer
#print axioms chartSourceIndicator_originalMetricChange_weightedJetBound
#print axioms chartTensorField_normalizedOriginalMetricChange
#print axioms chartTensorField_eventuallyEq_zero_off_carrier
#print axioms chartSourceTensor_change_weightedJetBound_target
#print axioms originalResidual_change_weightedJetBound_of_divided
#print axioms chartSourceTensor_originalResidual_physical_budget

end CriticalEmbedding.NewBatch09
