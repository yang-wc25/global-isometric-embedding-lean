import CriticalEmbedding.NewBatch09.Normal.SmoothedMetricChangeBudget

/-! Independent checks of the actual smoothing scale and support-point germs. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch09

/-- At a singleton, two physical maps can agree in value and have different
actual velocities. Multiplication by zero also discards this discrepancy. -/
example : (fun _ : ℝ => (0 : ℝ)) = (0 : ℝ) • (id : ℝ → ℝ) ∧
    Set.EqOn (id : ℝ → ℝ) (fun _ => (0 : ℝ)) ({0} : Set ℝ) ∧
    fderiv ℝ (id : ℝ → ℝ) 0 1 ≠ fderiv ℝ (fun _ : ℝ => (0 : ℝ)) 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · funext x
    simp
  · intro x hx
    exact Set.mem_singleton_iff.mp hx
  · simp

/-- At grade one with m=1, h=1/2 and ε=1, a width ratio of one loses
one power of h. The tighter ratio h supplies exactly that missing power. -/
example : (1 : ℝ)^1 * (1/2 : ℝ)^2 > (1/2 : ℝ)^3 ∧
    (1/2 : ℝ)^1 * (1/2 : ℝ)^2 = (1/2 : ℝ)^3 := by
  norm_num

#check @chartSmoothing_history_weightedJetBound
#check @chartHistoryError_eventuallyEq
#check @chartHistoryVelocity_weightedJetBound_of_germs
#check @inImage_frame_smoothed_originalResidual_change_jetBudget

#print axioms CriticalEmbedding.Convergence.Smoothing.chartSmoothing_weighted_mom2
#print axioms CriticalEmbedding.Convergence.Smoothing.displacement_moment_cost_le_uniform
#print axioms CriticalEmbedding.Convergence.widthRatio_moment_le
#print axioms CriticalEmbedding.Correction.Phase1.smoothed_iterate_displacement_difference
#print axioms chartSmoothing_history_weightedJetBound
#print axioms chartHistoryError_eventuallyEq
#print axioms chartHistoryVelocity_weightedJetBound_of_germs
#print axioms inImage_frame_smoothed_originalResidual_change_jetBudget

end CriticalEmbedding.NewBatch09
