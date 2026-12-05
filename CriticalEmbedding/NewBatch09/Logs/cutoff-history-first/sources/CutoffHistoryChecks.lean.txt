import CriticalEmbedding.NewBatch09.Normal.ClosedObservationCutoff
import CriticalEmbedding.NewBatch09.Normal.CutoffSmoothingHistory
import CriticalEmbedding.NewBatch09.Normal.ComparisonGermInvariance

/-! Independent checks of a shared chart cutoff and the actual zero-forcing identities. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 120000

namespace CriticalEmbedding.NewBatch09

/-- The Gaussian takes values in [0,1] and is one at zero. Every open
ball about zero nevertheless contains a point where it is strictly smaller. -/
example : (∀ x : ℝ, Real.exp (-(x^2)) ∈ Set.Icc (0 : ℝ) 1) ∧
    Real.exp (-((0 : ℝ)^2)) = 1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ x ∈ Metric.ball (0 : ℝ) ε, Real.exp (-(x^2)) < 1 := by
  refine ⟨fun x => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))⟩,
    by norm_num, ?_⟩
  intro ε hε
  have hp : 0 < ε / 2 := by positivity
  refine ⟨ε / 2, ?_, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_pos hp))⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp]
  linarith

/-- With identically zero forcing, the comparisons may differ everywhere.
The actual generated coefficient and the displacement still agree globally. -/
example {n p q : ℕ} (μ : ℝ) (F₁ F₂ : E n → E p) (U : Fin q → E n → E p)
    (W : E n → E n →L[ℝ] E n →L[ℝ] ℝ) (hW : ∀ x, W x = 0) :
    inImageNormalCoefficient μ F₁ U W = inImageNormalCoefficient μ F₂ U W ∧
      inImageNormalDisplacement μ F₁ U W = inImageNormalDisplacement μ F₂ U W :=
  inImageNormalCoefficient_displacement_eq_of_comparison_germs μ F₁ F₂ U W
    (fun x hx => False.elim (hx (hW x)))

#check @exists_chartObservation_cutoff
#check @cutoffCoordinateInput_history_endpoints
#check @cutoffChartSmoothing_history_data
#check @inImageNormalCoefficient_displacement_eq_of_comparison_germs

#print axioms _root_.exists_contMDiffMap_zero_one_nhds_of_isClosed
#print axioms CriticalEmbedding.Convergence.Smoothing.cutoffCoordinateInput_contDiff
#print axioms CriticalEmbedding.Convergence.Smoothing.chartSmoothing_contMDiff
#print axioms inImageNormalCoefficient_eq_zero_of_forcing_eq_zero
#print axioms exists_chartObservation_cutoff
#print axioms cutoffCoordinateInput_history_endpoints
#print axioms cutoffChartSmoothing_history_data
#print axioms inImageNormalCoefficient_displacement_eq_of_comparison_germs

end CriticalEmbedding.NewBatch09
