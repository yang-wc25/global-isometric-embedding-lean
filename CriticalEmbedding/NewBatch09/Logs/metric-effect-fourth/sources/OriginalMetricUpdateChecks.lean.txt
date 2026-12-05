import CriticalEmbedding.NewBatch09.Normal.FrameMetricUpdateBudget

/-! Independent consumers of the original metric update for the same generated field. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch09

/-- At the origin of the parabolic cylinder from the accompanying audit, the
actual, historical and normal derivatives all send the direction `-∂t` to the
first unit ambient vector. The divided residual difference retains both cross
orders and its self-Gram has coefficient one, also when the metric value varies. -/
example (g₀ : ℝ) :
    let A := ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    let H := fun L : ℝ →L[ℝ] E 3 => (g₀ - orderedGram L L 1 1) / (2 : ℝ)^2
    let changeH := H (A + (2 : ℝ) • A) - H A
    let history := orderedGram A A 1 1 + orderedGram A A 1 1
    let selfGram := orderedGram A A 1 1
    changeH - 1 + history = -selfGram ∧ changeH - 1 ≠ -selfGram ∧
      changeH - 1 + history ≠ -(2 : ℝ)^2 * selfGram := by
  dsimp only
  set A : ℝ →L[ℝ] E 3 :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hunit : inner ℝ (A 1) (A 1) = 1 := by
    simp [A]
  have hold : orderedGram A A 1 1 = 1 := hunit
  have hnew : orderedGram (A + (2 : ℝ) • A) (A + (2 : ℝ) • A) 1 1 = 9 := by
    change inner ℝ (A 1 + (2 : ℝ) • A 1) (A 1 + (2 : ℝ) • A 1) = 9
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hunit]
    norm_num
  rw [hnew, hold]
  constructor
  · ring
  constructor <;> intro h <;> linarith

#check @inImage_originalResidual_update_eq
#check @inImage_originalResidual_update_jetBudget
#check @inImage_frame_originalResidual_update_jetBudget

#print axioms CriticalEmbedding.Correction.Phase1.normalized_actual_metric_transfer
#print axioms CriticalEmbedding.Convergence.chartHistoryTensor
#print axioms velocity_selfGram_jetBudget
#print axioms inImage_originalResidual_update_eq
#print axioms inImage_originalResidual_update_jetBudget
#print axioms inImage_frame_originalResidual_update_jetBudget

end CriticalEmbedding.NewBatch09
