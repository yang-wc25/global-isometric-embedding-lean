import CriticalEmbedding.NewBatch09.OriginalMetricGramTail
import CriticalEmbedding.NewBatch09.TargetRestrictedGram
import CriticalEmbedding.NewBatch09.TensorGramTails
import CriticalEmbedding.NewBatch09.PhysicalTensorJetTails
import CriticalEmbedding.NewBatch09.OriginalMetricJetTails

/-! Independent checks of the chart target, prescribed residual and ordered jet tails. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace CriticalEmbedding.NewBatch09

/-- With unit initial slope and one missing slope ε, both mixed terms survive. -/
theorem one_increment_gram_change (ε : ℝ) :
    let A := ContinuousLinearMap.id ℝ ℝ
    let D := ε • A
    orderedGram (A+D) (A+D) 1 1 - orderedGram A A 1 1 = 2*ε + ε^2 := by
  dsimp only
  simp [orderedGram_apply]
  ring

/-- For a positive missing slope its own quadratic contribution strictly
underestimates the change in the original Gram. -/
theorem one_increment_exceeds_own_square (ε : ℝ) (hε : 0 < ε) :
    let A := ContinuousLinearMap.id ℝ ℝ
    let D := ε • A
    ε^2 < orderedGram (A+D) (A+D) 1 1 - orderedGram A A 1 1 := by
  have h := one_increment_gram_change ε
  dsimp only at h ⊢
  rw [h]
  linarith

/-- A reference of unit slope at index zero and a single increment at index one. -/
def referenceAndOneIncrementPrice (ε : ℝ) (_k j : ℕ) : ℝ :=
  if j = 0 then 1 else if j = 1 then ε else 0

/-- At order zero the actual strip price is attained in the unit-slope
example. Stage zero retains the reference, so its augmented prefix is {0}. -/
theorem twoStage_tail_price (ε : ℝ) :
    tensorGramTailPrice (referenceAndOneIncrementPrice ε) 0 {0} {0} = 2*ε + ε^2 := by
  classical
  have allPrice : (∑' j, referenceAndOneIncrementPrice ε 1 j) = 1 + ε := by
    rw [tsum_eq_sum (s := {0, 1}) (fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [referenceAndOneIncrementPrice, hj.1, hj.2])]
    simp [referenceAndOneIncrementPrice]
  let firstTail : {i : ℕ // i ∉ ({0} : Finset ℕ)} := ⟨1, by simp⟩
  have tailPrice : (∑' i : {i : ℕ // i ∉ ({0} : Finset ℕ)}, referenceAndOneIncrementPrice ε 1 i) = ε := by
    rw [tsum_eq_single firstTail]
    · simp [firstTail, referenceAndOneIncrementPrice]
    · intro i hi
      have hzero : (i : ℕ) ≠ 0 := by simpa only [Finset.mem_singleton] using i.property
      have hone : (i : ℕ) ≠ 1 := fun heq => hi (Subtype.ext heq)
      simp [referenceAndOneIncrementPrice, hzero, hone]
  have prefixPrice : (∑ j ∈ ({0} : Finset ℕ), referenceAndOneIncrementPrice ε 1 j) = 1 := by
    simp [referenceAndOneIncrementPrice]
  unfold tensorGramTailPrice
  rw [Finset.sum_range_one]
  rw [tailPrice, allPrice, prefixPrice]
  norm_num
  ring

#check @PhysicalGramBuffer.mono_open
#check @targetRestrictedGramBuffer
#check @nativeFiniteBlocks_tensorGramSeries_inTarget
#check @originalResidual_maximalChart_tail
#check @originalResidual_finiteBlocks_chart_tail
#check @tensorGramSeries_jet_tail
#check @finiteBlocks_physicalTensorJetTails
#check @originalResidual_jet_difference
#check @finiteBlocks_originalResidualJetTails

#print axioms PhysicalGramBuffer.mono_open
#print axioms targetRestrictedGramBuffer
#print axioms nativeFiniteBlocks_tensorGramSeries_inTarget
#print axioms originalMetricChartTailPrice
#print axioms originalMetricChartTailPrice_tendsto
#print axioms originalResidual_maximalChart_tail
#print axioms originalResidual_finiteBlocks_chart_tail
#print axioms tensorGramJetPrice
#print axioms tensorGramTailPrice
#print axioms tensorGramTailPrice_tendsto
#print axioms tensorGramTailPrice_range_tendsto
#print axioms tensorGramJetPrice_summable
#print axioms tensorGramJetPrice_omitted_le
#print axioms tensorGramJet_le_explicit_price
#print axioms tensorGramJet_hasSum
#print axioms tensorGramSeries_jet_tail
#print axioms finiteBlocks_physicalTensorJetTails
#print axioms originalResidual_jet_difference
#print axioms finiteBlocks_originalResidualJetTails
#print axioms one_increment_gram_change
#print axioms one_increment_exceeds_own_square
#print axioms referenceAndOneIncrementPrice
#print axioms twoStage_tail_price

end CriticalEmbedding.NewBatch09
