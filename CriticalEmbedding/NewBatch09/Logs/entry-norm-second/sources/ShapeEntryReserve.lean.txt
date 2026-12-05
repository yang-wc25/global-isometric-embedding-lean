import CriticalEmbedding.NewBatch09.Normal.BilinearEntryLower
import CriticalEmbedding.Installation.FirstJetClass

/-! The faithful ordered-entry reading preserves the genuine numerical
lower floor of the original bilinear synthesis operator. -/

noncomputable section

namespace CriticalEmbedding.NewBatch09

open Installation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000

private local instance dualNorm (n : ℕ) : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance dualSpace (n : ℕ) : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance formNorm (n : ℕ) : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace (n : ℕ) : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance

/-- Passing from the actual operator-norm tensor to its complete Euclidean
entry array preserves the same lower floor and prices the upper bound by
the square root of the dimension. No positivity or injectivity is added. -/
theorem bilinearEntries_comp_mem_firstJets
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (n : ℕ) (S : D →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ) (B a : ℝ)
    (hS : S ∈ FirstJetClass.firstJets B a) :
    (bilinearEntries n).comp S ∈ FirstJetClass.firstJets (Real.sqrt (n : ℝ) * B) a := by
  constructor
  · calc
      _ ≤ ‖bilinearEntries n‖ * ‖S‖ := (bilinearEntries n).opNorm_comp_le S
      _ = Real.sqrt (n : ℝ) * ‖S‖ := by rw [norm_bilinearEntries]
      _ ≤ Real.sqrt (n : ℝ) * B := mul_le_mul_of_nonneg_left hS.1 (Real.sqrt_nonneg _)
  · intro v
    exact (hS.2 v).trans (norm_le_bilinearEntries n (S v))

end CriticalEmbedding.NewBatch09
