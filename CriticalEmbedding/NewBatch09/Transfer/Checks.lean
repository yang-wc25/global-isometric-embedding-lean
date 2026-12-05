import CriticalEmbedding.NewBatch09.Transfer.FiniteMaterialCharts
import CriticalEmbedding.NewBatch09.Transfer.BlockResidualBounds
import Mathlib.Analysis.Normed.Operator.Mul

/-! Independent checks for the fixed finite family of material observations. -/

noncomputable section
set_option autoImplicit false
open Manifold GlobalEmbedding.Offline

namespace CriticalEmbedding.NewBatch09

/-- A real change of coordinates with derivative three multiplies a covariant
two-tensor by nine. Using it in just one slot gives three. -/
theorem material_two_slots_regression :
    let J := (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let P := ContinuousLinearMap.mul ℝ ℝ
    P.bilinearComp J J 1 1 = 9 ∧
      P.bilinearComp J (ContinuousLinearMap.id ℝ ℝ) 1 1 = 3 := by
  dsimp only
  norm_num

/-- An empty material family incurs no transition charge at any point. -/
theorem empty_material_price {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    (e : Fin 0 → OpenPartialHomeomorph M (E n)) (x : M) :
    materialChartTensorPrice e x = 0 := by
  simp [materialChartTensorPrice]

/-- The last update before the next entrance uses the old block's price.
Its output state is precisely the next entrance, which starts the new block. -/
theorem last_operation_before_entry (entry : ℕ → ℕ) (he : StrictMono entry)
    (hz : entry 0 = 0) (r : ℕ) :
    stageIndex entry (entry (r + 1) - 1) = r ∧ stageIndex entry (entry (r + 1)) = r + 1 := by
  constructor
  · apply (stageIndex_eq_iff entry he hz _ _).2
    have hlt : entry r < entry (r + 1) := he (Nat.lt_succ_self r)
    omega
  · exact stageIndex_at_entry entry he hz (r + 1)

#check @Convergence.Smoothing.maximalTensorCoordinates_transition
#check @Endpoint.fixedChartResidualBounds_of_outgoing_estimates
#check @chartTensorField_le_material
#check @chartBilinCoefficient_le_material
#check @blockEntry_residualPower_bound
#check @fixedChartResidualBounds_of_material_block_estimates

#print axioms Convergence.Smoothing.chartTensorField_eq_maximalCoordinates
#print axioms Convergence.Smoothing.maximalTensorCoordinates_transition
#print axioms Convergence.Smoothing.norm_bilinearComp_same_le
#print axioms Endpoint.fixedChartResidualBounds_of_outgoing_estimates
#print axioms materialChartTensorPrice
#print axioms materialChartTensorPrice_nonneg
#print axioms chartTensorField_le_material
#print axioms chartBilinCoefficient_le_material
#print axioms blockEntry_residualPower_bound
#print axioms fixedChartResidualBounds_of_material_block_estimates
#print axioms material_two_slots_regression
#print axioms empty_material_price
#print axioms last_operation_before_entry

end CriticalEmbedding.NewBatch09
