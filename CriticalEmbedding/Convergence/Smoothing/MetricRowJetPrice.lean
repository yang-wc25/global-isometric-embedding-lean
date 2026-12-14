import CriticalEmbedding.Foundations.Phase1.MetricProjection

/-! Finite-order bounds for the weighted right inverse of a full row. -/

noncomputable section
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open Function CriticalEmbedding.Phase1

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {S₁ N₁ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁]
  [FiniteDimensional ℝ S₁] [NormedAddCommGroup N₁] [InnerProductSpace ℝ N₁] [FiniteDimensional ℝ N₁]

/-- The actual weighted right inverse and all its derivatives with respect
to the entire shape operator at this point. -/
def FullMetricRowJetPrice (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (order : ℕ) (price : ℝ)
    (F : S₁→L[ℝ] N₁) : Prop :=
  Surjective F ∧ Function.RightInverse (metricRowRightInverse metric F) F ∧
  ‖metricRowRightInverse metric F‖≤price ∧
  ∀ k≤order,‖iteratedFDeriv ℝ k (metricRowRightInverse metric : (S₁→L[ℝ] N₁)→N₁→L[ℝ] S₁) F‖≤price

#print axioms FullMetricRowJetPrice

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
