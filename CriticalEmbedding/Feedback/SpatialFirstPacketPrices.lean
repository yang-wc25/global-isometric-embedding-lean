import CriticalEmbedding.Feedback.SpatialBookPrefix
import CriticalEmbedding.Feedback.SpatialMeanFloor

/-!
# Actual first-packet prices under the initial reserve

Only the zeroth mean comparison slot pays the residual of the four zero
weights. Its price is already included in both the four-field account
and the total comparison price of the elected transfer block.
-/

noncomputable section
open Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal BigOperators

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {idx J S F M : Type*} {n q : ℕ} [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]

theorem spatial_first_packet_prices
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag)
    (plan : SpatialGridPriceBook) (initial : 1 ≤ ((plan.seed 0).meanError 0:ℝ)) :
    let grade := fun k : ℕ ↦ Checks.outputGrade (blockExponent (k+1))
    let book := fun k ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry k
      (grade k) (plan.inverse k) (plan.seed k)
    let K : ℕ → Fin 4 → ℝ≥0 := fun k ↦ Fin.cases (plan.primaryK k) (fun i ↦ (book k i).1.toNNReal)
    let fee : ℕ → Fin 4 → ℝ≥0 := fun k ↦ Fin.cases (plan.primaryFee k) (fun i ↦ (book k i).2.toNNReal)
    1 ≤ (fee 0 1:ℝ) ∧
      (4:ℝ)*1 ≤ (quarticBlockComparisonPrice (grade 0) (K 0) (fee 0):ℝ) := by
  intro grade book K fee
  have paid : ((plan.seed 0).meanError 0:ℝ) ≤ (fee 0 1:ℝ) :=
    (spatialFeedbackPrices_pays_means (q:=q) j dual basis ag geometry 0 (grade 0)
      (plan.inverse 0) (plan.seed 0) 0).2
  have second := initial.trans paid
  have unit : (1:ℝ≥0) ≤ fee 0 1 := by exact_mod_cast second
  have single : fee 0 1 ≤ ∑ i, fee 0 i :=
    Finset.single_le_sum (f:=fee 0) (fun _ _ => bot_le) (Finset.mem_univ _)
  have comparison : (4:ℝ≥0)*1 ≤ quarticBlockComparisonPrice (grade 0) (K 0) (fee 0) := by
    unfold quarticBlockComparisonPrice
    exact (mul_le_mul_of_nonneg_left (unit.trans single) (by positivity)).trans
      (le_add_of_nonneg_right bot_le)
  exact ⟨second,by exact_mod_cast comparison⟩

end CriticalEmbedding.Convergence
end
