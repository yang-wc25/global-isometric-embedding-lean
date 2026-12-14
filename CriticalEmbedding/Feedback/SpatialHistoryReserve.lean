import CriticalEmbedding.Feedback.SpatialHistoryQuote
import CriticalEmbedding.Feedback.SpatialMeanFloor
import CriticalEmbedding.Endpoint.InstalledQuarticEndpoint

/-!
# Paying all preceding transfer prices in the actual second fee

The lower bound for stage r uses the strictly earlier five-column
quotes. Their computed comparison and velocity prices agree with the
ones on the installed transfer blocks. Both conversions below use the
second fee of the current block, the raw metric chart price at this
block, and the same reserve index.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal BigOperators

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1

local notation "Pos" => {v : ℝ // 0 < v}

variable {Test : Type*} [Fintype Test] {n q : ℕ}
  {M idx S F J : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)

/-- The actual two tables of four prices at the output grade. -/
def stageTables (i : ℕ) (quote : StageQuote) : (Fin 4 → ℝ≥0) × (Fin 4 → ℝ≥0) :=
  let book := spatialFeedbackPrices (q:=q) j dual basis ag geometry i (samplingGrade i)
    quote.inverse quote.seed
  ⟨Fin.cases quote.primaryK (fun l ↦ (book l).1.toNNReal),
   Fin.cases quote.primaryFee (fun l ↦ (book l).2.toNNReal)⟩

/-- Take the maximum with any other lower bound requested from this
same finite history. The empty history contributes zero. -/
def historyBlockFloor (extra : HistoryFloor) : HistoryFloor :=
  fun i history ↦ max (extra i history) (∑ l : Fin i,
    let tables := stageTables (q:=q) j dual basis ag geometry l.val (history l)
    (quarticBlockComparisonPrice (samplingGrade l.val) tables.1 tables.2:ℝ) +
      (quarticBlockVelocityPrice tables.1:ℝ))

def executedTables (plan : SpatialGridPriceBook) (i : ℕ) : (Fin 4 → ℝ≥0) × (Fin 4 → ℝ≥0) :=
  stageTables (q:=q) j dual basis ag geometry i
    ⟨plan.primaryK i,plan.primaryFee i,plan.inverse i,plan.kernel i,plan.seed i⟩

/-- No unobserved block price enters the lower bound. -/
theorem historyBlockFloor_installed
    {plan : SpatialGridPriceBook} {blocks : PhysicalTransferBlocks ag}
    (extra : HistoryFloor) (r : ℕ) :
    let tables := executedTables (q:=q) j dual basis ag geometry plan
    QuarticBlockPrices blocks (fun i ↦ quarticBlockComparisonPrice
      (samplingGrade i) (tables i).1 (tables i).2) (fun i ↦ quarticBlockVelocityPrice (tables i).1) →
    historyBlockFloor (q:=q) j dual basis ag geometry extra r (plan.quoteHistory r) =
      max (extra r (plan.quoteHistory r))
        (∑ l : Fin r, (((blocks.block l.val).comparisonPrice:ℝ) + ((blocks.block l.val).velocityPrice:ℝ))) := by
  intro tables prices
  unfold historyBlockFloor
  refine congrArg (max (extra r (plan.quoteHistory r))) ?_
  apply Finset.sum_congr rfl
  intro l _
  rw [(prices l.val).2.2.1,(prices l.val).2.2.2] <;> rfl

/-- The full error price for weight two pays both conversions at the
very same reserve index. No new calibration is performed. -/
theorem MeanReserve.executed_second_fee
    {plan : SpatialGridPriceBook} {k r : ℕ} {raw metric : Pos}
    (reserved : MeanReserve n r k raw metric (plan.seed r)) :
    let fee := (executedTables (q:=q) j dual basis ag geometry plan r).2
    (k:ℝ) ≤ (fee 1:ℝ)/(raw:ℝ)/(((n:ℝ)+1)^2) ∧
    (k:ℝ) ≤ (fee 1:ℝ)/(raw:ℝ)/((metric:ℝ)^2) := by
  intro fee
  have paid : ((plan.seed r).meanError 0:ℝ) ≤ (fee 1:ℝ) :=
    (spatialFeedbackPrices_pays_means (q:=q) j dual basis ag geometry r
      (samplingGrade r) (plan.inverse r) (plan.seed r) 0).2
  obtain ⟨_,_,_,_,_,coordinates,physical⟩ := reserved
  have charged := div_le_div_of_nonneg_right paid raw.2.le
  exact ⟨coordinates.trans (div_le_div_of_nonneg_right charged (sq_nonneg _)),
    physical.trans (div_le_div_of_nonneg_right charged (sq_nonneg _))⟩

/-- The measured second fee at r pays every strictly earlier price in
aggregate. This inequality covers advances only. It gives no bound on
an unknown number of same-block returns. -/
theorem HistoryModeEntry.pays_previous_blocks
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test}
    {minimum : ℕ → ℝ} {raw : ℕ → Pos} {metric : Pos} {rule : HistoryTariff Test}
    {extra : HistoryFloor} {plan : SpatialGridPriceBook} {r : ℕ} {blocks : PhysicalTransferBlocks ag}
    (paid : HistoryModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      rule (historyBlockFloor (q:=q) j dual basis ag geometry extra) r plan) :
    let tables := executedTables (q:=q) j dual basis ag geometry plan
    QuarticBlockPrices blocks (fun i ↦ quarticBlockComparisonPrice
      (samplingGrade i) (tables i).1 (tables i).2) (fun i ↦ quarticBlockVelocityPrice (tables i).1) →
    let prior := ∑ l : Fin r, (((blocks.block l.val).comparisonPrice:ℝ) + ((blocks.block l.val).velocityPrice:ℝ))
    let amount := ((tables r).2 1:ℝ)/(raw r:ℝ)
    max (extra r (plan.quoteHistory r)) prior < amount/(((n:ℝ)+1)^2) ∧
    max (extra r (plan.quoteHistory r)) prior < amount/((metric:ℝ)^2) := by
  intro tables prices prior amount
  obtain ⟨k,_,large,_,_,reserve⟩ := paid
  have actual := historyBlockFloor_installed (q:=q) j dual basis ag geometry
    (plan:=plan) (blocks:=blocks) extra r prices
  rw [actual] at large
  have converted := MeanReserve.executed_second_fee (q:=q) j dual basis ag geometry
    (plan:=plan) (r:=r) (k:=k) (raw:=raw r) (metric:=metric) reserve
  exact ⟨large.trans_le converted.1,large.trans_le converted.2⟩

#print axioms stageTables
#print axioms historyBlockFloor
#print axioms executedTables
#print axioms historyBlockFloor_installed
#print axioms MeanReserve.executed_second_fee
#print axioms HistoryModeEntry.pays_previous_blocks

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
