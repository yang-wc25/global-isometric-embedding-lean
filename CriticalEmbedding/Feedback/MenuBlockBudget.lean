import CriticalEmbedding.Feedback.SpatialMenuHistory
import CriticalEmbedding.Feedback.SpatialHistoryReserve

/-!
# Block prices at the purchased menu index

The actual index funds each movement and comparison column of the
three mean slots. The aggregate block budget therefore pays any common
nonnegative price up to that index. In particular a lower bound chosen
before purchasing the plan can be used on every installed block.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal BigOperators
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
local notation "Pos" => {v : ℝ // 0 < v}

variable {Tag Test : Type*} [Fintype Tag] [Fintype Test] {n q : ℕ}
  {M idx S F J : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
  {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test} {required : HistoryFloor}
  {r k : ℕ} {plan : SpatialGridPriceBook} {blocks : PhysicalTransferBlocks ag}

private theorem budget_of_slots {m : ℕ} {move compare : Fin 4 → ℝ≥0} {K : ℝ}
    (hK : 0 ≤ K) (first : K ≤ (move 1:ℝ)) (last : K ≤ (compare 3:ℝ)) :
    4*K ≤ (quarticBlockVelocityPrice move:ℝ) ∧
    4*K+(2:ℝ)^m*(10*K^2) ≤ (quarticBlockComparisonPrice m move compare:ℝ) := by
  have lower (f : Fin 4 → ℝ≥0) (i : Fin 4) (h : K ≤ (f i:ℝ)) :
      K ≤ ((∑ t, f t : ℝ≥0):ℝ) :=
    h.trans (NNReal.coe_le_coe.mpr (Finset.single_le_sum (f:=f) (fun _ _ ↦ bot_le) (Finset.mem_univ i)))
  have a := lower move 1 first
  have b := lower compare 3 last
  simp only [quarticBlockVelocityPrice,quarticBlockComparisonPrice,NNReal.coe_add,NNReal.coe_mul,
    NNReal.coe_ofNat,NNReal.coe_pow]
  exact ⟨mul_le_mul_of_nonneg_left a (by norm_num),
    add_le_add (mul_le_mul_of_nonneg_left b (by norm_num))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hK a 2) (by norm_num)) (by positivity))⟩

theorem MenuReceipt.block_at_index
    (paid : MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      menu required r k plan) :
    let tables := executedTables (q:=q) j dual basis ag geometry plan
    QuarticBlockPrices blocks (fun i ↦ quarticBlockComparisonPrice
      (samplingGrade i) (tables i).1 (tables i).2) (fun i ↦ quarticBlockVelocityPrice (tables i).1) →
    ∀ K : ℝ, 0 ≤ K → K ≤ (k:ℝ) → 4*K ≤ (blocks.block r).velocityPrice ∧
      4*K+(2:ℝ)^(blocks.block (r+1)).grade*(10*K^2) ≤ (blocks.block r).comparisonPrice := by
  intro tables prices K nonneg budget
  have reserve : MeanReserve n r k (raw r) metric (plan.seed r) := paid.2.2.2.2.1
  have movement : (k:ℝ) ≤ ((plan.seed r).meanMovement 0:ℝ) := by
    exact_mod_cast (reserve.2.1 0).1
  have error : (k:ℝ) ≤ ((plan.seed r).meanError 2:ℝ) := by
    exact_mod_cast (reserve.2.1 2).2
  have measured := spatialFeedbackPrices_pays_means (q:=q) j dual basis ag geometry r (samplingGrade r)
    (plan.inverse r) (plan.seed r)
  have first : K ≤ ((tables r).1 1:ℝ) := (budget.trans movement).trans (measured 0).1
  have last : K ≤ ((tables r).2 3:ℝ) := (budget.trans error).trans (measured 2).2
  rw [(prices r).2.2.2,(prices r).2.2.1,(prices (r+1)).1]
  exact budget_of_slots (m:=samplingGrade r) nonneg first last

#print axioms MenuReceipt.block_at_index

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
