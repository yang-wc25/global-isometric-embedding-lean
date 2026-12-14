import CriticalEmbedding.Feedback.SpatialHistoryReserve
import CriticalEmbedding.Feedback.SpatialMenuHistory

/-! Installed four-slot floors from the original prices. The reserve
index is strictly positive under the history rule, even if the past is
empty. No lower bound on the two primary quotes is needed. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal BigOperators

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
set_option backward.isDefEq.respectTransparency false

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


private theorem reserve_slot_floor {r k : ℕ} {raw metric : Pos} {cost : NativeGridSeedCosts}
    (paid : MeanReserve n r k raw metric cost) (hk : 1 ≤ k) :
    (4:ℝ) ≤ (cost.meanMovement 0:ℝ) ∧ (4:ℝ) ≤ (cost.meanError 2:ℝ) := by
  let g := quarticFeedbackBase (samplingGrade r) (nativeGridFeedbackDepth n r) 2
  have m : 3 ≤ samplingGrade r := by
    unfold samplingGrade Convergence.Checks.outputGrade
    omega
  have order : 3 ≤ firstMeanOrder n r := m.trans (quarticFeedbackBase_ge _ _ _)
  have last : 2 ≤ g := (show 2 ≤ 3 by decide).trans (m.trans (quarticFeedbackBase_ge _ _ _))
  obtain ⟨gram,_,move,large,_⟩ := paid
  have coeff : (1:ℝ≥0) ≤ (cost.mean 0).coefficient :=
    (show (1:ℝ≥0) ≤ (k:ℝ≥0) by exact_mod_cast hk).trans (large 0)
  have real : (1:ℝ) ≤ ((cost.mean 0).coefficient:ℝ) := by exact_mod_cast coeff
  constructor
  · have lo : (4:ℝ≥0) ≤ ((firstMeanOrder n r+3:ℕ):ℝ≥0) := by
      exact_mod_cast (show 4 ≤ firstMeanOrder n r+3 by omega)
    have fee := (lo.trans (le_mul_of_one_le_right bot_le coeff)).trans move
    exact_mod_cast fee
  · have raised : (4:ℝ) ≤ 2^g := by
      calc
        _ = (2:ℝ)^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) last
    exact (((raised.trans (le_mul_of_one_le_right (by positivity) real)).trans
      (le_mul_of_one_le_right (by positivity) real))).trans gram

private theorem block_floor {m : ℕ} {K fee : Fin 4 → ℝ≥0}
    (move : (4:ℝ) ≤ (K 1:ℝ)) (error : (4:ℝ) ≤ (fee 3:ℝ)) :
    4*(4:ℝ) ≤ (quarticBlockVelocityPrice K:ℝ) ∧
    4*4+(2:ℝ)^m*(10*4^2) ≤ (quarticBlockComparisonPrice m K fee:ℝ) := by
  have sum (f : Fin 4 → ℝ≥0) (i : Fin 4) (h : (4:ℝ) ≤ (f i:ℝ)) :
      (4:ℝ) ≤ ((∑ t, f t : ℝ≥0):ℝ) :=
    h.trans (NNReal.coe_le_coe.mpr (Finset.single_le_sum (f:=f) (fun _ _ ↦ bot_le) (Finset.mem_univ i)))
  have a := sum K 1 move
  have b := sum fee 3 error
  simp only [quarticBlockVelocityPrice,quarticBlockComparisonPrice,NNReal.coe_add,NNReal.coe_mul,
    NNReal.coe_ofNat,NNReal.coe_pow]
  exact ⟨mul_le_mul_of_nonneg_left a (by norm_num),
    add_le_add (mul_le_mul_of_nonneg_left b (by norm_num))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) a 2) (by norm_num)) (by positivity))⟩

/-- The first and last purchased means already fund the two block
inequalities. The actual two tables can have zero primary entries. -/
theorem MeanReserve.executed_block_floor
    {plan : SpatialGridPriceBook} {k r : ℕ} {raw metric : Pos} {blocks : PhysicalTransferBlocks ag}
    (reserved : MeanReserve n r k raw metric (plan.seed r)) (hk : 1 ≤ k) :
    let tables := executedTables (q:=q) j dual basis ag geometry plan
    QuarticBlockPrices blocks (fun i ↦ quarticBlockComparisonPrice
      (samplingGrade i) (tables i).1 (tables i).2) (fun i ↦ quarticBlockVelocityPrice (tables i).1) →
    4*(4:ℝ) ≤ (blocks.block r).velocityPrice ∧
      4*4+(2:ℝ)^(blocks.block (r+1)).grade*(10*4^2) ≤ (blocks.block r).comparisonPrice := by
  intro tables prices
  obtain ⟨move,error⟩ := reserve_slot_floor reserved hk
  have measured := spatialFeedbackPrices_pays_means (q:=q) j dual basis ag geometry r (samplingGrade r)
    (plan.inverse r) (plan.seed r)
  have first : (4:ℝ) ≤ ((tables r).1 1:ℝ) := move.trans (measured 0).1
  have last : (4:ℝ) ≤ ((tables r).2 3:ℝ) := error.trans (measured 2).2
  rw [(prices r).2.2.2,(prices r).2.2.1,(prices (r+1)).1]
  exact block_floor (m:=samplingGrade r) first last

#print axioms MeanReserve.executed_block_floor

variable {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test}
  {minimum : ℕ → ℝ} {raw : ℕ → Pos} {metric : Pos}
  {extra : HistoryFloor} {plan : SpatialGridPriceBook} {r : ℕ} {blocks : PhysicalTransferBlocks ag}

theorem SamplingEntry.executed_block_floor {price : ℕ → SamplingPrices Test}
    (entry : SamplingEntry (q:=q) j dual basis ag geometry collar orders loss price minimum raw metric r plan)
    (floor : 1 ≤ minimum r) :
    let tables := executedTables (q:=q) j dual basis ag geometry plan
    QuarticBlockPrices blocks (fun i ↦ quarticBlockComparisonPrice
      (samplingGrade i) (tables i).1 (tables i).2) (fun i ↦ quarticBlockVelocityPrice (tables i).1) →
    4*(4:ℝ) ≤ (blocks.block r).velocityPrice ∧
      4*4+(2:ℝ)^(blocks.block (r+1)).grade*(10*4^2) ≤ (blocks.block r).comparisonPrice := by
  intro tables prices
  obtain ⟨k,large,reserved,_⟩ := entry
  have hk : 1 ≤ k := by exact_mod_cast (floor.trans large)
  exact MeanReserve.executed_block_floor (q:=q) j dual basis ag geometry (blocks:=blocks) (plan:=plan) (r:=r) reserved hk prices

#print axioms SamplingEntry.executed_block_floor

/-- The nonnegative past gives strict positivity of the actual reserve.
There is no additional requirement on minimum, including at r = 0. -/
theorem HistoryModeEntry.executed_block_floor {rule : HistoryTariff Test}
    (paid : HistoryModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      rule (historyBlockFloor (q:=q) j dual basis ag geometry extra) r plan) :
    let tables := executedTables (q:=q) j dual basis ag geometry plan
    QuarticBlockPrices blocks (fun i ↦ quarticBlockComparisonPrice
      (samplingGrade i) (tables i).1 (tables i).2) (fun i ↦ quarticBlockVelocityPrice (tables i).1) →
    4*(4:ℝ) ≤ (blocks.block r).velocityPrice ∧
      4*4+(2:ℝ)^(blocks.block (r+1)).grade*(10*4^2) ≤ (blocks.block r).comparisonPrice := by
  intro tables prices
  obtain ⟨k,_,large,_,_,reserved⟩ := paid
  rw [historyBlockFloor_installed (q:=q) j dual basis ag geometry
    (plan:=plan) (blocks:=blocks) extra r prices] at large
  have prior : 0 ≤ ∑ l : Fin r, (((blocks.block l.val).comparisonPrice:ℝ) +
      ((blocks.block l.val).velocityPrice:ℝ)) :=
    Finset.sum_nonneg (fun _ _ ↦ add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
  have pos : (0:ℝ) < k := (prior.trans (le_max_right _ _)).trans_lt large
  have hk : 0 < k := by exact_mod_cast pos
  exact MeanReserve.executed_block_floor (q:=q) j dual basis ag geometry
    (blocks:=blocks) (plan:=plan) (r:=r) reserved hk prices

#print axioms HistoryModeEntry.executed_block_floor

theorem MenuReceipt.executed_block_floor {Tag : Type*} [Fintype Tag]
    {menu : HistoryMenu Tag Test} {k : ℕ}
    (paid : MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      menu (historyBlockFloor (q:=q) j dual basis ag geometry extra) r k plan) :
    let tables := executedTables (q:=q) j dual basis ag geometry plan
    QuarticBlockPrices blocks (fun i ↦ quarticBlockComparisonPrice
      (samplingGrade i) (tables i).1 (tables i).2) (fun i ↦ quarticBlockVelocityPrice (tables i).1) →
    4*(4:ℝ) ≤ (blocks.block r).velocityPrice ∧
      4*4+(2:ℝ)^(blocks.block (r+1)).grade*(10*4^2) ≤ (blocks.block r).comparisonPrice := by
  intro tables prices
  have history : HistoryModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.tariff menu) (historyBlockFloor (q:=q) j dual basis ag geometry extra) r plan :=
    ⟨k,paid.1,paid.2.1,paid.2.2.1,paid.2.2.2.1,paid.2.2.2.2.1⟩
  exact HistoryModeEntry.executed_block_floor (q:=q) j dual basis ag geometry collar
    (blocks:=blocks) history prices

#print axioms MenuReceipt.executed_block_floor
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
