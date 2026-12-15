import CriticalEmbedding.Feedback.RegisteredPrimaryMenu
import CriticalEmbedding.Coefficients.NativeRegisteredSpatialBook

/-! Early finite room tariff for the two-tier solver.
Only the existing spare tag in the discrete positive menu is enlarged.
No earlier price, or installed block, is rewritten. -/
noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
open CriticalEmbedding.Feedback.PhysicalBand
set_option backward.isDefEq.respectTransparency false
local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)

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
  {r k : ℕ} {plan : SpatialGridPriceBook}
open scoped BigOperators

def registeredAtomicMenu (fees : HistoryMenu Tag Test) (t₀ : Tag) :
    HistoryMenu (Option Tag) Test :=
  fun r past k tag =>
    match tag with
    | .some t => fees r past k t
    | .none =>
      let e := registeredPrimaryMenu fees t₀ r past k none
      {e with
        movement := fun i => e.movement i + (if i=2 then 16 else 0)
        comparison := fun i => e.comparison i + (if i=2 then 16 else 0)}

private theorem atomic_chart_positive (m d : ℕ) :
    0 < returnedVelocityAtlasBudget ag geometry.window geometry.closed geometry.inside m d := by
  unfold returnedVelocityAtlasBudget
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  let N := quarticFeedbackSourceOrder m d i
  let T := ag.returnedVelocityTransition geometry.window geometry.closed geometry.inside N
  have hp : 0 < T := zero_lt_one.trans_le
    (show (1:ℝ≥0) ≤ T from (ag.integerPacketTransitionCost_spec geometry.window
      geometry.closed geometry.inside N).1)
  have seed : 0 < ∑ l ∈ Finset.range (N+1), (l.factorial:ℝ≥0)*T^l := by
    refine Finset.sum_pos (fun l _ => ?_) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N))
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos l)) (pow_pos hp _)
  change 0 < returnedVelocityChartPrice T N
  exact mul_pos (mul_pos (pow_pos (by norm_num : (0:ℝ≥0)<2) _) seed) (pow_pos hp _)

/-- The spare tag buys the two sums at the actual installed receipt.
The original labels are still purchased individually with the same
physical observation, inverse prices, and nominal threshold. -/
theorem registered_atomic_at_receipt (t₀ : Tag)
    (receipt : MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      (registeredAtomicMenu menu t₀) required r k plan) :
    let cost := plan.seed r
    let N := quarticFeedbackOrder (samplingGrade r) (nativeGridFeedbackDepth n r)
    0 < cost.primaryCount.coefficient ∧ 0 < cost.primary.coefficient ∧
    (n:ℝ≥0)*2 ≤ cost.primaryCount.loss ∧ cost.primary.loss = cost.primaryCount.loss + N ∧
    (16 : ℝ≥0) ≤ ∑ i, registeredMenuMove plan r i ∧
    (16 : ℝ≥0) ≤ ∑ i, registeredMenuError plan r i ∧
    ∀ t, ChargedSamplingPrice (q:=q) j dual basis ag geometry collar
      (orders r) (loss r) r plan (menu r (plan.quoteHistory r) k t) := by
  intro cost N
  obtain ⟨_,_,_,installed,_,covers⟩ := receipt
  let history := plan.quoteHistory r
  have bill := covers none
  have tail := bill.2.2.2.2.2.2.2.2.1 (2 : Fin 3)
  have hm₂ : (16 : ℝ≥0) ≤ (plan.seed r).meanMovement 2 := by
    refine le_trans ?_ tail.1
    change 16 ≤ (registeredPrimaryMenu menu t₀ r history k none).movement 2 + (if (2:Fin 3)=2 then 16 else 0)
    rw [if_pos rfl]
    exact le_add_of_nonneg_left bot_le
  have he₂ : (16 : ℝ≥0) ≤ (plan.seed r).meanError 2 := by
    refine le_trans ?_ tail.2.1
    change 16 ≤ (registeredPrimaryMenu menu t₀ r history k none).comparison 2 + (if (2:Fin 3)=2 then 16 else 0)
    rw [if_pos rfl]
    exact le_add_of_nonneg_left bot_le
  have major (t : Fin 4 → ℝ≥0) : t (Fin.succ (2:Fin 3)) ≤ ∑ i,t i :=
    Finset.single_le_sum (f:=t) (fun _ _=>bot_le) (Finset.mem_univ _)
  have speed : (16 : ℝ≥0) ≤ ∑ i,registeredMenuMove plan r i := by
    refine le_trans ?_ (major _)
    change 16 ≤ (plan.seed r).meanMovement 2 + 2
    exact hm₂.trans le_self_add
  have errorBound : (16 : ℝ≥0) ≤ ∑ i,registeredMenuError plan r i := by
    refine le_trans ?_ (major _)
    change 16 ≤ (plan.seed r).meanError 2 + 2
    exact he₂.trans le_self_add
  let common := HistoryMenu.tariff (registeredAtomicMenu menu t₀) r history k
  let p := common.reserve n r k (raw r) metric
  have floor := (HistoryMenu.pays (registeredAtomicMenu menu t₀) r history k none).reserve
    n r k (raw r) metric
  have tags : 0 < p.multiplicity * p.nodes := Nat.mul_pos floor.multiplicity floor.nodes
  have hm : 0 < p.mass := zero_lt_one.trans_le floor.mass
  have hi : 0 < p.intensity := zero_lt_one.trans_le floor.intensity
  have hs : 0 < p.shape := zero_lt_one.trans_le floor.shape
  let count := samplingGridCountRate n (p.multiplicity*p.nodes) 2 (loss r).dimension (loss r).exponent
  let chart := returnedVelocityAtlasBudget ag geometry.window geometry.closed geometry.inside
    (samplingGrade r) (nativeGridFeedbackDepth n r)
  have hc : 0 < count.coefficient := by
    unfold count
    rw [samplingGridCountRate_coefficient]
    exact mul_pos (Nat.cast_pos.mpr tags) (pow_pos (by norm_num) _)
  have ht : 0 < chart := atomic_chart_positive ag geometry _ _
  have unit : 0 < (1:ℝ≥0) + 2^N*p.frequency :=
    zero_lt_one.trans_le (le_self_add (a:=(1:ℝ≥0)) (b:=2^N*p.frequency))
  have ident : cost = sampledSeed ag geometry r (loss r) p := installed
  rw [ident]
  refine ⟨hc,?_,?_,rfl,speed,errorBound,fun t => covers (some t)⟩
  · exact mul_pos hc (mul_pos ht (mul_pos (mul_pos (mul_pos hm hi) hs) unit))
  · change (n:ℝ≥0)*2 ≤ (n:ℝ≥0)*2 + finiteSpectralCalibration n (loss r).dimension (loss r).exponent
    exact le_self_add

/-- Same receipt, same installed block, same next output grade. The cap
parameter remains free because no actual amplitude has been read. -/
theorem registered_atomic_block_price (t₀ : Tag)
    (receipt : MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      (registeredAtomicMenu menu t₀) required r k plan)
    {blocks : PhysicalTransferBlocks ag}
    (ticket : ObservedQuarticBlockPrices blocks (registeredBlockComparison plan)
      (registeredBlockVelocity plan)) :
    4 * (16 : ℝ) ≤ ((blocks.block r).velocityPrice : ℝ) ∧
    4 * 16 + (2 : ℝ) ^ (blocks.block (r+1)).grade * (10 * 16 ^ 2) ≤
      ((blocks.block r).comparisonPrice : ℝ) := by
  obtain ⟨_,_,_,_,move,err,_⟩ := registered_atomic_at_receipt
    (q:=q) j dual basis ag geometry collar t₀ receipt
  have info := ticket.1 r
  have nextGrade : (blocks.block (r+1)).grade = samplingGrade r := (ticket.1 (r+1)).1
  constructor
  · rw [info.2.2.2]
    unfold registeredBlockVelocity quarticBlockVelocityPrice
    exact_mod_cast (mul_le_mul_of_nonneg_left move (by norm_num : (0:ℝ≥0) ≤ 4))
  · rw [info.2.2.1,nextGrade]
    unfold registeredBlockComparison quarticBlockComparisonPrice
    have pay :
        4 * (16 : ℝ≥0) + 2^(samplingGrade r) * (10 * (16:ℝ≥0)^2) ≤
        4 * (∑ i,registeredMenuError plan r i) +
          2^(samplingGrade r) * (10 * (∑ i,registeredMenuMove plan r i)^2) := by
      gcongr
    exact_mod_cast pay

#print axioms registered_atomic_at_receipt
#print axioms registered_atomic_block_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
