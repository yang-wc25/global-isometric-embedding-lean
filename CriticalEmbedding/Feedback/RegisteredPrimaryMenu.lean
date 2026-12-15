import CriticalEmbedding.Feedback.RegisteredHistoryTariff

/-! A fixed discrete floor for the velocity and occupied-letter receipts.
The whole original menu remains available under `some`. The extra label
uses only earlier prices; no duration of a later visit occurs in it. -/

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

/-- Prepay one sample in addition to the requested labels. Reservation
does not change any of the five fields whose positivity is used below. -/
def registeredPrimaryMenu (fees : HistoryMenu Tag Test) (t₀ : Tag) :
    HistoryMenu (Option Tag) Test :=
  fun i history u tag =>
    match tag with
    | .some t => fees i history u t
    | .none => {fees i history u t₀ with
        multiplicity := 1, nodes := 1, mass := 1, intensity := 1, shape := 1}

private theorem registered_chart_positive (m d : ℕ) :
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

theorem registered_primary_at_receipt (t₀ : Tag)
    (receipt : MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      (registeredPrimaryMenu menu t₀) required r k plan) :
    let cost := plan.seed r
    let N := quarticFeedbackOrder (samplingGrade r) (nativeGridFeedbackDepth n r)
    0 < cost.primaryCount.coefficient ∧ 0 < cost.primary.coefficient ∧
    (n:ℝ≥0)*2 ≤ cost.primaryCount.loss ∧ cost.primary.loss = cost.primaryCount.loss + N ∧
    ∀ t, ChargedSamplingPrice (q:=q) j dual basis ag geometry collar
      (orders r) (loss r) r plan (menu r (plan.quoteHistory r) k t) := by
  intro cost N
  obtain ⟨_,_,_,installed,_,covers⟩ := receipt
  let history := plan.quoteHistory r
  let common := HistoryMenu.tariff (registeredPrimaryMenu menu t₀) r history k
  let p := common.reserve n r k (raw r) metric
  have floor := (HistoryMenu.pays (registeredPrimaryMenu menu t₀) r history k none).reserve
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
  have ht : 0 < chart := registered_chart_positive ag geometry _ _
  have unit : 0 < (1:ℝ≥0) + 2^N*p.frequency :=
    zero_lt_one.trans_le (le_self_add (a:=(1:ℝ≥0)) (b:=2^N*p.frequency))
  have ident : cost = sampledSeed ag geometry r (loss r) p := installed
  rw [ident]
  refine ⟨hc,?_,?_,rfl,fun t => covers (some t)⟩
  · exact mul_pos hc (mul_pos ht (mul_pos (mul_pos (mul_pos hm hi) hs) unit))
  · change (n:ℝ≥0)*2 ≤ (n:ℝ≥0)*2 + finiteSpectralCalibration n (loss r).dimension (loss r).exponent
    exact le_self_add

#print axioms registered_primary_at_receipt
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
