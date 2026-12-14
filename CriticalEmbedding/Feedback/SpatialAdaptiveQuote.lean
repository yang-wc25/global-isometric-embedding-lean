import CriticalEmbedding.Feedback.SpatialModeTariff

/-!
# Pricing a block after its admissible prefix

Choose all finite orders from the losses. Choose an unavoidable block
and its earlier quotes before asking for a price at that block.
Every requested price there is realized on one fully admitted book.
The earlier stages retain their actual five entries and their original
numerical receipts. The installation is chosen only inside the failure
predicate on the resulting book.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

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

/-- At an admitted stage the primary prices, inverse and exponents are
fixed already by the quote and losses. In particular none of them
depends on the witness chosen for the mean reserve. -/
theorem ModeEntry.elected_prices
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test}
    {price : ℕ → SamplingPrices Test} {minimum : ℕ → ℝ} {raw : ℕ → Pos} {metric : Pos}
    {r : ℕ} {plan : SpatialGridPriceBook}
    (paid : ModeEntry (q:=q) j dual basis ag geometry collar orders loss price minimum raw metric r plan) :
    plan.primaryK r = (quotedPrimary ag geometry r (price r)).1.toNNReal ∧
    plan.primaryFee r = (quotedPrimary ag geometry r (price r)).2.toNNReal ∧
    plan.inverse r = (price r).inverse ∧
    samplingAt (q:=q) j dual basis ag geometry plan r = earlySampling (q:=q) j dual basis ag geometry r (loss r) := by
  obtain ⟨k,_,_,primary,fee,seed,inverse,_⟩ := paid.1
  refine ⟨primary,fee,inverse,?_⟩
  unfold samplingAt
  rw [seed,inverse]
  exact earlySampling_eq (q:=q) j dual basis ag geometry r (loss r)
    ((price r).reserve n r k (raw r) metric)

/-- A price is local to its stage. The loss, order, raw demand rate,
metric price and all five entries of the book remain fixed. -/
def QuotedModeEntry (orders : ℕ → SamplingOrders) (loss : ℕ → SamplingLosses Test)
    (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) (r : ℕ) (plan : SpatialGridPriceBook) : Prop :=
  ∃ price : SamplingPrices Test, ModeEntry (q:=q) j dual basis ag geometry collar orders loss (fun _ ↦ price) minimum raw metric r plan

theorem quotedModeEntry_local (orders : ℕ → SamplingOrders) (loss : ℕ → SamplingLosses Test)
    (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) :
    LocalTariff (QuotedModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric) := by
  rintro i a b agree ⟨price,paid⟩
  exact ⟨price,modeEntry_local (q:=q) j dual basis ag geometry collar orders loss
    (fun _ ↦ price) minimum raw metric i a b agree paid⟩

/-- The current request can depend on the previous entries, their prices
and the elected orders. Its price and reserve index both precede the
book carrying the obstruction. Earlier safety ranges over every
admissible continuation, including arbitrary prices in the tail. -/
def AdaptiveModePrefix (orders : ℕ → SamplingOrders) (loss : ℕ → SamplingLosses Test)
    (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos)
    (bad : SpatialGridPriceBook → ℕ → Prop) : Prop :=
  let allowed := QuotedModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
  ∃ r : ℕ, ∃ past : SpatialGridPriceBook, ∃ oldPrice : ℕ → SamplingPrices Test,
    (∀ i, ModeEntry (q:=q) j dual basis ag geometry collar orders loss (fun _ ↦ oldPrice i) minimum raw metric i past) ∧
    (∀ i < r, ∀ other : SpatialGridPriceBook, (∀ j, allowed j other) →
      (∀ j ≤ i, other.AgreesAt past j) → ¬ bad other i) ∧
    ∀ (priceNow : SamplingPrices Test) (k : ℕ), minimum r ≤ (k:ℝ) →
      ∃ plan : SpatialGridPriceBook, (∀ i, allowed i plan) ∧
        (∀ i < r, plan.AgreesAt past i ∧
          ModeEntry (q:=q) j dual basis ag geometry collar orders loss (fun _ ↦ oldPrice i) minimum raw metric i plan) ∧
        ModeEntry (q:=q) j dual basis ag geometry collar orders loss (fun _ ↦ priceNow) minimum raw metric r plan ∧
        plan.seed r = sampledSeed ag geometry r (loss r) (priceNow.reserve n r k (raw r) metric) ∧
        MeanReserve n r k (raw r) metric (plan.seed r) ∧ bad plan r

/-- Use only for the existence of some admissible quote at each stage.
This value imposes no restriction on the eventual request. -/
private def initialQuote (Test : Type*) : SamplingPrices Test :=
  let one : Pos := ⟨1,zero_lt_one⟩
  { inverse := fun _ ↦ ⟨1,1,1,1,1,1,1,one,1⟩
    kernel := fun _ ↦ ⟨1,1,1⟩
    determinant := fun _ ↦ one
    source := 1
    position := 1
    velocity := 1
    second := 1
    movement := fun _ ↦ 1
    comparison := fun _ ↦ 1
    multiplicity := 1
    nodes := 1
    mass := 1
    intensity := 1
    shape := 1
    frequency := 1
    projection := 1
    ordinary := fun _ ↦ 1
    angular := fun _ ↦ 1
    dependence := fun _ ↦ 1
    target := one
    allowance := one }

/-- Buy one quote with the specified reserve index at the stage in
question. The auxiliary schedule used for this purchase has no role
in the execution outside this one stage. -/
private theorem exists_stage_quote
    (orders : ℕ → SamplingOrders) (loss : ℕ → SamplingLosses Test)
    (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos)
    (supply : ∀ p : SamplingPrices Test, ∀ (indices : ℕ → ℕ),
      (∀ i, minimum i ≤ (indices i:ℝ)) →
      ∃ kernel : ℕ → Fin 3 → MaterialGridKernelCosts, ∀ i,
        ModeEntry (q:=q) j dual basis ag geometry collar orders loss (fun _ ↦ p) minimum raw metric i
          (samplingPlan ag geometry loss
            (fun l ↦ p.reserve n l (indices l) (raw l) metric) kernel))
    (r : ℕ) (price : SamplingPrices Test) (k : ℕ) (large : minimum r ≤ (k:ℝ)) :
    ∃ offer : SpatialGridPriceBook,
      ModeEntry (q:=q) j dual basis ag geometry collar orders loss (fun _ ↦ price) minimum raw metric r offer ∧
      offer.seed r = sampledSeed ag geometry r (loss r) (price.reserve n r k (raw r) metric) := by
  classical
  choose lower eligible using fun i ↦ exists_nat_ge (minimum i)
  let indices : ℕ → ℕ := fun i ↦ if i = r then k else lower i
  have big (i : ℕ) : minimum i ≤ (indices i:ℝ) := by
    by_cases same : i = r
    · subst i
      simpa only [indices,if_pos rfl] using large
    · simpa only [indices,if_neg same] using eligible i
  obtain ⟨kernel,paid⟩ := supply price indices big
  refine ⟨_,paid r,?_⟩
  change sampledSeed ag geometry r (loss r) (price.reserve n r (indices r) (raw r) metric) = _
  rw [show indices r = k from if_pos rfl]

/-- Choose the first unavoidable stage before asking for its prices.
Safety on the previous stages is unchanged even if all later stages
are requoted. At the new stage the seed is the one purchased at the
requested index, with the same thresholds and calibration. -/
theorem exists_adaptive_mode_prefix (loss : ℕ → SamplingLosses Test)
    (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) :
    ∃ orders : ℕ → SamplingOrders, ∀ bad : SpatialGridPriceBook → ℕ → Prop,
      (∀ plan : SpatialGridPriceBook,
        (∀ i, QuotedModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric i plan) → ∃ i, bad plan i) →
      AdaptiveModePrefix (q:=q) j dual basis ag geometry collar orders loss minimum raw metric bad := by
  classical
  obtain ⟨orders,ready⟩ := exists_prepaid_mode_prefix (q:=q) j dual basis ag geometry collar
    loss minimum raw metric
  let allowed := QuotedModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
  have purchase := exists_stage_quote (q:=q) j dual basis ag geometry collar orders loss minimum
    raw metric (fun price indices large ↦ (ready (fun _ ↦ price)).1 indices large)
  have available (i : ℕ) : ∃ plan : SpatialGridPriceBook, allowed i plan := by
    obtain ⟨k,large⟩ := exists_nat_ge (minimum i)
    obtain ⟨plan,receipt,_⟩ := purchase i (initialQuote Test) k large
    exact ⟨plan,initialQuote Test,receipt⟩
  refine ⟨orders,?_⟩
  intro bad every
  obtain ⟨r,past,paid,safe,forced⟩ := funded_first_blocked_prefix allowed
    (quotedModeEntry_local (q:=q) j dual basis ag geometry collar orders loss minimum raw metric)
    available bad every
  have previous (i : ℕ) : ∃ p : SamplingPrices Test,
      ModeEntry (q:=q) j dual basis ag geometry collar orders loss (fun _ ↦ p) minimum raw metric i past := paid i
  choose oldPrice certified using previous
  unfold AdaptiveModePrefix
  intro accepted
  refine ⟨r,past,oldPrice,certified,safe,?_⟩
  intro priceNow k large
  obtain ⟨offer,receipt,seed⟩ := purchase r priceNow k large
  obtain ⟨plan,all,prior,agree,hit⟩ := forced offer ⟨priceNow,receipt⟩
  have transport (p : SamplingPrices Test) (i : ℕ) (other : SpatialGridPriceBook)
      (same : plan.AgreesAt other i)
      (ok : ModeEntry (q:=q) j dual basis ag geometry collar orders loss (fun _ ↦ p) minimum raw metric i other) :
      ModeEntry (q:=q) j dual basis ag geometry collar orders loss (fun _ ↦ p) minimum raw metric i plan := by
    obtain ⟨move,charge,inverse,kernel,entry⟩ := same
    exact modeEntry_local (q:=q) j dual basis ag geometry collar orders loss
      (fun _ ↦ p) minimum raw metric i other plan
      ⟨move.symm,charge.symm,inverse.symm,kernel.symm,entry.symm⟩ ok
  have exactSeed := agree.2.2.2.2.trans seed
  refine ⟨plan,all,?_,transport priceNow r offer agree receipt,exactSeed,?_,hit⟩
  · intro i before
    exact ⟨prior i before,transport (oldPrice i) i past (prior i before) (certified i)⟩
  · rw [exactSeed]
    exact reserve_paid (loss r) priceNow n r k (raw r) metric

#print axioms ModeEntry.elected_prices
#print axioms QuotedModeEntry
#print axioms quotedModeEntry_local
#print axioms AdaptiveModePrefix
#print axioms exists_adaptive_mode_prefix

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
