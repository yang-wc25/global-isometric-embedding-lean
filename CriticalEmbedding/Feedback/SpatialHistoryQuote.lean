import CriticalEmbedding.Feedback.SpatialAdaptiveQuote

/-!
# Paying every earlier stage from its own strict prefix

A rule reads exactly five entries for each strictly earlier block.
Adjoin a missed payment to the failure predicate. Safety then certifies
all earlier payments. At the first unavoidable stage the requested price
is the value of the rule on the common prefix. This excludes the missed
payment alternative there as well.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1

/-- A single stage exposes no installation, states, or later entries. -/
structure StageQuote where
  primaryK : ℝ≥0
  primaryFee : ℝ≥0
  inverse : Fin 3 → MixedInverseRates
  kernel : Fin 3 → MaterialGridKernelCosts
  seed : NativeGridSeedCosts

def quoteHistory (plan : SpatialGridPriceBook) (r : ℕ) (i : Fin r) : StageQuote :=
  ⟨plan.primaryK i.val, plan.primaryFee i.val, plan.inverse i.val, plan.kernel i.val, plan.seed i.val⟩

theorem quoteHistory_eq {a b : SpatialGridPriceBook} {r : ℕ}
    (agree : ∀ i < r, a.AgreesAt b i) : a.quoteHistory r = b.quoteHistory r := by
  funext i
  obtain ⟨primary,charge,inverse,kernel,seed⟩ := agree i.val i.isLt
  unfold quoteHistory
  rw [primary,charge,inverse,kernel,seed]

abbrev HistoryTariff (Test : Type*) :=
  (i : ℕ) → (Fin i → StageQuote) → ℕ → SamplingPrices Test

abbrev HistoryFloor := (i : ℕ) → (Fin i → StageQuote) → ℝ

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

/-- A single index pays the strict lower bound and the full quote at
this stage. The seed is tied to that index even if another index also
qualifies for the same numerical prices. -/
def HistoryModeEntry (orders : ℕ → SamplingOrders) (loss : ℕ → SamplingLosses Test)
    (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) (rule : HistoryTariff Test)
    (required : HistoryFloor) (i : ℕ) (plan : SpatialGridPriceBook) : Prop :=
  ∃ k : ℕ, minimum i ≤ (k:ℝ) ∧ required i (plan.quoteHistory i) < (k:ℝ) ∧
    let p := rule i (plan.quoteHistory i) k
    ModeEntry (q:=q) j dual basis ag geometry collar orders loss (fun _ ↦ p) minimum raw metric i plan ∧
    plan.seed i = sampledSeed ag geometry i (loss i) (p.reserve n i k (raw i) metric) ∧
    MeanReserve n i k (raw i) metric (plan.seed i)

/-- All entries through the obstruction realize the requested pricing
rule. The actual bad test can inspect the whole book, including its tail.
Only the prices of the strictly earlier blocks enter the new request. -/
def HistoryModePrefix (orders : ℕ → SamplingOrders) (loss : ℕ → SamplingLosses Test)
    (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) (rule : HistoryTariff Test)
    (required : HistoryFloor) (bad : SpatialGridPriceBook → ℕ → Prop) : Prop :=
  let allowed := QuotedModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
  let paid := HistoryModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric rule required
  ∃ r : ℕ, ∃ past : SpatialGridPriceBook, (∀ i, allowed i past) ∧
    (∀ i < r, paid i past) ∧
    (∀ i < r, ∀ other : SpatialGridPriceBook, (∀ j, allowed j other) →
      (∀ j ≤ i, other.AgreesAt past j) → ¬ bad other i ∧ paid i other) ∧
    ∀ k : ℕ, minimum r ≤ (k:ℝ) → required r (past.quoteHistory r) < (k:ℝ) →
      let p := rule r (past.quoteHistory r) k
      ∃ plan : SpatialGridPriceBook, (∀ i, allowed i plan) ∧
        (∀ i < r, plan.AgreesAt past i) ∧ (∀ i ≤ r, paid i plan) ∧
        (∀ i < r, ¬ bad plan i) ∧
        ModeEntry (q:=q) j dual basis ag geometry collar orders loss (fun _ ↦ p) minimum raw metric r plan ∧
        plan.seed r = sampledSeed ag geometry r (loss r) (p.reserve n r k (raw r) metric) ∧
        MeanReserve n r k (raw r) metric (plan.seed r) ∧ bad plan r

/-- The unrestricted orders are elected first. The numerical pricing
rule and lower bounds may then inspect those orders. Neither receives
the installation, row price, or state chosen to witness a failure. -/
theorem exists_history_mode_prefix (loss : ℕ → SamplingLosses Test)
    (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) :
    ∃ orders : ℕ → SamplingOrders, ∀ (rule : HistoryTariff Test) (required : HistoryFloor)
      (bad : SpatialGridPriceBook → ℕ → Prop),
      let allowed := QuotedModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      let paid := HistoryModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric rule required
      (∀ plan : SpatialGridPriceBook, (∀ i, allowed i plan) → (∀ i, paid i plan) → ∃ i, bad plan i) →
      HistoryModePrefix (q:=q) j dual basis ag geometry collar orders loss minimum raw metric rule required bad := by
  classical
  obtain ⟨orders,chooseStage⟩ := exists_adaptive_mode_prefix (q:=q) j dual basis ag geometry collar
    loss minimum raw metric
  refine ⟨orders,?_⟩
  intro rule required bad allowed paid every
  let test := fun plan i ↦ bad plan i ∨ ¬ paid i plan
  have occurs (plan : SpatialGridPriceBook) (valid : ∀ i, allowed i plan) : ∃ i, test plan i := by
    by_cases ready : ∀ i, paid i plan
    · obtain ⟨i,hit⟩ := every plan valid ready
      exact ⟨i,Or.inl hit⟩
    obtain ⟨i,miss⟩ := not_forall.mp ready
    exact ⟨i,Or.inr miss⟩
  obtain ⟨r,past,oldPrice,accepted,safe,forced⟩ := chooseStage test occurs
  have valid (i : ℕ) : allowed i past := ⟨oldPrice i,accepted i⟩
  have prior (i : ℕ) (before : i < r) (other : SpatialGridPriceBook) (ok : ∀ j, allowed j other)
      (through : ∀ j ≤ i, other.AgreesAt past j) : ¬ bad other i ∧ paid i other := by
    have excluded := safe i before other ok through
    exact ⟨fun hit ↦ excluded (Or.inl hit),by
      by_contra miss
      exact excluded (Or.inr miss)⟩
  unfold HistoryModePrefix
  intro allowed' paid'
  refine ⟨r,past,valid,?_,prior,?_⟩
  · intro i before
    exact (prior i before past valid (fun j _ ↦ AgreesAt.refl past j)).2
  intro k large high price
  obtain ⟨plan,all,previous,current,seed,reserve,hit⟩ := forced price k large
  have agree (i : ℕ) (before : i < r) : plan.AgreesAt past i := (previous i before).1
  have same : plan.quoteHistory r = past.quoteHistory r := quoteHistory_eq agree
  have paidNow : paid r plan := by
    change HistoryModeEntry (q:=q) j dual basis ag geometry collar
      orders loss minimum raw metric rule required r plan
    unfold HistoryModeEntry
    rw [same]
    exact ⟨k,large,high,current,seed,reserve⟩
  have earlier (i : ℕ) (before : i < r) : ¬ bad plan i ∧ paid i plan :=
    prior i before plan all (fun j hj ↦ agree j (hj.trans_lt before))
  refine ⟨plan,all,agree,?_,fun i hi ↦ (earlier i hi).1,current,seed,reserve,?_⟩
  · intro i hi
    rcases lt_or_eq_of_le hi with before | here
    · exact (earlier i before).2
    · subst i
      exact paidNow
  · exact Or.resolve_right hit (fun miss ↦ miss paidNow)

#print axioms StageQuote
#print axioms quoteHistory
#print axioms quoteHistory_eq
#print axioms HistoryTariff
#print axioms HistoryFloor
#print axioms HistoryModeEntry
#print axioms HistoryModePrefix
#print axioms exists_history_mode_prefix

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
