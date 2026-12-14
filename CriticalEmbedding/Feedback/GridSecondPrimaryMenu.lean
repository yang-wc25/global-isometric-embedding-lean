import CriticalEmbedding.Feedback.MenuHistoryPlan

/-!
# Paying the primary velocity factors before selecting a history

A menu can have zero total mass. Keep every original request and
include one numerical request for the three unit lower bounds used in
the velocity estimate. It contributes no labels, nodes or frequency.
The common price is purchased before the book and its indices are fixed.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1

local notation "Pos" => {v : ℝ // 0 < v}
universe u

private def primaryUnitRequest (Test : Type*) : SamplingPrices Test where
  inverse := fun _ ↦ ⟨0,0,0,0,0,0,0,⟨1,zero_lt_one⟩,0⟩
  kernel := fun _ ↦ ⟨0,0,0⟩
  determinant := fun _ ↦ ⟨1,zero_lt_one⟩
  source := 0
  position := 0
  velocity := 0
  second := 0
  movement := fun _ ↦ 0
  comparison := fun _ ↦ 0
  multiplicity := 0
  nodes := 0
  mass := 1
  intensity := 1
  shape := 1
  frequency := 0
  projection := 0
  ordinary := fun _ ↦ 0
  angular := fun _ ↦ 0
  dependence := fun _ ↦ 0
  target := ⟨1,zero_lt_one⟩
  allowance := ⟨1,zero_lt_one⟩

/-- The old tags still read exactly the old prefix and index. -/
def HistoryMenu.withPrimaryUnit {Tag Test : Type*} (menu : HistoryMenu Tag Test) :
    HistoryMenu (Option Tag) Test :=
  fun i past k tag ↦ match tag with
    | none => primaryUnitRequest Test
    | some t => menu i past k t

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

/-- Read the actual first velocity rate, retaining the whole count loss
and the chart budget at the full feedback depth. All original requests
are charged at the same row, with the same funded amplitude cap. -/
theorem MenuReceipt.primary_grid {Tag : Type*} [Fintype Tag]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
    {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test} {required : HistoryFloor}
    {r k : ℕ} {plan : SpatialGridPriceBook}
    (receipt : MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.withPrimaryUnit menu) required r k plan) :
    let history := plan.quoteHistory r
    let common := HistoryMenu.tariff (HistoryMenu.withPrimaryUnit menu) r history k
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let chart := returnedVelocityAtlasBudget ag geometry.window geometry.closed geometry.inside m depth
    let R := fun i ↦ (MaterialGridKernelCosts.rates basis (plan.inverse r i)).buffered
    let cost := (plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
    let book := prepaidGridBook (κ:=ℕ ⊕ ℕ) («ι»:=idx) (q:=q) (M:=M)
      j dual basis m depth R cost (nativeGridCountRate idx n)
    1 ≤ common.mass ∧ 1 ≤ common.intensity ∧ 1 ≤ common.shape ∧
      (plan.seed r).primaryCount = samplingGridCountRate n (common.multiplicity*common.nodes)
        2 (loss r).dimension (loss r).exponent ∧
      book.2 0 = sampledPrimarySeedRate (plan.seed r).primaryCount
        (common.mass*common.intensity) common.shape common.frequency chart
        (quarticFeedbackOrder m depth) ∧
      PaidModes (q:=q) j dual basis ag geometry r m (plan.inverse r) (plan.seed r)
        (fundedCap (q:=q) j dual basis ag geometry collar plan r) ∧
      ∀ t, ChargedSamplingPrice (q:=q) j dual basis ag geometry collar
        (orders r) (loss r) r plan (menu r history k t) := by
  intro history common m depth chart R cost book
  have unit := HistoryMenu.pays (HistoryMenu.withPrimaryUnit menu) r history k none
  have seed := receipt.2.2.2.1
  refine ⟨unit.mass,unit.intensity,unit.shape,?_,?_,receipt.2.2.1.2,?_⟩
  · rw [seed] <;> rfl
  · change (plan.seed r).primary = sampledPrimarySeedRate (plan.seed r).primaryCount
      (common.mass*common.intensity) common.shape common.frequency chart (quarticFeedbackOrder m depth)
    rw [seed] <;> rfl
  exact fun t ↦ receipt.2.2.2.2.2 (some t)

/-- Elect the orders before the entire original menu. Each selected
index funds the original tags and the unit request on every continuation
that agrees through this stage. -/
theorem exists_primary_menu_history_plan (loss : ℕ → SamplingLosses Test)
    (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) :
    ∃ orders : ℕ → SamplingOrders,
    ∀ {Tag : Type u} [Fintype Tag] (menu : HistoryMenu Tag Test) (required : HistoryFloor),
    let full := HistoryMenu.withPrimaryUnit menu
    let allowed := QuotedModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
    let paid := HistoryModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.tariff full) required
    let receipt := MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      full required
    ∃ plan : SpatialGridPriceBook, plan.InitialMeanPaid ∧ (∀ i, allowed i plan) ∧
      (∀ i, paid i plan) ∧ ∃ index : ℕ → ℕ, (∀ i, receipt i (index i) plan) ∧
      ∀ i (other : SpatialGridPriceBook), (∀ t ≤ i, other.AgreesAt plan t) →
        let history := other.quoteHistory i
        let common := HistoryMenu.tariff full i history (index i)
        receipt i (index i) other ∧
          1 ≤ common.mass ∧ 1 ≤ common.intensity ∧ 1 ≤ common.shape ∧
          ∀ t, ChargedSamplingPrice (q:=q) j dual basis ag geometry collar
            (orders i) (loss i) i other (menu i history (index i) t) := by
  obtain ⟨orders,buy⟩ := exists_menu_history_plan (q:=q) j dual basis ag geometry collar
    loss minimum raw metric
  refine ⟨orders,?_⟩
  intro Tag finite menu required full allowed paid receipt
  obtain ⟨plan,initial,all,funded,index,current,through⟩ := buy full required
  refine ⟨plan,initial,all,funded,index,current,?_⟩
  intro i other agree history common
  have same := through i other agree
  obtain ⟨mass,intensity,shape,_,_,_,charged⟩ := MenuReceipt.primary_grid (q:=q)
    j dual basis ag geometry collar (menu:=menu) same
  exact ⟨same,mass,intensity,shape,charged⟩

#print axioms HistoryMenu.withPrimaryUnit
#print axioms MenuReceipt.primary_grid
#print axioms exists_primary_menu_history_plan

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
