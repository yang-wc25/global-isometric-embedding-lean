import CriticalEmbedding.Feedback.SpatialMenuPurchase
import CriticalEmbedding.Feedback.SpatialHistoryQuote

/-! Each stage reads only the earlier five price columns. The menu
can also depend on the requested reserve index. Its common price is
the one used to purchase the kernel. At earlier stages the same index
works on all continuations preserving the prefix. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
set_option backward.isDefEq.respectTransparency false
local notation "Pos" => {v : ℝ // 0 < v}

abbrev HistoryMenu (Tag Test : Type*) :=
  (i : ℕ) → (Fin i → StageQuote) → ℕ → Tag → SamplingPrices Test

variable {Tag Test : Type*} [Fintype Tag]

def HistoryMenu.tariff (menu : HistoryMenu Tag Test) : HistoryTariff Test :=
  fun i past k ↦ (exists_exact_sampling_price (menu i past k)).choose

theorem HistoryMenu.pays (menu : HistoryMenu Tag Test)
    (i : ℕ) (past : Fin i → StageQuote) (k : ℕ) (t : Tag) :
    (menu i past k t).CoveredBy (HistoryMenu.tariff menu i past k) :=
  (exists_exact_sampling_price (menu i past k)).choose_spec.2 t

theorem HistoryMenu.tariff_totals (menu : HistoryMenu Tag Test)
    (i : ℕ) (past : Fin i → StageQuote) (k : ℕ) :
    MenuTotals (menu i past k) (HistoryMenu.tariff menu i past k) :=
  (exists_exact_sampling_price (menu i past k)).choose_spec.1

theorem HistoryMenu.tariff_zero (menu : HistoryMenu Tag Test)
    (i : ℕ) (past : Fin i → StageQuote) (k : ℕ) :
    ((∀ t, (menu i past k t).projection = 0) →
      (HistoryMenu.tariff menu i past k).projection = 0) ∧
    ((∀ t, (menu i past k t).mass = 0) →
      (HistoryMenu.tariff menu i past k).mass = 0) := by
  have totals := HistoryMenu.tariff_totals menu i past k
  exact ⟨fun zero ↦ totals.projection.trans (Finset.sum_eq_zero fun t _ ↦ zero t),
    fun zero ↦ totals.mass.trans (Finset.sum_eq_zero fun t _ ↦ zero t)⟩

variable [Fintype Test] {n q : ℕ}
  {M idx S F J : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)

/-- The index is an explicit argument here, so an earlier choice of
index can be used on the actual extension as well as on the past. -/
def MenuReceipt (orders : ℕ → SamplingOrders) (loss : ℕ → SamplingLosses Test)
    (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos)
    (menu : HistoryMenu Tag Test) (required : HistoryFloor)
    (i k : ℕ) (plan : SpatialGridPriceBook) : Prop :=
  let history := plan.quoteHistory i
  let price := HistoryMenu.tariff menu i history k
  minimum i ≤ (k:ℝ) ∧ required i history < (k:ℝ) ∧
    ModeEntry (q:=q) j dual basis ag geometry collar
      orders loss (fun _ ↦ price) minimum raw metric i plan ∧
    plan.seed i = sampledSeed ag geometry i (loss i) (price.reserve n i k (raw i) metric) ∧
    MeanReserve n i k (raw i) metric (plan.seed i) ∧
    ∀ t, ChargedSamplingPrice (q:=q) j dual basis ag geometry collar
      (orders i) (loss i) i plan (menu i history k t)

variable {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
  {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test} {required : HistoryFloor}
  {i k : ℕ} {plan past : SpatialGridPriceBook}

theorem menu_receipt_of_offer
    (prior : ∀ l < i, plan.AgreesAt past l)
    (large : minimum i ≤ (k:ℝ)) (strict : required i (past.quoteHistory i) < (k:ℝ)) :
    let price := HistoryMenu.tariff menu i (past.quoteHistory i) k
    ModeEntry (q:=q) j dual basis ag geometry collar
      orders loss (fun _ ↦ price) minimum raw metric i plan →
    plan.seed i = sampledSeed ag geometry i (loss i) (price.reserve n i k (raw i) metric) →
    MeanReserve n i k (raw i) metric (plan.seed i) →
    MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      menu required i k plan := by
  intro price accepted seed reserve
  unfold MenuReceipt
  rw [quoteHistory_eq prior]
  refine ⟨large,strict,accepted,seed,reserve,?_⟩
  intro t
  exact SamplingEntry.pays_covered (q:=q) j dual basis ag geometry collar accepted.1
    (HistoryMenu.pays menu i (past.quoteHistory i) k t)

/-- A past payment is uniform across all later offers. The equality of
histories uses every earlier row. Only the current row is transported
by locality, with precisely the same menu and reserve index. -/
theorem HistoryModeEntry.uniform_menu
    (paid : HistoryModeEntry (q:=q) j dual basis ag geometry collar
      orders loss minimum raw metric (HistoryMenu.tariff menu) required i past) :
    ∃ k : ℕ, ∀ plan : SpatialGridPriceBook, (∀ l ≤ i, plan.AgreesAt past l) →
      MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
        menu required i k plan := by
  obtain ⟨index,large,strict,accepted,seed,reserve⟩ := paid
  refine ⟨index,?_⟩
  intro plan through
  let price := HistoryMenu.tariff menu i (past.quoteHistory i) index
  obtain ⟨motion,charge,inverse,kernel,actual⟩ := through i le_rfl
  have agree : past.AgreesAt plan i :=
    ⟨motion.symm,charge.symm,inverse.symm,kernel.symm,actual.symm⟩
  have nextPaid := modeEntry_local (q:=q) j dual basis ag geometry collar orders loss
    (fun _ ↦ price) minimum raw metric i past plan agree accepted
  refine menu_receipt_of_offer (q:=q) j dual basis ag geometry collar
    (past:=past) (fun l h ↦ through l h.le) large strict nextPaid (actual.trans seed) ?_
  rw [actual]
  exact reserve

theorem MenuReceipt.history_entry
    (paid : MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      menu required i k plan) :
    HistoryModeEntry (q:=q) j dual basis ag geometry collar
      orders loss minimum raw metric (HistoryMenu.tariff menu) required i plan := by
  obtain ⟨large,strict,accepted,seed,reserve,_⟩ := paid
  exact ⟨k,large,strict,accepted,seed,reserve⟩

#print axioms HistoryMenu
#print axioms HistoryMenu.tariff
#print axioms HistoryMenu.pays
#print axioms HistoryMenu.tariff_totals
#print axioms HistoryMenu.tariff_zero
#print axioms MenuReceipt
#print axioms menu_receipt_of_offer
#print axioms HistoryModeEntry.uniform_menu
#print axioms MenuReceipt.history_entry

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
