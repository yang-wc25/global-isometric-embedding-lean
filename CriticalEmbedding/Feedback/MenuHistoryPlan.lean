import CriticalEmbedding.Feedback.SpatialMenuHistory
import CriticalEmbedding.Feedback.FundedInitialReserve

/-!
# One installation plan paying every menu

Choose sampling orders before seeing the tariff. If no book paid the
entire history, the prefix theorem with an empty failure set would
produce an unavoidable failure at a finite stage. At that stage an
integer above the two finite bounds gives a contradiction.

Only after fixing the book do we select its indices. Each chosen index
also works on all continuations preserving its prefix.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1

local notation "Pos" => {v : ℝ // 0 < v}
universe u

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

theorem exists_menu_history_plan (loss : ℕ → SamplingLosses Test)
    (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) :
    ∃ orders : ℕ → SamplingOrders,
    ∀ {Tag : Type u} [Fintype Tag] (menu : HistoryMenu Tag Test) (required : HistoryFloor),
    let allowed := QuotedModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
    let paid := HistoryModeEntry (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.tariff menu) required
    let receipt := MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      menu required
    ∃ plan : SpatialGridPriceBook, plan.InitialMeanPaid ∧ (∀ i, allowed i plan) ∧
      (∀ i, paid i plan) ∧ ∃ index : ℕ → ℕ, (∀ i, receipt i (index i) plan) ∧
      ∀ i (other : SpatialGridPriceBook), (∀ t ≤ i, other.AgreesAt plan t) →
        receipt i (index i) other := by
  classical
  obtain ⟨orders,choosePrefix⟩ := exists_history_mode_prefix (q:=q) j dual basis ag geometry collar
    loss minimum raw metric
  refine ⟨orders,?_⟩
  intro Tag finite menu required allowed paid receipt
  have full : ∃ plan : SpatialGridPriceBook, (∀ i, allowed i plan) ∧ (∀ i, paid i plan) := by
    by_contra missing
    have impossible (plan : SpatialGridPriceBook) (all : ∀ i, allowed i plan)
        (funded : ∀ i, paid i plan) : ∃ _i : ℕ, False :=
      False.elim (missing ⟨plan,all,funded⟩)
    obtain ⟨r,past,_,_,_,forced⟩ := choosePrefix (HistoryMenu.tariff menu) required
      (fun _ _ ↦ False) impossible
    obtain ⟨k,above⟩ := exists_nat_gt (max (minimum r) (required r (past.quoteHistory r)))
    obtain ⟨_,_,_,_,_,_,_,_,hit⟩ := forced k ((le_max_left _ _).trans above.le)
      ((le_max_right _ _).trans_lt above)
    exact hit
  obtain ⟨plan,all,funded⟩ := full
  have uniform (i : ℕ) : ∃ k : ℕ, ∀ other : SpatialGridPriceBook,
      (∀ t ≤ i, other.AgreesAt plan t) → receipt i k other :=
    HistoryModeEntry.uniform_menu (q:=q) j dual basis ag geometry collar
      (menu:=menu) (funded i)
  choose index through using uniform
  have current (i : ℕ) : receipt i (index i) plan :=
    through i plan (fun t _ ↦ AgreesAt.refl plan t)
  have first : MeanReserve n 0 (index 0) (raw 0) metric (plan.seed 0) :=
    (current 0).2.2.2.2.1
  exact ⟨plan,first.2.2.2.2.1,all,funded,index,current,through⟩

#print axioms exists_menu_history_plan

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
