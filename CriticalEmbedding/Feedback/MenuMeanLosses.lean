import CriticalEmbedding.Feedback.SpatialMenuHistory

/-!
# Mean losses from the chosen sampling menu

The first paid mean has loss zero. The second has exactly the
preassigned rectangle loss. Its inclusion in the third velocity
budget survives every choice of positive coefficients.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal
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
  {r k : ℕ} {plan : SpatialGridPriceBook}

theorem MenuReceipt.mean_losses
    (paid : MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      menu required r k plan) :
    ((plan.seed r).mean 0).loss = 0 ∧ ((plan.seed r).mean 1).loss = (loss r).secondLoss := by
  have same := paid.2.2.2.1
  rw [same]
  exact ⟨rfl,rfl⟩

theorem MenuReceipt.prepaid_mean_losses
    (paid : MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      menu required r k plan)
    (m : ℕ) (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (second : (loss r).secondLoss ≤ (costs.mean 1).loss) :
    let start := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=idx) (q:=q) (M:=M)
      j dual basis m (nativeGridFeedbackDepth n r) rates costs (nativeGridCountRate idx n)
    ∀ i : Fin 2, ((plan.seed r).mean i).loss ≤ (start.2 i.succ).loss := by
  intro start
  obtain ⟨first,last⟩ := MenuReceipt.mean_losses (q:=q) j dual basis ag geometry collar paid
  let d := nativeGridFeedbackDepth n r
  let word := (prepaidGridReturn (κ:=ℕ⊕ℕ) («ι»:=idx) (q:=q) (M:=M)
    j dual basis (rates 1) (quarticFeedbackBase m d 1) d (costs.det 1)).2
  let rest := mixedActiveSeedRate 3 costs.primaryCount (ForcingSeedRate.fixed (nativeGridCountRate idx n))
    ((ForcingSeedRate.fixed (costs.chart 1)).times ((start.1 1).positiveRate.times word))
  have third : start.2 2 = (costs.mean 1).plus rest := rfl
  intro i
  fin_cases i
  · change ((plan.seed r).mean 0).loss ≤ (start.2 1).loss
    rw [first]
    exact bot_le
  · change ((plan.seed r).mean 1).loss ≤ (start.2 2).loss
    rw [last,third]
    exact second.trans (le_max_left _ rest.loss)

#print axioms MenuReceipt.mean_losses
#print axioms MenuReceipt.prepaid_mean_losses

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
