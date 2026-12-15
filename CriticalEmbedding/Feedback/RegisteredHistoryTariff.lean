import CriticalEmbedding.Feedback.SpatialMenuHistory
import CriticalEmbedding.Feedback.HistoryGridPurchase
import CriticalEmbedding.Feedback.PhysicalCompactBook

/-! The installed tariff is fixed before the amplitude.  It already paid
the first coefficient and movement required by the history constructor.
The two new amplitude gates are intersected, not identified. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
open CriticalEmbedding.Feedback.PhysicalBand
set_option backward.isDefEq.respectTransparency false
local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)

def registeredHistoryRaw (cost : NativeGridSeedCosts) : NativeGridSeedCosts :=
  {cost with meanError := fun i ↦ if i = 0 then 1 else cost.meanError i}

private theorem registered_history_fixed (N : ℕ) (cost : NativeGridSeedCosts)
    (free : (cost.mean 0).loss = 0) (one : 1 ≤ (cost.mean 0).coefficient)
    (reserve : ((N+3:ℕ):ℝ≥0)*(cost.mean 0).coefficient ≤ cost.meanMovement 0) :
    historyFirstBook N (registeredHistoryRaw cost) = registeredHistoryRaw cost := by
  have eqn : ForcingSeedRate.fixed (cost.mean 0).coefficient = cost.mean 0 := by
    unfold ForcingSeedRate.fixed
    rw [← free]
  have means : (fun i : Fin 2 ↦ if i = 0 then ForcingSeedRate.fixed (cost.mean 0).coefficient
      else cost.mean i) = cost.mean := by
    funext i
    by_cases hi : i = 0
    · subst i; exact (if_pos rfl).trans eqn
    · exact if_neg hi
  have movements : (fun i : Fin 3 ↦ if i = 0 then
      max (cost.meanMovement 0) (((N+3:ℕ):ℝ≥0)*(cost.mean 0).coefficient)
      else cost.meanMovement i) = cost.meanMovement := by
    funext i
    by_cases hi : i = 0
    · subst i; exact (if_pos rfl).trans (max_eq_left reserve)
    · exact if_neg hi
  have error : (fun i : Fin 3 ↦ if i = 0 then max 1 ((registeredHistoryRaw cost).meanError 0)
      else (registeredHistoryRaw cost).meanError i) = (registeredHistoryRaw cost).meanError := by
    funext i
    by_cases hi : i = 0
    · subst i; simp [registeredHistoryRaw]
    · exact if_neg hi
  unfold historyFirstBook
  have initial : max 1 ((registeredHistoryRaw cost).mean 0).coefficient =
      (cost.mean 0).coefficient := max_eq_right one
  rw [initial]
  change { registeredHistoryRaw cost with
    mean := fun i ↦ if i = 0 then ForcingSeedRate.fixed (cost.mean 0).coefficient else cost.mean i
    meanMovement := fun i ↦ if i = 0 then
      max (cost.meanMovement 0) (((N+3:ℕ):ℝ≥0)*(cost.mean 0).coefficient) else cost.meanMovement i
    meanError := fun i ↦ if i = 0 then max 1 ((registeredHistoryRaw cost).meanError 0)
      else (registeredHistoryRaw cost).meanError i } = _
  rw [error,means,movements]
  rfl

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

/-- No enlargement of any of the installed fees.  The compact first
movement is three and the first error is one.  The remaining two slots,
including all determinant and primary tariffs, are unchanged. -/
theorem registered_history_at_receipt
    (receipt : MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      menu required r k plan) (positive : 1 ≤ minimum r) :
    let actual := plan.seed r
    let cost := historyFirstBook (firstMeanOrder n r) (registeredHistoryRaw actual)
    let small := compactPhysicalBook cost
    cost = registeredHistoryRaw actual ∧
    small.mean = actual.mean ∧ small.primary = actual.primary ∧
    small.primaryCount = actual.primaryCount ∧ small.determinant = actual.determinant ∧
    (small.meanMovement 0 : ℝ) = 3 ∧ small.meanError 0 = 1 ∧
    (∀ i, small.meanMovement i ≤ actual.meanMovement i ∧ small.meanError i ≤ actual.meanError i) ∧
    ∀ i, i ≠ 0 → small.meanMovement i = actual.meanMovement i ∧ small.meanError i = actual.meanError i := by
  intro actual cost small
  obtain ⟨large,_,_,installed,reserve,_⟩ := receipt
  have free : (actual.mean 0).loss = 0 := by unfold actual; rw [installed]; rfl
  have one : (1:ℝ≥0) ≤ k := by exact_mod_cast (positive.trans large)
  have size := one.trans (reserve.2.2.2.1 0)
  have fix : cost = registeredHistoryRaw actual :=
    registered_history_fixed _ actual free size reserve.2.2.1
  have move : (3:ℝ≥0) ≤ actual.meanMovement 0 := by
    have low : (3:ℝ≥0) ≤ ((firstMeanOrder n r+3:ℕ):ℝ≥0) := by
      exact_mod_cast (show 3 ≤ firstMeanOrder n r+3 by omega)
    exact low.trans ((le_mul_of_one_le_right bot_le size).trans reserve.2.2.1)
  have err : (1:ℝ≥0) ≤ actual.meanError 0 := one.trans (reserve.2.1 0).2
  unfold small
  rw [fix]
  refine ⟨rfl,rfl,rfl,rfl,rfl,(compact_physical_book _).1,?_,?_,?_⟩
  · simp only [compactPhysicalBook,registeredHistoryRaw,if_true]
  · intro i
    by_cases hi : i = 0
    · subst i
      simp only [compactPhysicalBook,registeredHistoryRaw,if_true]
      exact ⟨move,err⟩
    · simp [compactPhysicalBook,registeredHistoryRaw,hi]
  · intro i hi
    simp [compactPhysicalBook,registeredHistoryRaw,hi]

/-- One threshold for both official gates, on the very same physical
parameter as the registered obstruction. No post-state prices enter it. -/
theorem registered_history_common_cap
    (receipt : MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      menu required r k plan) (positive : 1 ≤ minimum r) (fraction : Pos) :
    let cost := historyFirstBook (firstMeanOrder n r) (registeredHistoryRaw (plan.seed r))
    let rates := fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let par := samplingAt (q:=q) j dual basis ag geometry plan r
    pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (samplingGrade r) rates cost = par ∧
    pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (samplingGrade r) rates
      (compactPhysicalBook cost) = par ∧
    ∃ cap : Pos, (cap:ℝ) ≤ pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry
      r (samplingGrade r) rates cost fraction ∧
      (cap:ℝ) ≤ pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry
        r (samplingGrade r) rates (compactPhysicalBook cost) fraction ∧ (cap:ℝ) < 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) → (cost.meanMovement 0:ℝ) * h^(1/40:ℝ) ≤ 3 := by
  intro cost rates par
  have same : pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry
      r (samplingGrade r) rates cost = par := by
    have fix : cost = registeredHistoryRaw (plan.seed r) :=
      (registered_history_at_receipt (q:=q) j dual basis ag geometry collar receipt positive).1
    rw [fix]
    unfold par samplingAt pricedGridParameters
    apply original_native_grid_parameters_of_losses
      (Key₁:=Key) (Atlas₁:=idx) (codim₁:=q) (Manifold₁:=M) j dual basis r (samplingGrade r)
    · intro i; rfl
    · rfl
    · rfl
    · intro i; rfl
  have paid := physical_compact_installation_gate (κ:=Key) (q:=q) j dual basis ag geometry
    r (samplingGrade r) rates cost fraction
  exact ⟨same,paid.1.trans same,paid.2⟩

#print axioms registered_history_at_receipt
#print axioms registered_history_common_cap

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
