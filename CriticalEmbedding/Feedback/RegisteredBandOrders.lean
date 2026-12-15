import CriticalEmbedding.Feedback.RegisteredHistoryTariff
import CriticalEmbedding.Feedback.StencilOrder

/-! Fix an order schedule on the first, price-independent parameter.
It is simultaneously valid on the reserved plan and on the compact and
full physical costs. Only their common amplitude gate depends on prices. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
open CriticalEmbedding.Feedback.PhysicalBand
set_option backward.isDefEq.respectTransparency false
local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)
open CriticalEmbedding.Feedback
set_option maxHeartbeats 2100000

/-- These are the order obligations at the prepayment of a joint layer.
The same order pays all owner derivatives, the cuts, and the top input.
No cap, price or actual sampling site occurs in the recursion. -/
def RegisteredBandOrdersAt {n r : ℕ} (par : PhysicalFeedbackParameters n r)
    (q₀ : ℕ) (need : ℕ → ℕ)
    (degree : Fin (refinement_depth r).choose → ℕ) (order : ℕ) : Prop :=
  let depth := (refinement_depth r).choose
  let N₀ := firstMeanOrder n r
  let grade := historyGrade depth N₀ need
  0 < q₀ ∧ blockExponent r / 640 ≤ stepExponent par depth * (q₀:ℝ) ∧
  blockExponent r / 1024 ≤ 2 * par.β * (q₀:ℝ) ∧
  grade 0 ≤ order ∧ N₀+3 ≤ order ∧
  (∀ t, q₀ ≤ degree t + 1) ∧
  (∀ t : Fin depth, max (grade t.succ + q₀ + n + 1) (N₀ + 3) + degree t ≤ grade t.castSucc) ∧
  (∀ t : Fin depth, grade t.succ + 1 ≤ order) ∧
  (∀ t : Fin depth, ∀ _a : ℕ, 8*(grade t.succ + 1) + 1 ≤ grade 0) ∧
  ∀ a : ℕ, (fun _ : ℕ => grade 0) a ≤ order

/-- 'More' can buy any extra finite degree as a function of the moment
order and the output grade at that band. The recursion is backwards. -/
theorem registered_band_orders_early {n r : ℕ} (par : PhysicalFeedbackParameters n r)
    (more : ℕ → ℕ → ℕ) (requested : ℕ) :
    ∃ (q₀ : ℕ) (need : ℕ → ℕ) (degree : Fin (refinement_depth r).choose → ℕ)
      (order : ℕ), requested ≤ order ∧ RegisteredBandOrdersAt par q₀ need degree order := by
  let depth := (refinement_depth r).choose
  have live : 0 < depth := (refinement_depth r).choose_spec.1
  let N₀ := firstMeanOrder n r
  obtain ⟨q₀,pos,bought⟩ := stencil_order par live
  have e := blockExponent_pos r
  have enough : blockExponent r / 1024 ≤ 2*par.β * (q₀:ℝ) := by
    have lower := (step_range par live).2
    have upper : stepExponent par depth ≤ 2*par.β := by linarith only [lower,par.beta_pos]
    exact (show blockExponent r / 1024 ≤ blockExponent r / 640 by linarith only [e]).trans
      (bought.trans (mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg q₀)))
  let need := fun k => max (k + q₀ + n + 1) (N₀+3) + (q₀ + more q₀ k)
  let grade := historyGrade depth N₀ need
  let degree := fun t : Fin depth => q₀ + more q₀ (grade t.succ)
  let order := max requested (grade 0)
  have paid := (history_grade depth N₀ need).2
  have top : grade 0 ≤ order := le_max_right _ _
  have total (t : Fin depth) : 8*(grade t.succ + 1) + 1 + 1 ≤ grade 0 :=
    (paid t).2.2.1.trans (paid t).2.2.2
  let start : Fin depth := ⟨0,live⟩
  refine ⟨q₀,need,degree,order,le_max_left _ _,pos,bought,enough,top,
    (paid start).1.trans ((paid start).2.2.2.trans top),?_,?_,?_,?_,fun _ => top⟩
  · intro t
    exact (Nat.le_add_right q₀ (more q₀ (grade t.succ))).trans (Nat.le_succ (degree t))
  · exact fun t => (paid t).2.1
  · intro t
    change grade t.succ + 1 ≤ order
    have bound := (total t).trans top
    omega
  · intro t _
    exact (Nat.le_succ _).trans (total t)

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
  {loss : ℕ → SamplingLosses Test}

/-- In particular, changing a price after electing an order cannot
silently change the band exponent. Both physical gates are paid on the
same amplitude by one cap, without introducing an equation between them. -/
theorem registered_band_orders_at_receipt
    (r : ℕ) (more : ℕ → ℕ → ℕ) (requested : ℕ) :
    ∃ (q₀ : ℕ) (need : ℕ → ℕ) (degree : Fin (refinement_depth r).choose → ℕ)
      (order : ℕ), requested ≤ order ∧
    RegisteredBandOrdersAt (earlySampling (q:=q) j dual basis ag geometry r (loss r))
      q₀ need degree order ∧
    ∀ {Tag : Type*} [Fintype Tag] {orders : ℕ → SamplingOrders} {minimum : ℕ → ℝ}
      {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test} {required : HistoryFloor}
      {k : ℕ} {plan : SpatialGridPriceBook},
    MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      menu required r k plan → 1 ≤ minimum r → ∀ fraction : Pos,
    let cost := historyFirstBook (firstMeanOrder n r) (registeredHistoryRaw (plan.seed r))
    let rates := fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let par := samplingAt (q:=q) j dual basis ag geometry plan r
    let full := pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry
      r (samplingGrade r) rates cost
    let compact := pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry
      r (samplingGrade r) rates (compactPhysicalBook cost)
    full = par ∧ compact = par ∧ RegisteredBandOrdersAt par q₀ need degree order ∧
    RegisteredBandOrdersAt full q₀ need degree order ∧
    RegisteredBandOrdersAt compact q₀ need degree order ∧
    ∃ cap : Pos, (cap:ℝ) ≤ pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry
      r (samplingGrade r) rates cost fraction ∧
      (cap:ℝ) ≤ pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry
        r (samplingGrade r) rates (compactPhysicalBook cost) fraction ∧ (cap:ℝ) < 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) → (cost.meanMovement 0:ℝ) * h^(1/40:ℝ) ≤ 3 := by
  obtain ⟨q₀,need,degree,order,high,bought⟩ := registered_band_orders_early
    (earlySampling (q:=q) j dual basis ag geometry r (loss r)) more requested
  refine ⟨q₀,need,degree,order,high,bought,?_⟩
  intro Tag _ orders minimum raw metric menu required k plan receipt positive fraction cost rates par full compact
  have nominal : par = earlySampling (q:=q) j dual basis ag geometry r (loss r) :=
    (ModeEntry.elected_prices (q:=q) j dual basis ag geometry collar receipt.2.2.1).2.2.2
  have atPlan : RegisteredBandOrdersAt par q₀ need degree order := by
    rw [nominal]
    exact bought
  obtain ⟨eq₁,eq₂,cap⟩ :=
    registered_history_common_cap (q:=q) j dual basis ag geometry collar receipt positive fraction
  refine ⟨eq₁,eq₂,atPlan,?_,?_,cap⟩
  · rw [show full = par from eq₁]
    exact atPlan
  · rw [show compact = par from eq₂]
    exact atPlan

#print axioms registered_band_orders_early
#print axioms registered_band_orders_at_receipt

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
