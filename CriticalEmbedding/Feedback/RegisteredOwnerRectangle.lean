import CriticalEmbedding.Feedback.RegisteredVisitOrders
import CriticalEmbedding.Convergence.PhysicalReachedSlotOrders

/-! Backward slot prices for the compensated completion on the actual
Schwartz rectangle. The one extra output derivative is charged on both
axes before applying the physical inverse. -/
noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
open CriticalEmbedding.Feedback.PhysicalBand CriticalEmbedding.Feedback
set_option backward.isDefEq.respectTransparency false

def registeredVisitNeed (n k : ℕ) :=
  registeredL2Weight n + 2 * registeredDoubleOrder n (k+1) (k+1)

set_option maxRecDepth 4096 in
private theorem registered_paid_axes (n J : ℕ) :
    ∀ z ∈ paidRowRectangle J J (restoredSlot n),
      z.1 ≤ registeredL2Weight n + 2*registeredDoubleOrder n J J ∧
      z.2 ≤ registeredDoubleOrder n J J := by
  have inner (s : Finset (ℕ×ℕ)) (b : ℕ×ℕ)
      (sub : s ⊆ Finset.Iic b) : ∀ z ∈ s, z.1 ≤ b.1 ∧ z.2 ≤ b.2 := by
    intro z hz
    have inBox : z ∈ Finset.Iic b := sub hz
    exact Finset.mem_Iic.mp inBox
  exact inner (paidRowRectangle J J (restoredSlot n))
    (registeredL2Weight n + 2*registeredDoubleOrder n J J,registeredDoubleOrder n J J)
    (paidRowRectangle_bounds n J J)

theorem registered_owner_rectangle {n r : ℕ} (par : PhysicalFeedbackParameters n r)
    {q₀ : ℕ} {need : ℕ → ℕ} {degree : Fin (refinement_depth r).choose → ℕ} {order : ℕ}
    (bought : RegisteredBandOrdersAt par q₀ need degree order) (m top : ℕ) :
    let ℓ := ⌈4096 / blockExponent r⌉₊
    let grid := historyGrade (refinement_depth r).choose (firstMeanOrder n r) need
    let bill := registeredShapeOrder n top + 2 + registeredL2Weight n / 2
    let terminal := max (max (8*(grid 0+1)+1) (m+3*ℓ+6)) bill
    let grade := fun i : ℕ => registeredVisitLift (registeredVisitNeed n) q₀ terminal (ℓ-i)
    let actual := max order (grade 0+2)
    4096 / blockExponent r ≤ ((ℓ+1:ℕ):ℝ) ∧
    (∀ i, m + 3*ℓ + 6 ≤ grade i ∧ bill ≤ grade i ∧ grade i + 2 ≤ actual) ∧
    (∀ t : Fin (refinement_depth r).choose, ∀ i,
      8*(grid t.succ+1)+1 ≤ grade i) ∧
    (∀ i < ℓ,
              let J := grade (i+1)+1
              ∀ z ∈ paidRowRectangle J J (restoredSlot n),
                z.1+2*q₀+3 ≤ grade i ∧ z.2+2*q₀+3 ≤ grade i) ∧
    RegisteredBandOrdersAt par q₀ need degree actual := by
  intro ℓ grid bill terminal grade actual
  obtain ⟨length,_,limit,paid,next,highest,_,late⟩ :=
    registered_owner_orders par bought m bill (registeredVisitNeed n)
  refine ⟨length,?_,paid,?_,late⟩
  · intro i
    obtain ⟨a,b⟩ := limit i
    exact ⟨(le_max_right _ _).trans ((le_max_left _ _).trans a),
      (le_max_right _ _).trans a,(Nat.add_le_add_right b 2).trans highest⟩
  · intro i hi J z hz
    have allowance : registeredL2Weight n + 2*registeredDoubleOrder n J J + 2*q₀+3 ≤ grade i :=
      (next i hi).2
    obtain ⟨width,height⟩ := registered_paid_axes n J z hz
    constructor <;> omega

#print axioms registered_owner_rectangle
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
