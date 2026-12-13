import CriticalEmbedding.Feedback.FundedShapeComparison
import CriticalEmbedding.Feedback.FundedShapeMotion
import CriticalEmbedding.Feedback.FundedSlopeWindow

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open CriticalEmbedding.Phase1
open Endpoint NewBatch09 Smoothing Installation Installation.FirstJetClass
open Installation.PolarGap Installation.NativeAccelerationJets Installation.TerminalMetricBudget
open Installation.TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget
open Correction.Phase1 Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators NNReal InnerProductSpace

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {I : Type*} [Fintype I] {P : I → ℝ} {J : ℕ} {U Z : Set (CriticalEmbedding.E n)}
  {μ β H : ℝ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Slots" => (Fin n × Fin n)
variable {f g : X → Y} {x : X}

/-- Pay the old normal term without changing the domain of the updated map.
The remaining high price is the one attached to the actual smoothing order. -/
theorem FundedShapeComparison.undivided
    (l : I) (paid : FundedShapeComparison J U μ β f g (P l) H)
    (low : FundedShapeLow U Z μ f g) (op : IsOpen U) (hx : x ∈ U) (hz : x ∈ Z)
    (hp : 0 < μ) (one : 1 ≤ J) (cheap : μ * (1 + ∑ i, |P i|)^(J+1) < 1) :
    ‖nativeSecondFormArray g x‖ ≤ Real.sqrt μ + μ * (H + 1/96) := by
  have val := paid.divided low op hx hz
  calc
    _ = ‖μ • (μ⁻¹ • nativeSecondFormArray g x)‖ := by
      rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
    _ = μ * ‖μ⁻¹ • nativeSecondFormArray g x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    _ ≤ μ * (P l + H + 1/96) := mul_le_mul_of_nonneg_left val hp.le
    _ = μ * P l + μ * (H + 1/96) := by rw [add_assoc,mul_add]
    _ ≤ _ := add_le_add (funded_room_sqrt_price hp one cheap l) le_rfl

/-- A frozen scalar shape test uses exactly the corresponding two basis vectors. -/
theorem funded_slope_slot_norm (μ : ℝ) (g : X → Y) (x : X) (b : Slots) :
    ‖fundedShapeSlot μ g x b‖ ≤
      ‖μ⁻¹ • nativeSecondFormArray g x‖ * ‖nativeSlotBasis n b.1‖ * ‖nativeSlotBasis n b.2‖ := by
  let B := μ⁻¹ • nativeSecondFormArray g x
  let u := nativeSlotBasis n b.1
  let v := nativeSlotBasis n b.2
  change ‖innerSL ℝ (B u v)‖ ≤ ‖B‖ * ‖u‖ * ‖v‖
  rw [innerSL_apply_norm]
  exact ((B u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg _))

/-- No smoothness of the slot field is required because it is frozen at x.
The evaluation point z of the aggregate operator may be in another chart. -/
theorem funded_slope_shape_jet (μ : ℝ) (g : X → Y) (x : X) (b : Slots)
    (A : X → V →L[ℝ] Y) (z : X) (i : ℕ) :
    fundedShapeJet (fundedShapeSlot μ g x b) A z i ≤
      ‖μ⁻¹ • nativeSecondFormArray g x‖ * ‖nativeSlotBasis n b.1‖ * ‖nativeSlotBasis n b.2‖ *
        ‖iteratedFDeriv ℝ i A z‖ := by
  let slot := fundedShapeSlot μ g x b
  let L := (ContinuousLinearMap.compL ℝ V Y ℝ) slot
  have bound : ‖L‖ ≤ ‖slot‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v ↦ slot.opNorm_comp_le v)
  exact (L.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ i A z)).trans
    (mul_le_mul_of_nonneg_right (bound.trans (funded_slope_slot_norm μ g x b)) (norm_nonneg _))

/-- A single posted power bound charges all orders of the frozen test.
The factor still owed by the high update is linear in the actual slope. -/
theorem FundedShapeComparison.slope_jet
    (l : I) (paid : FundedShapeComparison J U μ β f g (P l) H)
    (low : FundedShapeLow U Z μ f g) (op : IsOpen U) (hx : x ∈ U) (hz : x ∈ Z)
    (hp : 0 < μ) (one : 1 ≤ J) (cheap : μ * (1 + ∑ i, |P i|)^(J+1) < 1)
    (b : Slots) (A : X → V →L[ℝ] Y) (z : X) (i : ℕ) :
    μ * fundedShapeJet (fundedShapeSlot μ g x b) A z i ≤
      (Real.sqrt μ + μ * (H + 1/96)) * ‖nativeSlotBasis n b.1‖ * ‖nativeSlotBasis n b.2‖ *
        ‖iteratedFDeriv ℝ i A z‖ := by
  have base : μ * ‖μ⁻¹ • nativeSecondFormArray g x‖ ≤ Real.sqrt μ + μ * (H + 1/96) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← mul_assoc,
      mul_inv_cancel₀ hp.ne',one_mul]
    exact FundedShapeComparison.undivided l paid low op hx hz hp one cheap
  refine (mul_le_mul_of_nonneg_left (funded_slope_shape_jet μ g x b A z i) hp.le).trans ?_
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right base (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)

#print axioms FundedShapeComparison.undivided
#print axioms funded_slope_slot_norm
#print axioms funded_slope_shape_jet
#print axioms FundedShapeComparison.slope_jet

end CriticalEmbedding.Convergence
end
