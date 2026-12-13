import CriticalEmbedding.Feedback.FundedSlopePower

import CriticalEmbedding.Feedback.FundedObservedShape
import CriticalEmbedding.Feedback.FundedSlopeComparison

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Filter Function Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open Endpoint NewBatch09 Smoothing Installation Installation.FirstJetClass
open Installation.PolarGap Installation.NativeAccelerationJets Installation.TerminalMetricBudget
open Installation.TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget
open Correction.Phase1 Correction.IntegerCarriers CriticalEmbedding.Phase1
open scoped Classical ContDiff Topology BigOperators NNReal InnerProductSpace

section FundedFirstPrices
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 200000

variable {n J : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- A first jet price in the original target units. The finite room
price disappears after multiplying by the installation slope. -/
def fundedUnscaledFirstPrice (α L μ H : ℝ) : ℝ :=
  Real.sqrt μ * (1 + (2/α)*(1/2) + (2/α)*L) +
    μ * (H+1/96) * (1 + (2/α)*L)

theorem funded_first_price_cancel {α L μ P H : ℝ} (ha : 0 < α) (hL : 0 ≤ L)
    (old : μ * P ≤ Real.sqrt μ) :
    μ * fundedShapeDerivativePrice α L P H ≤ fundedUnscaledFirstPrice α L μ H := by
  have pos : 0 ≤ 1 + (2/α)*(1/2) + (2/α)*L := by positivity
  unfold fundedShapeDerivativePrice fundedUnscaledFirstPrice
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right old pos) le_rfl)
  exact le_of_eq (by ring)

def FundedObservedFirstPrice (Z U : Set X) (α L μ P H : ℝ) (f g : X → Y) : Prop :=
  0 < α → ∀ x ∈ U, x ∈ Z →
    ‖μ⁻¹ • fderiv ℝ (fundedShapeProjection f) x‖ ≤ (2/α)*P ∧
    ‖μ⁻¹ • fderiv ℝ (fundedShapeProjection g) x‖ ≤ (2/α)*(P+H+1/96) ∧
    ‖μ⁻¹ • nativeSecondFormArray g x‖ ≤ P+H+1/96 ∧
    ‖nativeSecondFormArray g x‖ ≤ Real.sqrt μ + μ*(H+1/96) ∧
    ‖fderiv ℝ (fun y ↦ μ⁻¹ • nativeSecondFormArray g y) x‖ ≤ fundedShapeDerivativePrice α L P H ∧
    (0 ≤ L → ‖fderiv ℝ (nativeSecondFormArray g) x‖ ≤ fundedUnscaledFirstPrice α L μ H) ∧
    ∀ b : Fin n × Fin n, ‖fderiv ℝ (fun y ↦ fundedShapeSlot μ g y b) x‖ ≤
      fundedShapeDerivativePrice α L P H * ‖nativeSlotBasis n b.1‖ * ‖nativeSlotBasis n b.2‖

theorem funded_first_price_unscale {α L μ P H : ℝ} (hm : 0 < μ) (ha : 0 < α) (hL : 0 ≤ L)
    (old : μ * P ≤ Real.sqrt μ) (g : X → Y) (x : X)
    (value : ‖fderiv ℝ (fun y ↦ μ⁻¹ • nativeSecondFormArray g y) x‖ ≤
      fundedShapeDerivativePrice α L P H) :
    ‖fderiv ℝ (nativeSecondFormArray g) x‖ ≤ fundedUnscaledFirstPrice α L μ H := by
  let B := nativeSecondFormArray g
  change ‖fderiv ℝ (μ⁻¹ • B) x‖ ≤ _ at value
  rw [fderiv_const_smul_field,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm)] at value
  exact ((inv_mul_le_iff₀ hm).mp value).trans (funded_first_price_cancel ha hL old)

#print axioms funded_first_price_cancel
#print axioms funded_first_price_unscale

/-- A room-independent price in divided units. -/
def FundedWeightedShape (J : ℕ) (Z U : Set X) (α L μ H : ℝ) (g : X → Y) : Prop :=
  0 < α → 0 ≤ L → ∀ η : ℝ, 1 / ((J+1 : ℕ) : ℝ) ≤ η →
  ∀ x ∈ U, x ∈ Z →
    μ^η * ‖μ⁻¹ • nativeSecondFormArray g x‖ ≤ (1+H) * (1+1+1/96) ∧
    μ^η * ‖fderiv ℝ (fun y ↦ μ⁻¹ • nativeSecondFormArray g y) x‖ ≤
      (1+H) * fundedShapeDerivativePrice α L 1 1

theorem FundedObservedFirstPrice.power_bound {I : Type*} [Fintype I]
    {J : ℕ} {P : I → ℝ} {α L μ H : ℝ} {Z U : Set X} {f g : X → Y}
    (l : I) (paid : FundedObservedFirstPrice Z U α L μ (P l) H f g)
    (hm : 0 < μ) (unit : μ ≤ 1) (hH : 0 ≤ H)
    (cheap : μ * (1 + ∑ i, |P i|)^(J+1) < 1) :
    FundedWeightedShape J Z U α L μ H g := by
  intro ha hL η order x hx hz
  obtain ⟨_,_,size,_,first,_⟩ := paid ha x hx hz
  have h : 0 < 1+H := by positivity
  let v := (1+H)⁻¹
  have vpos : 0 ≤ v := (inv_pos.mpr h).le
  have small : v ≤ 1 := (inv_le_one₀ h).mpr (by linarith)
  have high : v*H ≤ 1 := (inv_mul_le_iff₀ h).mpr (by linarith)
  obtain ⟨_,pv,pd⟩ := funded_slope_derivative_price ha hL hm unit order cheap vpos small high l
  have positive := mul_nonneg vpos (Real.rpow_nonneg hm.le η)
  constructor
  · apply (inv_mul_le_iff₀ h).mp
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left size positive).trans pv
  · apply (inv_mul_le_iff₀ h).mp
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left first positive).trans pd

theorem FundedWeightedShape.decay {J : ℕ} {α L μ H t h : ℝ} {Z U : Set X} {g : X → Y}
    (paid : FundedWeightedShape J Z U α L μ H g) (ha : 0 < α) (hL : 0 ≤ L)
    {η σ fee ε : ℝ} (order : 1 / ((J+1 : ℕ) : ℝ) ≤ η)
    (pos : 0 ≤ σ) (hp : 0 ≤ h) (small : h ≤ t) (nn : 0 ≤ H)
    (receipt : t^σ * (1+|fee|+H) < ε) {x : X} (hx : x ∈ U) (hz : x ∈ Z) :
    h^σ * μ^η * ‖μ⁻¹ • nativeSecondFormArray g x‖ < ε * (1+1+1/96) ∧
    h^σ * μ^η * ‖fderiv ℝ (fun y ↦ μ⁻¹ • nativeSecondFormArray g y) x‖ <
      ε * fundedShapeDerivativePrice α L 1 1 := by
  obtain ⟨size,first⟩ := paid ha hL η order x hx hz
  have drop : h^σ * (1+H) < ε :=
    (mul_le_mul (Real.rpow_le_rpow hp small pos)
      (show 1+H ≤ 1+|fee|+H by linarith [abs_nonneg fee])
      (by positivity) (Real.rpow_nonneg (hp.trans small) _)).trans_lt receipt
  have finish {u v : ℝ} (hu : μ^η * u ≤ (1+H) * v) (hv : 0 < v) :
      h^σ * μ^η * u < ε * v := by
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hp σ)).trans_lt
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right drop hv
  exact ⟨finish size (by norm_num),finish first (by unfold fundedShapeDerivativePrice; positivity)⟩

#print axioms FundedObservedFirstPrice.power_bound
#print axioms FundedWeightedShape.decay

end FundedFirstPrices
end CriticalEmbedding.Convergence
end
