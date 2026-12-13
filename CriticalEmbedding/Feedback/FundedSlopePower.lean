import CriticalEmbedding.Feedback.FundedSlopeWindow
import CriticalEmbedding.Feedback.FundedShapeDerivative

noncomputable section
namespace CriticalEmbedding.Convergence
open Endpoint
open scoped BigOperators

/-- Any prescribed positive exponent is attainable by choosing the requested
order before the atlas. The order also covers the entrance requirement. -/
theorem funded_slope_degree {η : ℝ} (hη : 0 < η) :
    ∃ requested : ℕ, ∀ n : ℕ,
      1 / ((fundedNormalOrder n requested + 1 : ℕ) : ℝ) ≤ η := by
  obtain ⟨requested,buy⟩ := exists_nat_ge (1 / η)
  refine ⟨requested,?_⟩
  intro n
  have order : requested ≤ fundedNormalOrder n requested + 1 :=
    (le_max_left _ _).trans (Nat.le_succ _)
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact (div_le_iff₀ hη).mp (buy.trans (Nat.cast_le.mpr order))

variable {I : Type*} [Fintype I] {P : I → ℝ} {J : ℕ} {μ η : ℝ}

/-- A single power of the installed slope bounds the sum of all room
prices, including the harmless constant added for an empty family. -/
theorem funded_slope_price_sum (hp : 0 < μ) (hu : μ ≤ 1)
    (order : 1 / ((J+1 : ℕ) : ℝ) ≤ η)
    (cheap : μ * (1 + ∑ i, |P i|)^(J+1) < 1) :
    μ^η * (1 + ∑ i, |P i|) < 1 := by
  let S := 1 + ∑ i, |P i|
  have nn : 0 ≤ ∑ i, |P i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ S := add_nonneg zero_le_one nn
  have count : 0 < ((J+1 : ℕ) : ℝ) := by positivity
  have raised : (μ^(1 / ((J+1 : ℕ) : ℝ)) * S)^(J+1) < 1 := by
    rw [mul_pow,← Real.rpow_mul_natCast hp.le,div_mul_cancel₀ _ count.ne',Real.rpow_one]
    exact cheap
  refine (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hp hu order) hs).trans_lt ?_
  exact lt_of_not_ge fun high ↦ (not_le_of_gt raised) (one_le_pow₀ high)

/-- The same loss also bounds each fixed room separately. -/
theorem funded_slope_price (hp : 0 < μ) (hu : μ ≤ 1)
    (order : 1 / ((J+1 : ℕ) : ℝ) ≤ η)
    (cheap : μ * (1 + ∑ i, |P i|)^(J+1) < 1) (l : I) :
    μ^η * |P l| < 1 := by
  have single : |P l| ≤ ∑ i, |P i| :=
    Finset.single_le_sum (f:=fun i ↦ |P i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
  exact (mul_le_mul_of_nonneg_left (single.trans (le_add_of_nonneg_left zero_le_one))
    (Real.rpow_nonneg hp.le η)).trans_lt (funded_slope_price_sum hp hu order cheap)

/-- For a product of d copies the loss in the exponent is additive. -/
theorem funded_slope_price_power (hp : 0 < μ) (hu : μ ≤ 1)
    (order : 1 / ((J+1 : ℕ) : ℝ) ≤ η)
    (cheap : μ * (1 + ∑ i, |P i|)^(J+1) < 1) (l : I) (d : ℕ) :
    μ^(η*(d:ℝ)) * |P l|^d ≤ 1 := by
  rw [Real.rpow_mul_natCast hp.le,← mul_pow]
  exact pow_le_one₀ (mul_nonneg (Real.rpow_nonneg hp.le _) (abs_nonneg _))
    (funded_slope_price hp hu order cheap l).le

/-- Divide the payment between the old preordered price and the independently
purchased high table. All quantities on the right are fixed before the rooms. -/
theorem funded_slope_derivative_price {α L H v : ℝ} (ha : 0 < α) (hL : 0 ≤ L)
    (hp : 0 < μ) (hu : μ ≤ 1) (order : 1 / ((J+1 : ℕ) : ℝ) ≤ η)
    (cheap : μ * (1 + ∑ i, |P i|)^(J+1) < 1)
    (hv : 0 ≤ v) (unit : v ≤ 1) (high : v * H ≤ 1) (l : I) :
    let w := v * μ^η
    w * P l ≤ 1 ∧ w * (P l + H + 1/96) ≤ 1 + 1 + 1/96 ∧
      w * fundedShapeDerivativePrice α L (P l) H ≤ fundedShapeDerivativePrice α L 1 1 := by
  intro w
  have pos : 0 ≤ η := (show 0 ≤ 1 / ((J+1 : ℕ) : ℝ) by positivity).trans order
  have nn := Real.rpow_nonneg hp.le η
  have tiny := Real.rpow_le_one hp.le hu pos
  have small : w ≤ 1 := (mul_le_of_le_one_right hv tiny).trans unit
  have old : w * P l ≤ 1 := by
    dsimp only [w]
    rw [mul_assoc]
    have base : μ^η * P l ≤ 1 :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) nn).trans (funded_slope_price hp hu order cheap l).le
    exact (mul_le_of_le_one_right hv base).trans unit
  have fresh : w * H ≤ 1 := by
    dsimp only [w]
    rw [mul_comm v,mul_assoc]
    exact (mul_le_of_le_one_right nn high).trans tiny
  have extra : w * (1/96) ≤ 1/96 := mul_le_of_le_one_left (by norm_num) small
  have total : w * (P l + H + 1/96) ≤ 1 + 1 + 1/96 := by
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add old fresh) extra
  refine ⟨old,total,?_⟩
  have c₁ : 0 ≤ 1 + (2/α)*(1/2) + (2/α)*L := by positivity
  have c₂ : 0 ≤ 1 + (2/α)*L := by positivity
  unfold fundedShapeDerivativePrice
  calc
    _ = (w * P l) * (1 + (2/α)*(1/2) + (2/α)*L) +
        (w * H + w * (1/96)) * (1 + (2/α)*L) := by ring
    _ ≤ 1 * (1 + (2/α)*(1/2) + (2/α)*L) +
        (1 + 1/96) * (1 + (2/α)*L) :=
      add_le_add (mul_le_mul_of_nonneg_right old c₁)
        (mul_le_mul_of_nonneg_right (add_le_add fresh extra) c₂)
    _ = _ := by ring

#print axioms funded_slope_degree
#print axioms funded_slope_price_sum
#print axioms funded_slope_price
#print axioms funded_slope_price_power
#print axioms funded_slope_derivative_price

end CriticalEmbedding.Convergence
end
