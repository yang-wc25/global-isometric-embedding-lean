import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryBudgets
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-!
# The fourth density in the two spatial prices

The normalized density coefficients acquire the common factor
`(h^e)^(-3) * h^(-e/32)`. The actual carrier radius acquires its square
root. Both prices retain the same fixed chart and grid factors, so the
remaining power of the amplitude can be purchased before the state.
-/

noncomputable section
open scoped NNReal
namespace CriticalEmbedding.Convergence

/-- Exact radius after multiplication of the density by the fourth gain. -/
def fourthSourceRadius (gain : ℝ) (radius : ℝ≥0) : ℝ≥0 :=
  ⟨Real.sqrt gain * (radius:ℝ), mul_nonneg (Real.sqrt_nonneg _) radius.property⟩

theorem fourthSourceRadius_covers (gain : ℝ) (hg : 0 ≤ gain)
    (mass sheet : ℝ≥0) (fee : ℝ) (radius : ℝ≥0)
    (paid : Real.sqrt mass * Real.sqrt ((sheet:ℝ)*fee) ≤ (radius:ℝ)) :
    Real.sqrt mass * Real.sqrt ((sheet:ℝ)*(gain*fee)) ≤
      (fourthSourceRadius gain radius:ℝ) := by
  rw [mul_left_comm (sheet:ℝ) gain,Real.sqrt_mul hg,mul_left_comm _ (Real.sqrt gain)]
  exact mul_le_mul_of_nonneg_left paid (Real.sqrt_nonneg gain)

/-- The margin is uniform in the block index. -/
theorem fourth_source_gain_margin (r : ℕ) {h : ℝ} (hp : 0 < h) (small : h ≤ 1) :
    let e := blockExponent r
    Real.sqrt ((h^e)^(-3:ℝ)*h^(-(e/32))) * h^(3/160:ℝ) ≤ h^(1/64:ℝ) := by
  intro e
  rw [← Real.rpow_mul hp.le,← Real.rpow_add hp,Real.sqrt_eq_rpow,
    ← Real.rpow_mul hp.le,← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_ge hp small
  have under : e ≤ 1/32768 := blockExponent_le r
  linarith only [under]

/-- Prepay both the movement and the projected strain. All prices are
read before the amplitude, including the number of angular marks. -/
theorem exists_fourth_source_entry (n tags : ℕ) (radius : ℝ≥0)
    (movement projection : ℝ) :
    ∃ entry : {b : ℝ // 0 < b}, (entry:ℝ) ≤ 1 ∧
      ∀ (r : ℕ) (h : ℝ), 0 < h → h ≤ (entry:ℝ) →
      let e := blockExponent r
      let gain := (h^e)^(-3:ℝ)*h^(-(e/32))
      let amount := spatialPrimaryTotalPrice n tags 1 2 (fourthSourceRadius gain radius)
      amount * movement * h^(3/160:ℝ) ≤ 1 ∧
      amount * projection * h^(3/160:ℝ) ≤ 1 := by
  let base := spatialPrimaryTotalPrice n tags 1 2 radius
  let cost := max |base*movement| |base*projection|
  have nonnegative : 0 ≤ cost := (abs_nonneg _).trans (le_max_left _ _)
  have ticket := fixedSourceThreshold_spec nonnegative
    (show (0:ℝ) < 1/64 by norm_num) zero_lt_one
  refine ⟨⟨_,ticket.1⟩,ticket.2.1.le,?_⟩
  intro r h hp fit e gain amount
  have small := fit.trans ticket.2.1.le
  have settled := ticket.2.2 h 1 hp fit zero_lt_one le_rfl 1 le_rfl cost nonnegative le_rfl
  rw [one_mul,pow_one,mul_comm _ cost] at settled
  have scale : amount = base * Real.sqrt gain := by
    change spatialPrimaryTotalPrice n tags 1 2 (fourthSourceRadius gain radius) =
      spatialPrimaryTotalPrice n tags 1 2 radius * Real.sqrt gain
    unfold spatialPrimaryTotalPrice
    rw [show (fourthSourceRadius gain radius:ℝ) = Real.sqrt gain * (radius:ℝ) from rfl]
    rw [mul_comm (Real.sqrt gain) (radius:ℝ),← mul_assoc]
  have pay (v : ℝ) (under : |base*v| ≤ cost) : amount*v*h^(3/160:ℝ) ≤ 1 := by
    have margin : Real.sqrt gain * h^(3/160:ℝ) ≤ h^(1/64:ℝ) :=
      fourth_source_gain_margin r hp small
    calc
      _ = (base*v) * (Real.sqrt gain * h^(3/160:ℝ)) := by
            rw [scale,mul_right_comm base (Real.sqrt gain) v,mul_assoc]
      _ ≤ cost * (Real.sqrt gain * h^(3/160:ℝ)) :=
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans under)
              (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hp.le _))
      _ ≤ cost * h^(1/64:ℝ) := mul_le_mul_of_nonneg_left margin nonnegative
      _ ≤ 1 := settled
  exact ⟨pay movement (le_max_left _ _),pay projection (le_max_right _ _)⟩

#print axioms fourthSourceRadius_covers
#print axioms fourth_source_gain_margin
#print axioms exists_fourth_source_entry

end CriticalEmbedding.Convergence
end
