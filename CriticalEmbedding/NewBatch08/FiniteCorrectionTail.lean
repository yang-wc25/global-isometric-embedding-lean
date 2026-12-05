import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Actual finite correction tails and surviving positive margins

Every term has positive degree. Scaling its input price by the slow length
turns the actual sum into a first-order small error in the ratio of lengths.
The finite family can be empty, can repeat degrees, and can contain signed
coefficients. No regularity of a desired square root is assumed.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace CriticalEmbedding.NewBatch08

variable {ι : Type*}

/-- A finite tail of positive degrees is bounded by one power of the small
ratio, using only the actual scaled absolute values of its coefficients. -/
theorem finite_positive_degree_tail_abs_le (I : Finset ι) (degree : ι → ℕ)
    (r C : ι → ℝ) {d ell : ℝ} (hell : 0 < ell) (hd : 0 ≤ d)
    (hsmall : d / ell ≤ 1) (hdegree : ∀ a ∈ I, 1 ≤ degree a)
    (hprice : ∀ a ∈ I, ell ^ degree a * |r a| ≤ C a) :
    |∑ a ∈ I, d ^ degree a * r a| ≤ (d / ell) * ∑ a ∈ I, C a := by
  have hratio : 0 ≤ d / ell := div_nonneg hd hell.le
  have hterm (a : ι) (ha : a ∈ I) : |d ^ degree a * r a| ≤ (d / ell) * C a := by
    have hC : 0 ≤ C a := (mul_nonneg (pow_nonneg hell.le _) (abs_nonneg _)).trans (hprice a ha)
    have hpow : (d / ell) ^ degree a * ell ^ degree a = d ^ degree a := by
      rw [← mul_pow, div_mul_cancel₀ _ hell.ne']
    calc
      |d ^ degree a * r a| = d ^ degree a * |r a| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hd _)]
      _ = (d / ell) ^ degree a * (ell ^ degree a * |r a|) := by
        rw [← mul_assoc, hpow]
      _ ≤ (d / ell) ^ degree a * C a :=
        mul_le_mul_of_nonneg_left (hprice a ha) (pow_nonneg hratio _)
      _ ≤ (d / ell) * C a :=
        mul_le_mul_of_nonneg_right
          (pow_le_of_le_one hratio hsmall (Nat.ne_of_gt (hdegree a ha))) hC
  calc
    _ ≤ ∑ a ∈ I, |d ^ degree a * r a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ I, (d / ell) * C a := Finset.sum_le_sum hterm
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Half of a true positive baseline survives the full signed finite tail
when the ratio times the total input price is at most half the margin. -/
theorem finite_correction_preserves_margin (I : Finset ι) (degree : ι → ℕ)
    (r C : ι → ℝ) {d ell baseline m : ℝ} (hell : 0 < ell) (hd : 0 ≤ d)
    (hsmall : d / ell ≤ 1) (hdegree : ∀ a ∈ I, 1 ≤ degree a)
    (hprice : ∀ a ∈ I, ell ^ degree a * |r a| ≤ C a)
    (hbaseline : m ≤ baseline) (hbudget : (d / ell) * ∑ a ∈ I, C a ≤ m / 2) :
    m / 2 ≤ baseline + ∑ a ∈ I, d ^ degree a * r a := by
  have htail := (finite_positive_degree_tail_abs_le I degree r C hell hd hsmall hdegree hprice).trans hbudget
  have hneg := (abs_le.mp htail).1
  linarith

/-- A strictly positive reserve follows for the same assembled expression,
without choosing a replacement coefficient or dropping any tail term. -/
theorem finite_correction_pos (I : Finset ι) (degree : ι → ℕ)
    (r C : ι → ℝ) {d ell baseline m : ℝ} (hell : 0 < ell) (hd : 0 ≤ d)
    (hsmall : d / ell ≤ 1) (hdegree : ∀ a ∈ I, 1 ≤ degree a)
    (hprice : ∀ a ∈ I, ell ^ degree a * |r a| ≤ C a)
    (hm : 0 < m) (hbaseline : m ≤ baseline)
    (hbudget : (d / ell) * ∑ a ∈ I, C a ≤ m / 2) :
    0 < baseline + ∑ a ∈ I, d ^ degree a * r a :=
  (half_pos hm).trans_le
    (finite_correction_preserves_margin I degree r C hell hd hsmall hdegree hprice hbaseline hbudget)

#print axioms finite_positive_degree_tail_abs_le
#print axioms finite_correction_preserves_margin
#print axioms finite_correction_pos

end CriticalEmbedding.NewBatch08
