module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CriticalEmbedding.NewBatch04

/-- Multiplying the two nonnegative Hardy weights with a common positive
denominator. This keeps the actual square-root normalization. -/
theorem sqrt_div_mul_sqrt_div (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < t) :
    Real.sqrt (a / t) * Real.sqrt (b / t) = Real.sqrt (a * b) / t := by
  rw [← Real.sqrt_mul (div_nonneg ha ht.le)]
  have hmul : a / t * (b / t) = (a * b) / (t * t) := by ring
  rw [hmul, Real.sqrt_div (mul_nonneg ha hb), Real.sqrt_mul_self ht.le]

/-- Off-diagonal creation/annihilation relation on a normalized monomial.
Here `t = degree p + m`, and `a,b` are the two positive numerator counts. -/
theorem offDiagonal_shift_identity (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < t) :
    (t + 1) *
      (Real.sqrt (a / (t + 1)) * Real.sqrt (b / (t + 1)) -
        Real.sqrt (a / t) * Real.sqrt (b / t)) =
      -(Real.sqrt (a / t) * Real.sqrt (b / t)) := by
  have ht1 : 0 < t + 1 := by linarith
  rw [sqrt_div_mul_sqrt_div a b (t + 1) ha hb ht1,
    sqrt_div_mul_sqrt_div a b t ha hb ht]
  field_simp
  ring

/-- Diagonal creation/annihilation relation, including the correct change
of the numerator when the same coordinate is raised. -/
theorem diagonal_shift_identity (a t : ℝ) (ha : 0 ≤ a) (ht : 0 < t) :
    (t + 1) *
      ((Real.sqrt ((a + 1) / (t + 1))) ^ 2 - (Real.sqrt (a / t)) ^ 2) =
      1 - (Real.sqrt (a / t)) ^ 2 := by
  have ht1 : 0 < t + 1 := by linarith
  have ha1 : 0 ≤ a + 1 := by linarith
  rw [Real.sq_sqrt (div_nonneg ha1 ht1.le),
    Real.sq_sqrt (div_nonneg ha ht.le)]
  field_simp
  ring

/-- Boundary coefficient when the annihilated coordinate was zero. -/
theorem boundary_shift_identity (t : ℝ) (ht : 0 < t) :
    t * (Real.sqrt (1 / t)) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by positivity : 0 ≤ 1 / t)]
  field_simp

/-- The exact diagonal commutator coefficient in a positive degree layer. -/
theorem diagonal_coefficient_identity (a t : ℝ) (ht : 1 < t) :
    (a + 1) / t - a / (t - 1) = (1 - a / (t - 1)) / t := by
  have ht0 : t ≠ 0 := by linarith
  have htm : t - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Sharp pointwise decay of a diagonal commutator coefficient. -/
theorem diagonal_coefficient_bounds (a t : ℝ) (ha : 0 ≤ a)
    (hat : a ≤ t - 1) (ht : 1 < t) :
    0 ≤ (a + 1) / t - a / (t - 1) ∧
      (a + 1) / t - a / (t - 1) ≤ 1 / t := by
  have ht0 : 0 < t := by linarith
  have htm : 0 < t - 1 := by linarith
  have har0 : 0 ≤ a / (t - 1) := div_nonneg ha htm.le
  have har1 : a / (t - 1) ≤ 1 := (div_le_one htm).2 hat
  rw [diagonal_coefficient_identity a t ht]
  constructor
  · exact div_nonneg (sub_nonneg.mpr har1) ht0.le
  · exact div_le_div_of_nonneg_right (by linarith) ht0.le

/-- The reciprocal difference which occurs in every off-diagonal commutator. -/
theorem reciprocal_gap_identity (t : ℝ) (ht : 1 < t) :
    1 / t - 1 / (t - 1) = -1 / (t * (t - 1)) := by
  have ht0 : t ≠ 0 := by linarith
  have htm : t - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Sharp coefficient bound; the numerator is the actual square root of the
product of the two coordinate counts. -/
theorem offDiagonal_coefficient_abs_le (a b t : ℝ)
    (hab : a * b ≤ (t - 1) ^ 2) (ht : 1 < t) :
    |Real.sqrt (a * b) * (1 / t - 1 / (t - 1))| ≤ 1 / t := by
  have ht0 : 0 < t := by linarith
  have htm : 0 < t - 1 := by linarith
  have hs : Real.sqrt (a * b) ≤ t - 1 :=
    (Real.sqrt_le_left htm.le).2 hab
  rw [reciprocal_gap_identity t ht]
  have heq : Real.sqrt (a * b) * (-1 / (t * (t - 1))) =
      -(Real.sqrt (a * b) / (t * (t - 1))) := by ring
  rw [heq, abs_neg, abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (mul_pos ht0 htm)).2
  calc
    Real.sqrt (a * b) ≤ t - 1 := hs
    _ = 1 / t * (t * (t - 1)) := by field_simp

end CriticalEmbedding.NewBatch04
