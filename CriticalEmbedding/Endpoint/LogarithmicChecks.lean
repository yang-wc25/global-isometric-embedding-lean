import CriticalEmbedding.Endpoint.DimensionChecks
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The dimension of the real pencil test

This is the numerical function in fixed manuscript lines 1622–1627 with corank 96.
Only its numerical size is checked here. The real high-corank existence theorem
and the geometry of a definite test subspace remain separate upstream inputs.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

/-- The paper's fixed-corank logarithmic test dimension, with `log₂ x = log x / log 2`. -/
def pencilTestDimension (n : ℕ) : ℕ :=
  ⌈8 * (96 : ℝ) ^ 3 * (Real.log (3 * (n : ℝ)) / Real.log 2) +
      8 * (96 : ℝ) ^ 2 * (Real.log 97 / Real.log 2)⌉₊ + 20

/-- A dyadic upper bound keeps the real logarithms and the natural ceiling explicit. -/
theorem pencilTestDimension_le_dyadic {n k : ℕ} (hn : 0 < n)
    (hu : n < 2 ^ (k + 1)) :
    pencilTestDimension n ≤ 8 * 96 ^ 3 * (k + 3) + 56 * 96 ^ 2 + 20 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hthree : 3 * n ≤ 2 ^ (k + 3) := by
    simp only [pow_add] at hu ⊢
    norm_num at hu ⊢
    omega
  have hlogn : Real.log (3 * (n : ℝ)) / Real.log 2 ≤ (k : ℝ) + 3 := by
    apply (div_le_iff₀ hlog2).mpr
    have hmono := Real.log_le_log (show 0 < 3 * (n : ℝ) by positivity)
      (show 3 * (n : ℝ) ≤ (2 : ℝ) ^ (k + 3) by exact_mod_cast hthree)
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] using hmono
  have hlog97 : Real.log 97 / Real.log 2 ≤ (7 : ℝ) := by
    apply (div_le_iff₀ hlog2).mpr
    have hmono := Real.log_le_log (show (0 : ℝ) < 97 by norm_num)
      (show (97 : ℝ) ≤ (2 : ℝ) ^ 7 by norm_num)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hmono
  have hceil :
      ⌈8 * (96 : ℝ) ^ 3 * (Real.log (3 * (n : ℝ)) / Real.log 2) +
          8 * (96 : ℝ) ^ 2 * (Real.log 97 / Real.log 2)⌉₊ ≤
        8 * 96 ^ 3 * (k + 3) + 56 * 96 ^ 2 := by
    apply Nat.ceil_le.mpr
    push_cast
    linarith
  exact Nat.add_le_add_right hceil 20

/-- The exact test dimension, including its ceiling, fits in the prescribed
`n / 9`-dimensional definite slice on this absolute numerical tail. -/
theorem pencilTestDimension_fits {n : ℕ} (hn : 2 ^ 40 ≤ n) :
    pencilTestDimension n + 2 ≤ n / 9 := by
  have hnpos : 0 < n := by omega
  have hbound := pencilTestDimension_le_dyadic hnpos (Nat.lt_log2_self (n := n))
  have hfit := pencilDimensionBound_fits hn
  unfold pencilDimensionBound at hfit
  omega

/-- The logarithmic part uses at most one hundredth of the dimension on this tail. -/
theorem pencilTestDimension_small {n : ℕ} (hn : 2 ^ 40 ≤ n) :
    100 * pencilTestDimension n ≤ n := by
  have hnpos : 0 < n := by omega
  have hbound := pencilTestDimension_le_dyadic hnpos (Nat.lt_log2_self (n := n))
  exact (Nat.mul_le_mul_left 100 hbound).trans (pencilDimensionBound_small hn)

/-- The integer `S` used in the Schur counts of the manuscript. -/
def ceilSqrt (n : ℕ) : ℕ := ⌈Real.sqrt (n : ℝ)⌉₊

/-- A specified uniform square-root bound has an explicit dimension-only loss budget.
The caller must prove that the same `C` bounds every relevant mark. -/
theorem sqrtLossBudget {n C J : ℕ}
    (hn : (200 * (C + 128)) ^ 2 ≤ n) (hJ : J ≤ C * ceilSqrt n) :
    100 * (J + 128 * ceilSqrt n) ≤ n := by
  have hroot : 200 * ((C : ℝ) + 128) ≤ Real.sqrt (n : ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast hn
  have hrootOne : 1 ≤ Real.sqrt (n : ℝ) := by
    have : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    linarith
  have hS : (ceilSqrt n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))).le
    dsimp [ceilSqrt]
    linarith
  have hJR : (J : ℝ) ≤ (C : ℝ) * (ceilSqrt n : ℝ) := by exact_mod_cast hJ
  have hbudget : 100 * ((J : ℝ) + 128 * (ceilSqrt n : ℝ)) ≤ (n : ℝ) := calc
    _ ≤ (100 * ((C : ℝ) + 128)) * (ceilSqrt n : ℝ) := by nlinarith
    _ ≤ (100 * ((C : ℝ) + 128)) * (2 * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    _ = (200 * ((C : ℝ) + 128)) * Real.sqrt (n : ℝ) := by ring
    _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
    _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  exact_mod_cast hbudget

/-- Combine the actual logarithmic formula and the specified square-root bound.
This does not assert that the geometric corank bound has been proved. -/
theorem schurBudget_of_corankBound {n C J : ℕ}
    (hnLog : 2 ^ 40 ≤ n) (hnSqrt : (200 * (C + 128)) ^ 2 ≤ n)
    (hJ : J ≤ C * ceilSqrt n) :
    50 * (J + 128 * ceilSqrt n + pencilTestDimension n) ≤ n :=
  jointSchurBudget (sqrtLossBudget hnSqrt hJ) (pencilTestDimension_small hnLog)

#print axioms pencilTestDimension_le_dyadic
#print axioms pencilTestDimension_fits
#print axioms pencilTestDimension_small
#print axioms sqrtLossBudget
#print axioms schurBudget_of_corankBound

end CriticalEmbedding.Endpoint
