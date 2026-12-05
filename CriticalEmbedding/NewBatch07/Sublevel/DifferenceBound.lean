import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Bounds on finite divided differences

The nodes are genuine real numbers. Their separation bounds every denominator
in the Lagrange formula. No hypothesis on a derivative or on a sublevel measure
is folded into these algebraic statements.
-/

open scoped BigOperators

namespace CriticalEmbedding.NewBatch07.Sublevel

/-- Separation gives the full product lower bound for one interpolation node. -/
theorem pow_le_abs_node_product {a : ℕ} (x : Fin (a + 1) → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : Pairwise fun i j => δ ≤ |x i - x j|) (i : Fin (a + 1)) :
    δ ^ a ≤ |∏ j ∈ Finset.univ.erase i, (x i - x j)| := by
  classical
  rw [Finset.abs_prod]
  have hprod : (∏ _j ∈ Finset.univ.erase i, δ) ≤
      ∏ j ∈ Finset.univ.erase i, |x i - x j| := by
    apply Finset.prod_le_prod₀ (fun _ _ => hδ)
    intro j hj
    exact hsep (Finset.ne_of_mem_erase hj).symm
  simpa using hprod

/-- A coarse but uniform estimate suffices for the broad sublevel exponent. -/
theorem abs_dividedDifference_le {a : ℕ} (x y : Fin (a + 1) → ℝ)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    (hsep : Pairwise fun i j => δ ≤ |x i - x j|)
    (hval : ∀ i, |y i| ≤ t) :
    |∑ i, y i / ∏ j ∈ Finset.univ.erase i, (x i - x j)| ≤
      ((a + 1 : ℕ) : ℝ) * t / δ ^ a := by
  classical
  calc
    |∑ i, y i / ∏ j ∈ Finset.univ.erase i, (x i - x j)|
        ≤ ∑ i, |y i / ∏ j ∈ Finset.univ.erase i, (x i - x j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (a + 1), t / δ ^ a := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_div]
      exact div_le_div₀ ht (hval i) (pow_pos hδ a)
        (pow_le_abs_node_product x hδ.le hsep i)
    _ = ((a + 1 : ℕ) : ℝ) * t / δ ^ a := by simp [mul_div_assoc]

/-- The factorial conversion from a divided difference to an ordinary
derivative is kept explicit. -/
theorem abs_factorial_mul_dividedDifference_le {a : ℕ}
    (x y : Fin (a + 1) → ℝ) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    (hsep : Pairwise fun i j => δ ≤ |x i - x j|)
    (hval : ∀ i, |y i| ≤ t) :
    |(a.factorial : ℝ) * ∑ i, y i / ∏ j ∈ Finset.univ.erase i, (x i - x j)| ≤
      (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) * t / δ ^ a := by
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    (a.factorial : ℝ) * |∑ i, y i / ∏ j ∈ Finset.univ.erase i, (x i - x j)|
        ≤ (a.factorial : ℝ) * (((a + 1 : ℕ) : ℝ) * t / δ ^ a) :=
      mul_le_mul_of_nonneg_left (abs_dividedDifference_le x y hδ ht hsep hval)
        (Nat.cast_nonneg _)
    _ = (a.factorial : ℝ) * ((a + 1 : ℕ) : ℝ) * t / δ ^ a := by ring

end CriticalEmbedding.NewBatch07.Sublevel
