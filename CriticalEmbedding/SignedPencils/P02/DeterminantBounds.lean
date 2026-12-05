import CriticalEmbedding.SignedPencils.P02.GapCoefficient
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-! # Upper bound for the determinant on a singular-value gap

The integer matrix at a gap of size `j` has entries `a_{j+1+i-q}`. The
uniform determinant upper bound of manuscript lines 1856–1863 follows by
bounding the explicit binomial coefficients of lines 1819–1821, then
summing the determinant expansion.  Each permutation has the same sum
of subscripts, `(j+1)^2`.
-/

namespace CriticalEmbedding.SignedPencils.P02

/-- Bound the explicit gap coefficient by a binomial expansion. -/
theorem gapCoefficient_le_pow (n : ℕ) (hn : 1 ≤ n) (s : ℕ) :
    gapCoefficient n s ≤ (3*n)^s := by
  cases s with
  | zero => simp
  | succ t =>
    change (∑ u ∈ Finset.range (t+1), 2^u * n.choose (u+1) * t.choose u) ≤ _
    calc
      _ ≤ ∑ u ∈ Finset.range (t+1), 2^u * n^(u+1) * t.choose u := by
        apply Finset.sum_le_sum
        intro u hu
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_pow n (u+1)))
      _ = n * (2*n+1)^t := by
        rw [add_pow, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        simp only [mul_pow, one_pow, mul_one, pow_succ, Nat.cast_id]
        ring
      _ ≤ (3*n) * (3*n)^t := by
        apply Nat.mul_le_mul (by omega)
        exact Nat.pow_le_pow_left (by omega) t
      _ = (3*n)^(t+1) := by rw [pow_succ, Nat.mul_comm (3*n)]

/-- All selected row indices exceed all selected column indices in the gap minor. -/
def gapIndex {j : ℕ} (i q : Fin (j+1)) : ℕ := j+1+i.val-q.val

/-- Integer matrix in the adjugate argument at the `j`-th spectral gap. -/
def gapMatrix (n j : ℕ) : Matrix (Fin (j+1)) (Fin (j+1)) ℤ :=
  fun i q => (gapCoefficient n (gapIndex i q) : ℤ)

/-- The paper's integer `D_j` (manuscript lines 1832–1837). -/
def gapDeterminant (n j : ℕ) : ℤ := (gapMatrix n j).det

@[simp] theorem gapDeterminant_zero (n : ℕ) : gapDeterminant n 0 = n := by
  simp [gapDeterminant, gapMatrix, gapIndex]

/-- The index budget of an individual Leibniz summand is independent of its permutation. -/
theorem sum_gapIndex_perm (j : ℕ) (σ : Equiv.Perm (Fin (j+1))) :
    ∑ i, gapIndex (σ i) i = (j+1)^2 := by
  have hperm : (∑ i : Fin (j+1), (σ i).val) = ∑ i : Fin (j+1), i.val :=
    Equiv.sum_comp σ (fun i => i.val)
  have h : (∑ i, gapIndex (σ i) i) + (∑ i : Fin (j+1), i.val) =
      (j+1)*(j+1) + ∑ i : Fin (j+1), i.val := by
    calc
      _ = ∑ i, (gapIndex (σ i) i + i.val) := Finset.sum_add_distrib.symm
      _ = ∑ i, (j+1+(σ i).val) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Nat.sub_add_cancel (by have := i.isLt; omega)
      _ = _ := by rw [Finset.sum_add_distrib, hperm]; simp
  simpa only [pow_two] using (Nat.add_right_cancel h)

private theorem permutationProduct_le (n j : ℕ) (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin (j+1))) :
    (∏ i, gapCoefficient n (gapIndex (σ i) i)) ≤ (3*n)^((j+1)^2) := by
  calc
    _ ≤ ∏ i, (3*n)^(gapIndex (σ i) i) := by
      exact Finset.prod_le_prod fun i _ => gapCoefficient_le_pow n hn _
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, sum_gapIndex_perm]

/-- Uniform bound in manuscript line 1862, with the paper's actual matrix and coefficients. -/
theorem abs_gapDeterminant_le (n j : ℕ) (hn : 1 ≤ n) :
    |gapDeterminant n j| ≤ ((j+1).factorial : ℤ) * (3*(n:ℤ))^((j+1)^2) := by
  classical
  let B : ℤ := (3*(n:ℤ))^((j+1)^2)
  unfold gapDeterminant
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin (j+1)),
        |((Equiv.Perm.sign σ : ℤ) : ℤ) * ∏ i, gapMatrix n j (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin (j+1)), B := by
      apply Finset.sum_le_sum
      intro σ hσ
      have hsign : |((Equiv.Perm.sign σ) : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      rw [abs_mul, hsign, one_mul]
      have hnonneg : 0 ≤ ∏ i, gapMatrix n j (σ i) i :=
        Finset.prod_nonneg fun _ _ => Int.natCast_nonneg _
      rw [abs_of_nonneg hnonneg]
      dsimp [B, gapMatrix]
      exact_mod_cast permutationProduct_le n j hn σ
    _ = _ := by simp [B, Fintype.card_perm]

end CriticalEmbedding.SignedPencils.P02
