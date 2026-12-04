import Std

namespace SignedPencilsScratch

/- This statement only checks the arithmetic in the simultaneous physical election. -/
theorem election_cost (n : Nat) (hn : 12000 ≤ n) :
    2*n + n/20 < 3916 * (n / (17*96)) := by
  omega

theorem symmetric_bad_codim : ((96-8)*(96-7))/2 = 3916 := by decide

theorem alternating_bad_codim : ((96-2)*(96-3))/2-2 = 4369 := by decide

/- In the RP argument, a positive multiple cannot be strictly smaller than its divisor. -/
theorem annihilator_exclusion (m I : Nat) (hI : 0 < I)
    (hsize : I < 2^(m-1)) : ¬ (2^(m-1) ∣ I) := by
  intro hd
  have := Nat.le_of_dvd hI hd
  omega

/- Double an affine budget with positive initial argument. -/
private theorem double_affine (x y : Nat) : x+x+y ≤ (x+y)+(x+y) := by omega

private theorem budget_aux (a b k : Nat)
    (h : 9*(a*(k+3)+b) ≤ 2^k) (t : Nat) :
    9*(a*(k+t+3)+b) ≤ 2^(k+t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have small : k + (t+1) + 3 ≤ (k+t+3) + (k+t+3) := by omega
    have scaled := Nat.mul_le_mul_left a small
    rw [Nat.mul_add a (k+t+3) (k+t+3)] at scaled
    have twice := Nat.le_trans (Nat.add_le_add_right scaled b) (double_affine _ b)
    have paid := Nat.mul_le_mul_left 9 twice
    rw [Nat.mul_add 9 (a*(k+t+3)+b) (a*(k+t+3)+b)] at paid
    rw [Nat.add_succ k t, Nat.pow_succ, Nat.mul_two]
    exact Nat.le_trans paid (Nat.add_le_add ih ih)

/- Integer half of the dyadic estimate for the r = 96 test-plane budget. -/
theorem dyadic_test_plane_budget (t : Nat) :
    9 * (7077888 * (32+t+3) + 516118) ≤ 2^(32+t) :=
  budget_aux 7077888 516118 32 (by decide) t

#print axioms dyadic_test_plane_budget
#print axioms election_cost
#print axioms symmetric_bad_codim
#print axioms alternating_bad_codim
#print axioms annihilator_exclusion
end SignedPencilsScratch
