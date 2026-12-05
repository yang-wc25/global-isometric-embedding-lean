import CriticalEmbedding.NewBatch07.Sublevel.DifferenceBound
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Positivity

/-!
# All coefficients from separated values of a real polynomial

The nodes are bounded with respect to the origin used for the monomial
coefficients. The estimate applies to every coefficient, including orders
below the degree. The case of coincident nodes is excluded by separation.
-/

open scoped BigOperators

namespace CriticalEmbedding.NewBatch07.Sublevel

/-- The elementary symmetric sum occurring in the coefficient of a Lagrange
basis polynomial is bounded by the sum of the absolute products over all
subsets. -/
private theorem abs_sum_node_products_le {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) {R : ℝ} (hR : 0 ≤ R) (hx : ∀ i, |x i| ≤ R) (m : ℕ) :
    |∑ T ∈ s.powersetCard m, ∏ j ∈ T, (0 - x j)| ≤ (1 + R) ^ s.card := by
  classical
  calc
    |∑ T ∈ s.powersetCard m, ∏ j ∈ T, (0 - x j)|
        ≤ ∑ T ∈ s.powersetCard m, |∏ j ∈ T, (0 - x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ s.powersetCard m, ∏ _j ∈ T, R := by
      apply Finset.sum_le_sum
      intro T _
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun j _ => by simpa using hx j)
    _ ≤ ∑ T ∈ s.powerset, ∏ _j ∈ T, R := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun T hT => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
      · exact fun T _ _ => Finset.prod_nonneg (fun _ _ => hR)
    _ = (1 + R) ^ s.card := by
      rw [← Finset.prod_one_add]
      simp

/-- Any monomial coefficient of a polynomial of degree at most `n` is
controlled by its values at `n + 1` separated nodes in `[-R,R]`.
The nodes need not be ordered and the tested coefficient can be zero. -/
theorem abs_poly_coeff_le_of_separated_nodes
    {n k : ℕ} {R δ t : ℝ} (p : Polynomial ℝ) (hdeg : p.natDegree ≤ n)
    (x : Fin (n + 1) → ℝ) (hδ : 0 < δ) (hR : 0 ≤ R) (ht : 0 ≤ t)
    (hsep : Pairwise fun i j => δ ≤ |x i - x j|)
    (hx : ∀ i, |x i| ≤ R) (hv : ∀ i, |p.eval (x i)| ≤ t) :
    |p.coeff k| ≤ ((n + 1 : ℕ) : ℝ) * t * (1 + R) ^ n / δ ^ n := by
  classical
  by_cases hk : k ≤ n
  · have hxi : Function.Injective x := by
      intro i j hij
      by_contra hne
      exact (not_le_of_gt hδ) (by simpa [hij] using hsep hne)
    have hdegree : p.degree < ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact p.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hdeg)
    have hsum := Lagrange.eval_iterate_derivative_eq_sum hxi.injOn hdegree
      (k := k) (by simpa using Nat.lt_succ_of_le hk) (0 : ℝ)
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative] at hsum
    simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin, Nat.succ_sub_succ_eq_sub] at hsum
    have hcoef := mul_left_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero : (k.factorial : ℝ) ≠ 0)
      hsum
    rw [hcoef]
    let v (i : Fin (n + 1)) := p.eval (x i) / ∏ j ∈ Finset.univ.erase i, (x i - x j)
    let w (i : Fin (n + 1)) :=
      ∑ T ∈ (Finset.univ.erase i).powersetCard (n - k), ∏ j ∈ T, (0 - x j)
    change |∑ i, v i * w i| ≤ _
    have hv' (i) : |v i| ≤ t / δ ^ n := by
      dsimp [v]
      rw [abs_div]
      exact div_le_div₀ ht (hv i) (pow_pos hδ n) (pow_le_abs_node_product x hδ.le hsep i)
    have hw (i) : |w i| ≤ (1 + R) ^ n := by
      simpa [w] using abs_sum_node_products_le (Finset.univ.erase i) x hR hx (n - k)
    calc
      |∑ i, v i * w i| ≤ ∑ i, |v i * w i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (n + 1), t / δ ^ n * (1 + R) ^ n := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hv' i) (hw i) (abs_nonneg _) (div_nonneg ht (pow_nonneg hδ.le n))
      _ = ((n + 1 : ℕ) : ℝ) * t * (1 + R) ^ n / δ ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (Nat.lt_of_not_ge hk)), abs_zero]
    positivity

end CriticalEmbedding.NewBatch07.Sublevel
