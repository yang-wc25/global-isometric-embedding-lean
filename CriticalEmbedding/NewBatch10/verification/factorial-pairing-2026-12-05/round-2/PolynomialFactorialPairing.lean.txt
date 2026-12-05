module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Factorial.Basic

/-! # Factorial-weighted coefficient sums under multiplication by a variable -/

public section

namespace CriticalEmbedding.NewBatch10

open MvPolynomial
open scoped BigOperators

private theorem factorialProduct_single_add {ι : Type*} [Fintype ι] (i : ι) (a : ι →₀ ℕ) :
    (∏ j : ι, ((Finsupp.single i 1 + a : ι →₀ ℕ) j).factorial) =
      (a i + 1) * ∏ j : ι, (a j).factorial := by
  classical
  let raised : ι →₀ ℕ := Finsupp.single i 1 + a
  have hi : raised i = a i + 1 := by
    change (Finsupp.single i 1 + a : ι →₀ ℕ) i = _
    rw [Finsupp.add_apply, Finsupp.single_eq_same, add_comm]
  have hrest : (∏ j ∈ Finset.univ.erase i, (raised j).factorial) =
      ∏ j ∈ Finset.univ.erase i, (a j).factorial := by
    apply Finset.prod_congr rfl
    intro j hj
    change ((Finsupp.single i 1 + a : ι →₀ ℕ) j).factorial = _
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, zero_add]
  calc
    _ = (raised i).factorial * ∏ j ∈ Finset.univ.erase i, (raised j).factorial :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ (raised j).factorial) (Finset.mem_univ i)).symm
    _ = (a i + 1) * ((a i).factorial * ∏ j ∈ Finset.univ.erase i, (a j).factorial) := by
      rw [hi, hrest, Nat.factorial_succ, mul_assoc]
    _ = _ := by
      rw [Finset.mul_prod_erase Finset.univ (fun j ↦ (a j).factorial) (Finset.mem_univ i)]

/-- In the coefficient sum weighted by multi-index factorials, multiplication by a
coordinate in the first polynomial acts as partial differentiation of the second. -/
theorem factorialCoeffPairing_X_mul {ι R : Type*} [Fintype ι] [CommSemiring R]
    (i : ι) (P Q : MvPolynomial ι R) :
    (X i * P).coeff.sum (fun a c ↦
      c * ((∏ j : ι, (a j).factorial : ℕ) : R) * Q.coeff a) =
    P.coeff.sum (fun a c ↦
      c * ((∏ j : ι, (a j).factorial : ℕ) : R) * (pderiv i Q).coeff a) := by
  classical
  rw [MvPolynomial.sum_def (p := X i * P), MvPolynomial.sum_def (p := P), support_X_mul,
    Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  simp only [addLeftEmbedding_apply, coeff_X_mul, coeff_pderiv, factorialProduct_single_add,
    Nat.cast_mul, Nat.cast_add_one]
  rw [add_comm a (Finsupp.single i 1)]
  rw [mul_comm ((a i : R) + 1) ((∏ j : ι, (a j).factorial : ℕ) : R),
    ← mul_assoc (P.coeff a), mul_assoc (P.coeff a * _), mul_comm ((a i : R) + 1)]

#print axioms factorialCoeffPairing_X_mul

end CriticalEmbedding.NewBatch10
