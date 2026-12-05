module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # The chain rule for multivariate polynomial substitution -/

public section

namespace CriticalEmbedding.NewBatch10

open MvPolynomial
open scoped BigOperators

/-- Differentiate a substitution by summing the derivatives of the images
of the generators against the substituted source partial derivatives. -/
theorem pderiv_bind₁ {R σ τ : Type*} [CommSemiring R] [Fintype σ]
    (f : σ → MvPolynomial τ R) (k : τ) (P : MvPolynomial σ R) :
    pderiv k (bind₁ f P) =
      ∑ j, pderiv k (f j) * bind₁ f (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, mul_add, Finset.sum_add_distrib, hP, hQ]
  | mul_X P i hP =>
    have hX : (∑ j, pderiv k (f j) * (bind₁ f P * bind₁ f (pderiv j (X i)))) =
        bind₁ f P * pderiv k (f i) := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [pderiv_X_self, map_one, mul_one, mul_comm]
      · intro j _ hji
        rw [pderiv_X_of_ne (Ne.symm hji), map_zero, mul_zero, mul_zero]
    simp only [map_mul, bind₁_X_right, pderiv_mul, map_add, mul_add, Finset.sum_add_distrib,
      hP, hX, Finset.sum_mul, mul_assoc]

#print axioms pderiv_bind₁

end CriticalEmbedding.NewBatch10
