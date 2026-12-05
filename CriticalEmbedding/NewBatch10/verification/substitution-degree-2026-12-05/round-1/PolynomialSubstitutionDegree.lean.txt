module

public import Mathlib.Algebra.MvPolynomial.Monad

/-! # Total degree under multivariate polynomial substitution -/

public section

namespace CriticalEmbedding.NewBatch10

open MvPolynomial
open scoped BigOperators

/-- Substituting polynomials of total degree at most `d` multiplies the
input's total degree bound by at most `d`. -/
theorem totalDegree_bind₁_le {R σ τ : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (P : MvPolynomial σ R) (d : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ d) :
    (bind₁ f P).totalDegree ≤ P.totalDegree * d := by
  classical
  have hsum : bind₁ f P = ∑ a ∈ P.support, bind₁ f (monomial a (P.coeff a)) := by
    rw [← map_sum, ← P.as_sum]
  rw [hsum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [bind₁_monomial, C_mul']
  calc
    _ ≤ (∏ i ∈ a.support, f i ^ a i).totalDegree := totalDegree_smul_le _ _
    _ ≤ ∑ i ∈ a.support, (f i ^ a i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ a.support, a i * d := Finset.sum_le_sum fun i _ ↦
      (totalDegree_pow (f i) (a i)).trans (Nat.mul_le_mul_left (a i) (hf i))
    _ = (∑ i ∈ a.support, a i) * d := (Finset.sum_mul a.support (fun i ↦ a i) d).symm
    _ ≤ _ := Nat.mul_le_mul_right d (le_totalDegree ha)

#print axioms totalDegree_bind₁_le

end CriticalEmbedding.NewBatch10
