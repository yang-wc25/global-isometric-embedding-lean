import Mathlib.LinearAlgebra.Vandermonde

/-! Phase-one check for the five private moments in manuscript lines 910–915. -/

namespace CriticalEmbedding.Coefficients.Phase1Check

theorem fiveMoments {K : Type*} [Field K] [CharZero K] (c : Fin 5 → K)
    (hmom : ∀ k : Fin 5, (∑ j : Fin 5, c j * (j.val : K) ^ k.val) = 0) :
    c = 0 := by
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (f := fun j : Fin 5 => (j.val : K)) _ hmom
  intro i j hij
  exact Fin.ext (Nat.cast_inj.mp hij)

#print axioms fiveMoments

end CriticalEmbedding.Coefficients.Phase1Check
