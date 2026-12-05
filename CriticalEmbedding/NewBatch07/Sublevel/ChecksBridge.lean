import CriticalEmbedding.NewBatch07.Sublevel.OrdinaryHostMeasure
import CriticalEmbedding.NewBatch07.Sublevel.TopCoefficient
import CriticalEmbedding.NewBatch07.Sublevel.BivariateSpecialization
import Mathlib.Tactic.NormNum

/-! Checks for the ordinary chart and for partial evaluation of two displayed variables. -/

#check @CriticalEmbedding.NewBatch07.Sublevel.ordinaryImmersionChart_hausdorff_bounds
#print axioms CriticalEmbedding.NewBatch07.Sublevel.ordinaryImmersionChart_hausdorff_bounds
#check @CriticalEmbedding.NewBatch07.Sublevel.ordinaryImmersionChart_weighted_hausdorff_bound
#print axioms CriticalEmbedding.NewBatch07.Sublevel.ordinaryImmersionChart_weighted_hausdorff_bound
#check @CriticalEmbedding.NewBatch07.Sublevel.two_coeff_eq_C_of_totalDegree_le
#print axioms CriticalEmbedding.NewBatch07.Sublevel.two_coeff_eq_C_of_totalDegree_le
#check @CriticalEmbedding.NewBatch07.Sublevel.two_coeff_eval₂_eq_of_totalDegree_le
#print axioms CriticalEmbedding.NewBatch07.Sublevel.two_coeff_eval₂_eq_of_totalDegree_le
#check @CriticalEmbedding.NewBatch07.Sublevel.partialEvalBivariate
#print axioms CriticalEmbedding.NewBatch07.Sublevel.partialEvalBivariate
#check @CriticalEmbedding.NewBatch07.Sublevel.eval_partialEvalBivariate
#print axioms CriticalEmbedding.NewBatch07.Sublevel.eval_partialEvalBivariate
#check @CriticalEmbedding.NewBatch07.Sublevel.coeff_partialEvalBivariate
#print axioms CriticalEmbedding.NewBatch07.Sublevel.coeff_partialEvalBivariate
#check @CriticalEmbedding.NewBatch07.Sublevel.coeff_partialEvalBivariate_eq_of_totalDegree_le
#print axioms CriticalEmbedding.NewBatch07.Sublevel.coeff_partialEvalBivariate_eq_of_totalDegree_le

namespace CriticalEmbedding.NewBatch07.Sublevel

/- The first original variable is vertical y and the second is horizontal x.
   The terms of this cubic have different coefficients after transposition. -/
private noncomputable def bridgeCubic : MvPolynomial (Fin 2) ℝ :=
  let y := MvPolynomial.X (0 : Fin 2)
  let x := MvPolynomial.X (0 : Fin 1).succ
  x * y ^ 2 + 3 * (x ^ 2 * y)

private theorem bridgeCubic_outer :
    MvPolynomial.finSuccEquiv ℝ 1 bridgeCubic =
      Polynomial.C (MvPolynomial.X (0 : Fin 1)) * Polynomial.X ^ 2 +
      3 * (Polynomial.C (MvPolynomial.X (0 : Fin 1) ^ 2) * Polynomial.X) := by
  simp only [bridgeCubic, map_add, map_mul, map_pow, map_ofNat,
    MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_zero]

example :
    let B := partialEvalBivariate bridgeCubic (RingHom.id ℝ) Fin.elim0
    (B.coeff 2).coeff 1 = 1 ∧ (B.coeff 1).coeff 2 = 3 := by
  dsimp only
  constructor
  · rw [coeff_partialEvalBivariate, bridgeCubic_outer]
    simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
    norm_num [MvPolynomial.finSuccEquiv_X_zero]
  · rw [coeff_partialEvalBivariate, bridgeCubic_outer]
    simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
    norm_num [MvPolynomial.finSuccEquiv_X_zero, map_ofNat]

example :
    ((partialEvalBivariate bridgeCubic (RingHom.id ℝ) Fin.elim0).map
      (Polynomial.evalRingHom 2)).eval 3 = 54 := by
  rw [eval_partialEvalBivariate]
  norm_num [bridgeCubic]

/- For total degree zero both selected orders may be zero.  The coefficient
   semirings may be trivial, and the same coefficient homomorphism is used. -/
example {R S : Type*} [CommSemiring R] [CommSemiring S] (r : R)
    (φ : R →+* S) (u v : Fin 1 → S) :
    ((partialEvalBivariate (MvPolynomial.C r : MvPolynomial (Fin 3) R) φ u).coeff 0).coeff 0 =
      ((partialEvalBivariate (MvPolynomial.C r : MvPolynomial (Fin 3) R) φ v).coeff 0).coeff 0 := by
  apply coeff_partialEvalBivariate_eq_of_totalDegree_le
  simp

example {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (v : Fin 1 → S) :
    ((partialEvalBivariate (0 : MvPolynomial (Fin 3) R) φ v).coeff 2).coeff 1 = 0 := by
  rw [coeff_partialEvalBivariate]
  simp

/- Dropping the degree premise really can retain a tail variable. -/
example :
    let Q : MvPolynomial (Fin 3) ℕ := MvPolynomial.X ((0 : Fin 1).succ.succ)
    ((partialEvalBivariate Q (RingHom.id ℕ) (fun _ : Fin 1 => 0)).coeff 0).coeff 0 = 0 ∧
      ((partialEvalBivariate Q (RingHom.id ℕ) (fun _ : Fin 1 => 1)).coeff 0).coeff 0 = 1 := by
  dsimp only
  have h (v : Fin 1 → ℕ) :
      ((partialEvalBivariate (MvPolynomial.X ((0 : Fin 1).succ.succ)) (RingHom.id ℕ) v).coeff 0).coeff 0 =
        v 0 := by
    rw [coeff_partialEvalBivariate]
    simp only [MvPolynomial.finSuccEquiv_X_succ, Polynomial.coeff_C_zero, MvPolynomial.eval₂_X]
  exact ⟨h _, h _⟩

end CriticalEmbedding.NewBatch07.Sublevel
