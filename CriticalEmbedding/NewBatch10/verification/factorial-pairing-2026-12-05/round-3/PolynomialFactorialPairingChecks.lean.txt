import CriticalEmbedding.NewBatch10.PolynomialFactorialPairing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! # Kernel and coefficient checks for the factorial-weighted shift -/

open CriticalEmbedding.NewBatch10 MvPolynomial
open scoped BigOperators

#print axioms factorialCoeffPairing_X_mul
#check @factorialCoeffPairing_X_mul

-- For P = X₀ + X₁ and Q = 2X₀² + 3X₀X₁, the two contributions are 4 and 3.
example :
    let e : Fin 2 → (Fin 2 →₀ ℕ) := fun j ↦ Finsupp.single j 1
    let P : MvPolynomial (Fin 2) ℕ := monomial (e 0) 1 + monomial (e 1) 1
    let Q : MvPolynomial (Fin 2) ℕ :=
      monomial (e 0 + e 0) 2 + monomial (e 1 + e 0) 3
    (X 0 * P).coeff.sum (fun a c ↦ c * (∏ j, (a j).factorial) * Q.coeff a) = 7 := by
  intro e P Q
  have hne : e 0 + e 0 ≠ e 1 + e 0 := by
    intro h
    have h0 := congrArg (fun a : Fin 2 →₀ ℕ ↦ a 0) h
    norm_num [e, Finsupp.single_apply] at h0
  have hq0 : Q.coeff (e 0 + e 0) = 2 := by
    dsimp only [Q]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial,
      ite_eq_left rfl, ite_eq_right hne.symm, add_zero]
  have hq1 : Q.coeff (e 1 + e 0) = 3 := by
    dsimp only [Q]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial,
      ite_eq_right hne, ite_eq_left rfl, zero_add]
  have hshift := factorialCoeffPairing_X_mul (R := ℕ) (0 : Fin 2) P Q
  simp only [Nat.cast_id] at hshift
  rw [hshift]
  dsimp only [P]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · rw [sum_monomial_eq (by simp), sum_monomial_eq (by simp),
      coeff_pderiv, coeff_pderiv, hq0, hq1]
    norm_num [e, Fin.prod_univ_two, Finsupp.single_apply]
  · intro a
    simp
  · intro a b c
    simp only [add_mul]

-- Over ZMod 2 the square has zero partial derivative and zero weighted self-pairing.
example :
    let P : MvPolynomial (Fin 1) (ZMod 2) := X 0
    let Q := P ^ 2
    (X 0 * P).coeff.sum (fun a c ↦
      c * ((∏ j, (a j).factorial : ℕ) : ZMod 2) * Q.coeff a) = 0 := by
  intro P Q
  have hc : (2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (fun c : ZMod 2 ↦ (C c : MvPolynomial (Fin 1) (ZMod 2)))
        (show (2 : ZMod 2) = 0 by decide)
  have hd : pderiv 0 Q = 0 := by
    dsimp only [Q]
    rw [pderiv_pow]
    simp [hc]
  rw [factorialCoeffPairing_X_mul, hd]
  simp
