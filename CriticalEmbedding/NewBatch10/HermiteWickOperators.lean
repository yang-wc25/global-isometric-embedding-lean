module

public import CriticalEmbedding.NewBatch10.HermiteWickCoordinates
public import CriticalEmbedding.Correction.Phase1.HermiteTensorOperators
import Mathlib.Tactic.Positivity

/-! # Coordinate ladder identities for the polynomial Wick equivalence -/

public section
noncomputable section

namespace CriticalEmbedding.NewBatch10

open CriticalEmbedding.Correction.Phase1 MvPolynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι]


private theorem factorialNormalizer_succ (n : ℕ) :
    hermiteFactorialNormalizer (n + 1) = hermiteStepCoeff n * hermiteFactorialNormalizer n := by
  simp only [hermiteFactorialNormalizer, hermiteStepCoeff, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add_one, Real.sqrt_mul (show 0 ≤ (n : ℝ) + 1 by positivity), Complex.ofReal_mul]

private theorem factorialWeight_update [DecidableEq ι] (a : ι → ℕ) (i : ι) (n : ℕ) :
    (∏ j, hermiteFactorialNormalizer (Function.update a i n j)) =
      hermiteFactorialNormalizer n * ∏ j ∈ Finset.univ.erase i, hermiteFactorialNormalizer (a j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  apply congrArg (hermiteFactorialNormalizer n * ·)
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Multiplication by a formal coordinate acts as the actual creation operator
on the corresponding Wick polynomial. -/
theorem hermiteWickEquiv_X_mul (i : ι) (P : MvPolynomial ι ℂ) :
    hermiteWickEquiv (ι := ι) (X i * P) =
      polynomialCreation i (hermiteWickEquiv (ι := ι) P) := by
  classical
  let W := hermiteWickEquiv (ι := ι)
  let L : Module.End ℂ (MvPolynomial ι ℂ) := LinearMap.mulLeft ℂ (X i)
  let A : Module.End ℂ (MvPolynomial ι ℂ) := L - (pderiv (R := ℂ) i).toLinearMap
  have hA (Q : MvPolynomial ι ℂ) : A Q = polynomialCreation i Q := rfl
  have h : W.toLinearMap.comp L = A.comp W.toLinearMap := by
    apply (basisMonomials ι ℂ).ext
    intro d
    let a : ι → ℕ := fun j ↦ d j
    let weight := fun (b : ι → ℕ) ↦ ∏ j, hermiteFactorialNormalizer (b j)
    let raised : ι →₀ ℕ := Finsupp.single i 1 + d
    have hu : (fun j : ι ↦ raised j) = Function.update a i (a i + 1) := by
      funext j
      change (Finsupp.single i 1 + d : ι →₀ ℕ) j = _
      by_cases hj : j = i
      · subst j
        rw [Finsupp.add_apply, Finsupp.single_eq_same, Function.update_self, add_comm]
      · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, zero_add, Function.update_of_ne hj]
    have hw : weight (Function.update a i (a i + 1)) = hermiteStepCoeff (a i) * weight a := by
      have hold := factorialWeight_update a i (a i)
      rw [Function.update_eq_self] at hold
      dsimp only [weight]
      rw [factorialWeight_update, hold, factorialNormalizer_succ, mul_assoc]
    have hc := polynomialCreation_tensorHermiteMode i a (a i)
    rw [Function.update_eq_self] at hc
    change hermiteWickEquiv (X i * monomial d (1 : ℂ)) =
      A (hermiteWickEquiv (monomial d (1 : ℂ)))
    have hm : X i * monomial d (1 : ℂ) = monomial (Finsupp.single i 1 + d) 1 := by
      rw [monomial_single_add, pow_one]
    rw [hm, hermiteWickEquiv_monomial (Finsupp.single i 1 + d), hermiteWickEquiv_monomial d,
      map_smul, hA]
    change weight (fun j ↦ raised j) • tensorHermiteMode (fun j ↦ raised j) =
        weight a • polynomialCreation i (tensorHermiteMode a)
    rw [hu, hw, hc, ← MvPolynomial.smul_eq_C_mul, smul_smul, mul_comm (hermiteStepCoeff (a i))]
  exact DFunLike.congr_fun h P

/-- Coordinate differentiation commutes with the same Wick equivalence. -/
theorem pderiv_hermiteWickEquiv (i : ι) (P : MvPolynomial ι ℂ) :
    pderiv i (hermiteWickEquiv (ι := ι) P) =
      hermiteWickEquiv (ι := ι) (pderiv i P) := by
  classical
  have h₁ : hermiteWickEquiv (ι := ι) 1 = 1 := by
    change hermiteWickEquiv (monomial (0 : ι →₀ ℕ) (1 : ℂ)) = 1
    rw [hermiteWickEquiv_monomial]
    simp [tensorHermiteMode, normalizedHermite, hermiteFactorialNormalizer, hermiteMode_zero]
  have hC (c : ℂ) : hermiteWickEquiv (ι := ι) (C c) = C c := by
    simp only [C_eq_smul_one, map_smul, h₁]
  induction P using MvPolynomial.induction_on with
  | C c => simp only [hC, pderiv_C, map_zero]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j hP =>
    rw [mul_comm P (X j), hermiteWickEquiv_X_mul, pderiv_polynomialCreation, hP, pderiv_mul]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, pderiv_X_self, one_mul, map_add, hermiteWickEquiv_X_mul]
    · rw [ite_eq_right hij, zero_add, pderiv_X_of_ne (Ne.symm hij), zero_mul, zero_add,
        hermiteWickEquiv_X_mul]

#print axioms hermiteWickEquiv_X_mul
#print axioms pderiv_hermiteWickEquiv

end CriticalEmbedding.NewBatch10
