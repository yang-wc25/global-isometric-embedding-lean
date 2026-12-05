import CriticalEmbedding.NewBatch10.PolynomialSubstitutionDerivative
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! # Kernel and boundary checks for differentiation after substitution -/

open CriticalEmbedding.NewBatch10 MvPolynomial
open scoped BigOperators

#print axioms pderiv_bind₁
#check @pderiv_bind₁

example {R τ : Type*} [CommSemiring R] (f : Fin 0 → MvPolynomial τ R)
    (k : τ) (P : MvPolynomial (Fin 0) R) :
    pderiv k (bind₁ f P) = 0 := by
  simpa using (pderiv_bind₁ f k P)

-- Differentiation in target variable 1 receives a contribution from each source variable.
example :
    let f : Fin 2 → MvPolynomial ℕ ℕ := fun j ↦
      if j = 0 then X 0 * X 1 else X 1 ^ 2
    pderiv 1 (bind₁ f (X 0 * X 1)) =
      X 0 * X 1 ^ 2 + (2 * X 1) * (X 0 * X 1) := by
  intro f
  rw [pderiv_bind₁, Fin.sum_univ_two]
  simp [f]

-- The same two contributions cancel over the field of three elements.
example :
    let f : Fin 2 → MvPolynomial ℕ (ZMod 3) := fun j ↦
      if j = 0 then X 0 * X 1 else X 1 ^ 2
    pderiv 1 (bind₁ f (X 0 * X 1)) = 0 := by
  intro f
  have hc : (3 : MvPolynomial ℕ (ZMod 3)) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (fun c : ZMod 3 ↦ (C c : MvPolynomial ℕ (ZMod 3))) (show (3 : ZMod 3) = 0 by decide)
  calc
    _ = 3 * (X 0 * X 1 ^ 2) := by
      rw [pderiv_bind₁, Fin.sum_univ_two]
      simp [f]
      ring
    _ = 0 := by rw [hc, zero_mul]
