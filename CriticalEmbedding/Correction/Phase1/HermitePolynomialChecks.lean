module

public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomial occupation modes in one whitened coordinate

At TeX 2661–2666, put x = √(2m) Y. On polynomials in x the two
unnormalized operators are d/dx and x − d/dx. The polynomials below
are the iterates of the latter on the vacuum, before division by √(n!).
The statements concern algebraic span in a single coordinate.
-/

public section
noncomputable section
namespace CriticalEmbedding.Correction.Phase1

open Polynomial

/-- The probabilists' Hermite polynomial with coefficients extended to ℂ. -/
@[expose] def hermiteMode (n : ℕ) : ℂ[X] := (hermite n).map (Int.castRingHom ℂ)

/-- The creation operator on polynomials in the whitened coordinate. -/
@[expose] def hermiteCreation (P : ℂ[X]) : ℂ[X] := X * P - P.derivative

theorem hermiteMode_zero : hermiteMode 0 = 1 := by simp [hermiteMode]

theorem hermiteCreation_apply (P : ℂ[X]) :
    hermiteCreation P = X * P - P.derivative := rfl

theorem hermiteCreation_mode (n : ℕ) : hermiteCreation (hermiteMode n) = hermiteMode (n+1) := by
  simp only [hermiteMode, hermiteCreation, hermite_succ, Polynomial.map_sub, Polynomial.map_mul,
    map_X, derivative_map]

private theorem derivative_creation (P : ℂ[X]) :
    (hermiteCreation P).derivative = P + hermiteCreation P.derivative := by
  simp only [hermiteCreation, map_sub, derivative_mul, derivative_X, one_mul]
  ring

/-- The actual differential and multiplication operators obey the commutator
on every complex polynomial, without a degree cutoff. -/
theorem hermitePolynomial_commutator (P : ℂ[X]) :
    (hermiteCreation P).derivative - hermiteCreation P.derivative = P := by
  rw [derivative_creation, add_sub_cancel_right]

private theorem hermiteCreation_C_mul (c : ℂ) (P : ℂ[X]) :
    hermiteCreation (C c * P) = C c * hermiteCreation P := by
  simp only [hermiteCreation, derivative_C_mul]
  ring

/-- The ordinary derivative on Hermite modes has the exact lowering
coefficient n+1 in the unnormalized vacuum basis. -/
theorem derivative_hermiteMode_succ (n : ℕ) :
    (hermiteMode (n+1)).derivative = C ((n : ℂ) + 1) * hermiteMode n := by
  induction n with
  | zero =>
    simp [hermiteMode]
  | succ n ih =>
    calc
      (hermiteMode ((n+1)+1)).derivative =
          hermiteMode (n+1) + hermiteCreation (hermiteMode (n+1)).derivative := by
            exact (congrArg _ (hermiteCreation_mode (n+1)).symm).trans (derivative_creation _)
      _ = hermiteMode (n+1) + C ((n : ℂ) + 1) * hermiteMode (n+1) := by
            rw [ih, hermiteCreation_C_mul, hermiteCreation_mode]
      _ = C (((n+1 : ℕ) : ℂ) + 1) * hermiteMode (n+1) := by
            simp only [Nat.cast_add_one, map_add, map_one]
            ring

private def hermiteSequence : Polynomial.Sequence ℂ where
  elems' := hermiteMode
  degree_eq' n := ((hermite_monic n).degree_map (Int.castRingHom ℂ)).trans (degree_hermite n)

/-- At each cutoff D, the actual finite Hermite family spans exactly the
complex polynomials of degree at most D. -/
theorem hermiteMode_span_degreeLE (D : ℕ) :
    Submodule.span ℂ (hermiteMode '' Set.Iic D) = Polynomial.degreeLE ℂ D := by
  apply hermiteSequence.span_degreeLE
  intro i _
  change IsUnit (hermiteMode i).leadingCoeff
  rw [show (hermiteMode i).leadingCoeff = 1 from (hermite_monic i).map (Int.castRingHom ℂ)]
  exact isUnit_one

theorem hermiteMode_linearIndependent : LinearIndependent ℂ hermiteMode :=
  hermiteSequence.linearIndependent

#print axioms hermiteMode_zero
#print axioms hermiteCreation_apply
#print axioms hermiteCreation_mode
#print axioms hermitePolynomial_commutator
#print axioms derivative_hermiteMode_succ
#print axioms hermiteMode_span_degreeLE
#print axioms hermiteMode_linearIndependent

end CriticalEmbedding.Correction.Phase1
