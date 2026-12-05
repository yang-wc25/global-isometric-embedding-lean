import CriticalEmbedding.NewBatch07.Sublevel.TopCoefficient
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Actual bivariate partial evaluation with fixed variable order

Two successive finSuccEquiv maps place original variable zero in the
outer polynomial and original variable one in its coefficient polynomials.
All remaining variables are evaluated using the same coefficient homomorphism.
This orientation agrees with bivariatePolynomialEval: inner x, outer y.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

private theorem eval_map_finSuccEquiv
    {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) R)
    (φ : R →+* S) (v : Fin n → S) (t : S) :
    ((finSuccEquiv R n Q).map (MvPolynomial.eval₂Hom φ v)).eval t =
      Q.eval₂ φ (Fin.cons t v) := by
  let L : MvPolynomial (Fin (n + 1)) R →+* S :=
    (Polynomial.evalRingHom t).comp
      ((Polynomial.mapRingHom (MvPolynomial.eval₂Hom φ v)).comp
        (finSuccEquiv R n).toRingHom)
  have hL : L = MvPolynomial.eval₂Hom φ (Fin.cons t v) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [L, finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [L, finSuccEquiv_X_zero]
      · simp [L, finSuccEquiv_X_succ]
  exact congrArg (fun h : MvPolynomial (Fin (n + 1)) R →+* S => h Q) hL

/-- Evaluate the remaining variables after exposing original variable zero
as the outer polynomial and original variable one as the inner polynomial. -/
noncomputable def partialEvalBivariate {k : ℕ}
    (Q : MvPolynomial (Fin (k + 2)) R) (φ : R →+* S) (v : Fin k → S) :
    Polynomial (Polynomial S) :=
  ((finSuccEquiv R (k + 1) Q).map (finSuccEquiv R k).toRingHom).map
    (Polynomial.mapRingHom (MvPolynomial.eval₂Hom φ v))

/-- The actual bivariate value uses original coordinates y, x, then v.
The outer and inner variables are not silently swapped. -/
theorem eval_partialEvalBivariate {k : ℕ}
    (Q : MvPolynomial (Fin (k + 2)) R) (φ : R →+* S)
    (v : Fin k → S) (x y : S) :
    ((partialEvalBivariate Q φ v).map (Polynomial.evalRingHom x)).eval y =
      Q.eval₂ φ (Fin.cons y (Fin.cons x v)) := by
  have hinner :
      (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom φ v) x).comp
          (finSuccEquiv R k).toRingHom =
        MvPolynomial.eval₂Hom φ (Fin.cons x v) := by
    apply RingHom.ext
    intro P
    change (finSuccEquiv R k P).eval₂ (MvPolynomial.eval₂Hom φ v) x =
      P.eval₂ φ (Fin.cons x v)
    rw [← Polynomial.eval_map]
    exact eval_map_finSuccEquiv P φ v x
  unfold partialEvalBivariate
  rw [Polynomial.map_evalRingHom_eval, ← Polynomial.eval₂_eval₂RingHom_apply,
    Polynomial.eval₂_map, hinner, ← Polynomial.eval_map]
  exact eval_map_finSuccEquiv Q φ (Fin.cons x v) y

/-- Read exactly the outer j, inner i coefficient of the same specialized
bivariate polynomial, with no degree or nonvanishing premise. -/
theorem coeff_partialEvalBivariate {k : ℕ}
    (Q : MvPolynomial (Fin (k + 2)) R) (φ : R →+* S)
    (v : Fin k → S) (j i : ℕ) :
    ((partialEvalBivariate Q φ v).coeff j).coeff i =
      ((finSuccEquiv R k ((finSuccEquiv R (k + 1) Q).coeff j)).coeff i).eval₂ φ v := by
  simp [partialEvalBivariate, Polynomial.coeff_map, Polynomial.coe_mapRingHom]

/-- When the two selected degrees exhaust the total-degree budget, the
actual bivariate coefficient is independent of all remaining coordinates. -/
theorem coeff_partialEvalBivariate_eq_of_totalDegree_le {k : ℕ}
    (Q : MvPolynomial (Fin (k + 2)) R) (j i : ℕ)
    (hdeg : Q.totalDegree ≤ j + i) (φ : R →+* S) (u v : Fin k → S) :
    ((partialEvalBivariate Q φ u).coeff j).coeff i =
      ((partialEvalBivariate Q φ v).coeff j).coeff i := by
  rw [coeff_partialEvalBivariate, coeff_partialEvalBivariate]
  exact two_coeff_eval₂_eq_of_totalDegree_le Q j i hdeg φ u v

end CriticalEmbedding.NewBatch07.Sublevel
