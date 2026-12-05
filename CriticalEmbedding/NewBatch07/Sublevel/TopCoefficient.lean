import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Coefficients that exhaust the total degree

Selecting powers in the first two variables leaves a polynomial in the
remaining variables. Once those two powers account for the total degree,
this polynomial is constant under all specializations of the remaining variables.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open MvPolynomial

/-- After extracting the outer power `j` and then the inner power `i`, the
remaining polynomial is constant whenever `j + i` bounds the total degree. -/
theorem two_coeff_eq_C_of_totalDegree_le
    {R : Type*} [CommSemiring R] {k : ℕ}
    (Q : MvPolynomial (Fin (k + 2)) R) (j i : ℕ) (hdeg : Q.totalDegree ≤ j + i) :
    let H := (finSuccEquiv R (k + 1) Q).coeff j
    let B := (finSuccEquiv R k H).coeff i
    B = C (B.coeff 0) := by
  intro H B
  apply totalDegree_eq_zero_iff_eq_C.mp
  by_cases hB : B = 0
  · simp [hB]
  have hH : H ≠ 0 := by
    intro h
    apply hB
    change (finSuccEquiv R k H).coeff i = 0
    simp [h]
  have houter : H.totalDegree + j ≤ Q.totalDegree :=
    totalDegree_coeff_finSuccEquiv_add_le Q j hH
  have hinner : B.totalDegree + i ≤ H.totalDegree :=
    totalDegree_coeff_finSuccEquiv_add_le H i hB
  omega

/-- Any two evaluations of the remaining variables agree for a fixed map
of coefficient semirings once the selected powers exhaust the total degree. -/
theorem two_coeff_eval₂_eq_of_totalDegree_le
    {R : Type*} [CommSemiring R] {k : ℕ}
    (Q : MvPolynomial (Fin (k + 2)) R) (j i : ℕ) (hdeg : Q.totalDegree ≤ j + i)
    {S : Type*} [CommSemiring S] (φ : R →+* S) (u v : Fin k → S) :
    let H := (finSuccEquiv R (k + 1) Q).coeff j
    let B := (finSuccEquiv R k H).coeff i
    B.eval₂ φ u = B.eval₂ φ v := by
  intro H B
  have hB : B = C (B.coeff 0) := two_coeff_eq_C_of_totalDegree_le Q j i hdeg
  have heval (w : Fin k → S) : B.eval₂ φ w = φ (B.coeff 0) :=
    (congrArg (fun P : MvPolynomial (Fin k) R => P.eval₂ φ w) hB).trans (eval₂_C φ w _)
  exact (heval u).trans (heval v).symm

end CriticalEmbedding.NewBatch07.Sublevel
