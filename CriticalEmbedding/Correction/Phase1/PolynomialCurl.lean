module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Ring

/-!
# The actual polynomial curl before its spectral diagonalization

In the coordinates x = √(2m) Y of TeX 2661–2686, annihilation is the
polynomial partial derivative and creation is multiplication by x_j minus
that derivative. These identities hold in every finite coordinate dimension,
including the empty index type. They retain the scalar trace term.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators ComplexConjugate

namespace CriticalEmbedding.Correction.Phase1
open MvPolynomial

variable {ι : Type*}

def polynomialCreation (j : ι) (P : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  X j * P - pderiv j P

/-- Normal ordering of the actual two differential operators in arbitrary
coordinate directions; the diagonal contribution is the vacuum trace. -/
theorem pderiv_polynomialCreation [DecidableEq ι] (i j : ι) (P : MvPolynomial ι ℂ) :
    pderiv i (polynomialCreation j P) =
      (if i = j then P else 0) + polynomialCreation j (pderiv i P) := by
  unfold polynomialCreation
  rw [map_sub, pderiv_mul, pderiv_comm i j]
  by_cases h : i = j
  · subst j
    rw [pderiv_X_self]
    simp
    ring
  · rw [pderiv_X_of_ne (Ne.symm h)]
    simp [h]

def polynomialRowDerivative [Fintype ι] (a : ι → ℂ) (P : MvPolynomial ι ℂ) :
    MvPolynomial ι ℂ := ∑ i, C (a i) * pderiv i P

def polynomialRowAdjoint [Fintype ι] (a : ι → ℂ) (P : MvPolynomial ι ℂ) :
    MvPolynomial ι ℂ := ∑ j, C (conj (a j)) * polynomialCreation j P

/-- The exact normal-ordered expression has the full scalar row pairing
and all creation-after-annihilation terms. -/
theorem polynomialRowDerivative_adjoint [Fintype ι] [DecidableEq ι]
    (a b : ι → ℂ) (P : MvPolynomial ι ℂ) :
    polynomialRowDerivative a (polynomialRowAdjoint b P) =
      C (∑ i, a i * conj (b i)) * P +
        ∑ i, ∑ j, C (a i * conj (b j)) * polynomialCreation j (pderiv i P) := by
  calc
    _ = ∑ i, ∑ j,
        (C (a i * conj (b j)) * (if i = j then P else 0) +
         C (a i * conj (b j)) * polynomialCreation j (pderiv i P)) := by
      simp only [polynomialRowDerivative, polynomialRowAdjoint, map_sum,
        pderiv_C_mul, pderiv_polynomialCreation, Finset.mul_sum, map_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (∑ i, C (a i * conj (b i)) * P) +
        ∑ i, ∑ j, C (a i * conj (b j)) * polynomialCreation j (pderiv i P) := by
      simp only [Finset.sum_add_distrib, mul_ite, mul_zero]
      simp
    _ = _ := by rw [map_sum, Finset.sum_mul]

/-- Curl in the order used in the paper: applying the first row to the
second equation minus the second row to the first. Its sign is fixed by
the negative adjoint term in each equation. -/
theorem polynomialRowCurl_normal_ordered [Fintype ι] [DecidableEq ι]
    (a b : ι → ℂ) (P : MvPolynomial ι ℂ) :
    polynomialRowDerivative b (polynomialRowAdjoint a P) -
        polynomialRowDerivative a (polynomialRowAdjoint b P) =
      C (∑ i, (b i * conj (a i) - a i * conj (b i))) * P +
        ∑ i, ∑ j, C (b i * conj (a j) - a i * conj (b j)) *
          polynomialCreation j (pderiv i P) := by
  rw [polynomialRowDerivative_adjoint, polynomialRowDerivative_adjoint]
  simp only [Finset.sum_sub_distrib, map_sub, sub_mul]
  ring

/-- The Hermitian matrix in the paper, with its stated order of the two rows. -/
def polynomialCurlMatrix (a b : ι → ℂ) (i j : ι) : ℂ :=
  2 * Complex.I * (a i * conj (b j) - b i * conj (a j))

/-- The actual coefficient matrix is Hermitian before any eigenbasis is chosen. -/
theorem polynomialCurlMatrix_isHermitian (a b : ι → ℂ) :
    Matrix.IsHermitian (polynomialCurlMatrix a b) := by
  apply Matrix.IsHermitian.ext
  intro i j
  change conj (polynomialCurlMatrix a b j i) = polynomialCurlMatrix a b i j
  simp [polynomialCurlMatrix, map_ofNat]
  ring

theorem polynomialCurlMatrix_factor (m : ℝ) (a b : ι → ℂ) (i j : ι) :
    Complex.I * (m : ℂ) * polynomialCurlMatrix a b i j =
      (2 * (m : ℂ)) * (b i * conj (a j) - a i * conj (b j)) := by
  unfold polynomialCurlMatrix
  calc
    _ = 2 * Complex.I^2 * (m : ℂ) * (a i * conj (b j) - b i * conj (a j)) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

/-- The whole displayed polynomial curl is i·m times trace plus the normally
ordered quadratic operator. The factor 2m is the square of the common
√(2m) derivative factor for positive m. -/
theorem polynomialCurl_trace_formula [Fintype ι] [DecidableEq ι]
    (m : ℝ) (a b : ι → ℂ) (P : MvPolynomial ι ℂ) :
    C (2 * (m : ℂ)) * (polynomialRowDerivative b (polynomialRowAdjoint a P) -
        polynomialRowDerivative a (polynomialRowAdjoint b P)) =
      C (Complex.I * (m : ℂ)) *
        (C (∑ i, polynomialCurlMatrix a b i i) * P +
          ∑ i, ∑ j, C (polynomialCurlMatrix a b i j) *
            polynomialCreation j (pderiv i P)) := by
  have hc (i j : ι) :
      C (2 * (m : ℂ)) * C (b i * conj (a j) - a i * conj (b j)) =
        C (Complex.I * (m : ℂ)) * (C (polynomialCurlMatrix a b i j) : MvPolynomial ι ℂ) := by
    rw [← map_mul, ← map_mul, polynomialCurlMatrix_factor]
  rw [polynomialRowCurl_normal_ordered]
  simp only [map_sum, Finset.sum_mul, mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, hc, mul_assoc]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, hc, mul_assoc]

#print axioms pderiv_polynomialCreation
#print axioms polynomialRowDerivative_adjoint
#print axioms polynomialRowCurl_normal_ordered
#print axioms polynomialCurlMatrix_isHermitian
#print axioms polynomialCurlMatrix_factor
#print axioms polynomialCurl_trace_formula

end CriticalEmbedding.Correction.Phase1
