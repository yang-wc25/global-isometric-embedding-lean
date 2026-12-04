module

public import CriticalEmbedding.Correction.Phase1.PolynomialCurl
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual two Gaussian polynomial row operators

TeX 2652–2658 and 2681–2686 use D_X = √(2m) Σ X_i a_i and its
Gaussian adjoint. The operators below act on actual multivariate polynomials
in the whitened variables. Their curl keeps the factor √(2m) twice and its
sign before invoking the normal-ordering theorem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators ComplexConjugate

namespace CriticalEmbedding.Correction.Phase1
open MvPolynomial

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem polynomialCreation_add (j : ι) (P Q : MvPolynomial ι ℂ) :
    polynomialCreation j (P+Q) = polynomialCreation j P + polynomialCreation j Q := by
  unfold polynomialCreation
  rw [mul_add, map_add]
  ring

omit [Fintype ι] in
private theorem polynomialCreation_C_mul (j : ι) (c : ℂ) (P : MvPolynomial ι ℂ) :
    polynomialCreation j (C c * P) = C c * polynomialCreation j P := by
  unfold polynomialCreation
  rw [pderiv_C_mul]
  ring

/-- The directional partial derivative is a single complex-linear operator. -/
def polynomialDerivativeLinear (a : ι → ℂ) : Module.End ℂ (MvPolynomial ι ℂ) where
  toFun := polynomialRowDerivative a
  map_add' P Q := by
    simp only [polynomialRowDerivative, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c P := by
    change polynomialRowDerivative a (c • P) = c • polynomialRowDerivative a P
    simp only [MvPolynomial.smul_eq_C_mul, polynomialRowDerivative, pderiv_C_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The conjugated row acts by the actual creation polynomials. -/
def polynomialAdjointLinear (a : ι → ℂ) : Module.End ℂ (MvPolynomial ι ℂ) where
  toFun := polynomialRowAdjoint a
  map_add' P Q := by
    simp only [polynomialRowAdjoint, polynomialCreation_add, mul_add, Finset.sum_add_distrib]
  map_smul' c P := by
    change polynomialRowAdjoint a (c • P) = c • polynomialRowAdjoint a P
    simp only [MvPolynomial.smul_eq_C_mul, polynomialRowAdjoint,
      polynomialCreation_C_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def gaussianPolynomialDerivative (m : ℝ) (a : ι → ℂ) : Module.End ℂ (MvPolynomial ι ℂ) :=
  (Real.sqrt (2*m) : ℂ) • polynomialDerivativeLinear a

def gaussianPolynomialAdjoint (m : ℝ) (a : ι → ℂ) : Module.End ℂ (MvPolynomial ι ℂ) :=
  (Real.sqrt (2*m) : ℂ) • polynomialAdjointLinear a

/-- The actual directional derivatives commute on every polynomial. -/
theorem polynomialDerivativeLinear_commute (a b : ι → ℂ) :
    Function.Commute (polynomialDerivativeLinear a) (polynomialDerivativeLinear b) := by
  intro P
  change polynomialRowDerivative a (polynomialRowDerivative b P) =
    polynomialRowDerivative b (polynomialRowDerivative a P)
  simp only [polynomialRowDerivative, map_sum, pderiv_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pderiv_comm j i]
  ring

theorem gaussianPolynomialDerivative_commute (m : ℝ) (a b : ι → ℂ) :
    Function.Commute (gaussianPolynomialDerivative m a) (gaussianPolynomialDerivative m b) := by
  intro P
  simp only [gaussianPolynomialDerivative, LinearMap.smul_apply, map_smul]
  rw [polynomialDerivativeLinear_commute a b P]

/-- The two actual Gaussian derivative factors produce precisely 2m. -/
theorem gaussianPolynomial_curl_factor (m : ℝ) (hm : 0 ≤ m) (a b : ι → ℂ)
    (P : MvPolynomial ι ℂ) :
    gaussianPolynomialDerivative m b (gaussianPolynomialAdjoint m a P) -
        gaussianPolynomialDerivative m a (gaussianPolynomialAdjoint m b P) =
      C (2 * (m : ℂ)) * (polynomialRowDerivative b (polynomialRowAdjoint a P) -
        polynomialRowDerivative a (polynomialRowAdjoint b P)) := by
  have hroot : (Real.sqrt (2*m) : ℂ) * (Real.sqrt (2*m) : ℂ) = 2*(m:ℂ) := by
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_mul]
    norm_num
  simp only [gaussianPolynomialDerivative, gaussianPolynomialAdjoint,
    LinearMap.smul_apply, map_smul, smul_smul, hroot]
  rw [← smul_sub, MvPolynomial.smul_eq_C_mul]
  rfl

/-- The precise polynomial curl from the original two equations is the
displayed i·m operator, including the scalar trace shift. -/
theorem gaussianPolynomial_curl_trace [DecidableEq ι] (m : ℝ) (hm : 0 ≤ m) (a b : ι → ℂ)
    (P : MvPolynomial ι ℂ) :
    gaussianPolynomialDerivative m b (gaussianPolynomialAdjoint m a P) -
        gaussianPolynomialDerivative m a (gaussianPolynomialAdjoint m b P) =
      C (Complex.I * (m : ℂ)) *
        (C (∑ i, polynomialCurlMatrix a b i i) * P +
          ∑ i, ∑ j, C (polynomialCurlMatrix a b i j) * polynomialCreation j (pderiv i P)) := by
  rw [gaussianPolynomial_curl_factor m hm, polynomialCurl_trace_formula]

/-- Solving that curl makes the two corrected rows compatible, for the same
chosen correction D and the same original forcing. -/
theorem gaussianPolynomial_corrected_rows_compatible (m : ℝ) (a b : ι → ℂ)
    (g₁ g₂ D : MvPolynomial ι ℂ)
    (hcurl : gaussianPolynomialDerivative m a g₂ - gaussianPolynomialDerivative m b g₁ =
      gaussianPolynomialDerivative m b (gaussianPolynomialAdjoint m a D) -
        gaussianPolynomialDerivative m a (gaussianPolynomialAdjoint m b D)) :
    gaussianPolynomialDerivative m a (g₂ + gaussianPolynomialAdjoint m b D) =
      gaussianPolynomialDerivative m b (g₁ + gaussianPolynomialAdjoint m a D) := by
  rw [map_add, map_add]
  have he := sub_eq_sub_iff_add_eq_add.mp hcurl
  simpa only [add_comm] using he

#print axioms polynomialDerivativeLinear_commute
#print axioms gaussianPolynomialDerivative_commute
#print axioms gaussianPolynomial_curl_factor
#print axioms gaussianPolynomial_curl_trace
#print axioms gaussianPolynomial_corrected_rows_compatible

end CriticalEmbedding.Correction.Phase1
