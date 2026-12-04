module

public import CriticalEmbedding.Correction.Phase1.HermiteTensorSpan
public import CriticalEmbedding.Correction.Phase1.PolynomialCurl
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.Ring

/-!
# Coordinate operators on normalized tensor Hermite modes

The product of the spectator modes is constant for the active partial
derivative. Consequently polynomial differentiation and creation realize
the exact coefficient ladders in every finite coordinate dimension.
-/

public section
noncomputable section
namespace CriticalEmbedding.Correction.Phase1

open MvPolynomial
open scoped Polynomial
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def coordinateMode (j : ι) (n : ℕ) : MvPolynomial ι ℂ :=
  Polynomial.aeval (X j : MvPolynomial ι ℂ) (normalizedHermite n)

private def spectatorModes (i : ι) (a : ι → ℕ) : MvPolynomial ι ℂ :=
  ∏ j ∈ Finset.univ.erase i, coordinateMode j (a j)

private theorem tensor_update (a : ι → ℕ) (i : ι) (n : ℕ) :
    tensorHermiteMode (Function.update a i n) = coordinateMode i n * spectatorModes i a := by
  change (∏ j, coordinateMode j (Function.update a i n j)) = _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  apply congrArg (coordinateMode i n * ·)
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

omit [Fintype ι] [DecidableEq ι] in
private theorem partial_coordinate (i j : ι) (P : ℂ[X]) :
    pderiv i (Polynomial.aeval (X j : MvPolynomial ι ℂ) P) =
      Polynomial.aeval (X j : MvPolynomial ι ℂ) P.derivative * pderiv i (X j) := by
  exact (pderiv (R := ℂ) i).comp_aeval_eq (X j) P

private theorem spectator_partial (i : ι) (a : ι → ℕ) : pderiv i (spectatorModes i a) = 0 := by
  have hs (s : Finset ι) (hi : i ∉ s) :
      pderiv i (∏ j ∈ s, coordinateMode j (a j)) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hji : j ≠ i := by
        rintro rfl
        exact hi (Finset.mem_insert_self _ _)
      have his : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hj, pderiv_mul, ih his]
      simp only [coordinateMode, partial_coordinate, pderiv_X_of_ne hji, mul_zero, zero_mul, add_zero]
  exact hs (Finset.univ.erase i) (Finset.notMem_erase i _)

private theorem partial_product (i : ι) (a : ι → ℕ) (P : ℂ[X]) :
    pderiv i (Polynomial.aeval (X i) P * spectatorModes i a) =
      Polynomial.aeval (X i) P.derivative * spectatorModes i a := by
  rw [pderiv_mul, spectator_partial, partial_coordinate, pderiv_X_self]
  ring

private theorem creation_product (i : ι) (a : ι → ℕ) (P : ℂ[X]) :
    polynomialCreation i (Polynomial.aeval (X i) P * spectatorModes i a) =
      Polynomial.aeval (X i) (hermiteCreation P) * spectatorModes i a := by
  rw [polynomialCreation, partial_product, hermiteCreation_apply, map_sub, map_mul, Polynomial.aeval_X]
  ring

theorem pderiv_tensorHermiteMode_vacuum (i : ι) (a : ι → ℕ) :
    pderiv i (tensorHermiteMode (Function.update a i 0)) = 0 := by
  rw [tensor_update, coordinateMode, partial_product]
  simp [normalizedHermite, hermiteFactorialNormalizer, hermiteMode_zero]

theorem pderiv_tensorHermiteMode_succ (i : ι) (a : ι → ℕ) (n : ℕ) :
    pderiv i (tensorHermiteMode (Function.update a i (n+1))) =
      C (hermiteStepCoeff n) * tensorHermiteMode (Function.update a i n) := by
  rw [tensor_update, tensor_update, coordinateMode, partial_product, (normalizedHermite_ladders n).2]
  simp only [coordinateMode, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  ring

theorem polynomialCreation_tensorHermiteMode (i : ι) (a : ι → ℕ) (n : ℕ) :
    polynomialCreation i (tensorHermiteMode (Function.update a i n)) =
      C (hermiteStepCoeff n) * tensorHermiteMode (Function.update a i (n+1)) := by
  rw [tensor_update, tensor_update, coordinateMode, creation_product, (normalizedHermite_ladders n).1]
  simp only [coordinateMode, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem creation_C (i : ι) (c : ℂ) (p : MvPolynomial ι ℂ) :
    polynomialCreation i (C c * p) = C c * polynomialCreation i p := by
  simp only [polynomialCreation, pderiv_C_mul]
  ring

/-- The active number operator on a true polynomial mode reads its occupation. -/
theorem polynomialNumber_tensorHermiteMode (i : ι) (a : ι → ℕ) :
    polynomialCreation i (pderiv i (tensorHermiteMode a)) =
      C (a i : ℂ) * tensorHermiteMode a := by
  have h (n : ℕ) : polynomialCreation i (pderiv i (tensorHermiteMode (Function.update a i n))) =
      C (n : ℂ) * tensorHermiteMode (Function.update a i n) := by
    cases n with
    | zero =>
      rw [pderiv_tensorHermiteMode_vacuum]
      simp [polynomialCreation]
    | succ n =>
      rw [pderiv_tensorHermiteMode_succ, creation_C, polynomialCreation_tensorHermiteMode,
        ← mul_assoc, ← map_mul]
      have hsq : hermiteStepCoeff n * hermiteStepCoeff n = ((n+1:ℕ):ℂ) := by
        unfold hermiteStepCoeff
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
        simp
      rw [hsq]
  simpa using h (a i)

/-- For row data whose curl matrix is diagonal in the actual whitened
coordinates, its polynomial curl on a tensor mode has the shifted eigenvalue. -/
theorem polynomialCurl_diagonal_tensorHermiteMode (m : ℝ) (r s : ι → ℂ) (a : ι → ℕ) (eigen : ι → ℂ)
    (hdiag : ∀ i j, polynomialCurlMatrix r s i j = if i = j then eigen i else 0) :
    C (2*(m:ℂ)) * (polynomialRowDerivative s (polynomialRowAdjoint r (tensorHermiteMode a)) -
      polynomialRowDerivative r (polynomialRowAdjoint s (tensorHermiteMode a))) =
      C (Complex.I*(m:ℂ)*(∑ i, eigen i * ((a i : ℂ)+1))) * tensorHermiteMode a := by
  rw [polynomialCurl_trace_formula]
  simp only [hdiag, apply_ite C, map_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, polynomialNumber_tensorHermiteMode]
  have hsum : (∑ i, C (eigen i) * (C (a i : ℂ) * tensorHermiteMode a)) =
      C (∑ i, eigen i * (a i : ℂ)) * tensorHermiteMode a := by
    simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]
  have heig : (∑ i, eigen i * ((a i:ℂ)+1)) = (∑ i, eigen i) + (∑ i, eigen i * (a i:ℂ)) := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib]
    exact add_comm _ _
  rw [hsum, heig]
  simp only [map_mul, map_add]
  ring

#print axioms pderiv_tensorHermiteMode_vacuum
#print axioms pderiv_tensorHermiteMode_succ
#print axioms polynomialCreation_tensorHermiteMode
#print axioms polynomialNumber_tensorHermiteMode
#print axioms polynomialCurl_diagonal_tensorHermiteMode

end CriticalEmbedding.Correction.Phase1
