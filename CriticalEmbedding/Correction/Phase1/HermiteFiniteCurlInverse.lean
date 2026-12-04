module

public import CriticalEmbedding.Correction.Phase1.HermiteTensorOperators
public import CriticalEmbedding.Correction.Phase1.GaussianPolynomialRows
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Inverting the actual diagonal polynomial curl in total degree at most D

The inverse uses the normalized tensor Hermite basis of the polynomial
subspace. Nonresonance is required only on the finitely many modes in that
subspace. The coordinate matrix is assumed diagonal in this formula.
-/

public section
noncomputable section
namespace CriticalEmbedding.Correction.Phase1

open MvPolynomial
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι]

private abbrev Cut (ι : Type*) [Fintype ι] (D : ℕ) := {a : ι → ℕ | ∑ i, a i ≤ D}

private theorem span_cut_range (D : ℕ) :
    Submodule.span ℂ (Set.range (fun a : Cut ι D ↦ tensorHermiteMode a.val)) =
      MvPolynomial.restrictTotalDegree ι ℂ D := by
  rw [← Set.image_eq_range]
  exact tensorHermiteMode_span_totalDegree D

/-- The concrete tensor Hermite basis on polynomials of total degree at most D. -/
noncomputable def finiteTensorHermiteBasis (D : ℕ) :
    Module.Basis {a : ι → ℕ | ∑ i, a i ≤ D} ℂ (MvPolynomial.restrictTotalDegree ι ℂ D) :=
  (Module.Basis.span (tensorHermiteMode_linearIndependent_cutoff D)).map
    (LinearEquiv.ofEq _ _ (span_cut_range D))

theorem finiteTensorHermiteBasis_apply (D : ℕ) (a : {a : ι → ℕ | ∑ i, a i ≤ D}) :
    ((finiteTensorHermiteBasis D a : MvPolynomial.restrictTotalDegree ι ℂ D) : MvPolynomial ι ℂ) =
      tensorHermiteMode a.val := by
  simp [finiteTensorHermiteBasis]

/-- The polynomial inverse on the cutoff space, specified on its whole basis. -/
noncomputable def finiteDiagonalCurlInverse (D : ℕ) (m : ℝ) (eigen : ι → ℂ) :
    MvPolynomial.restrictTotalDegree ι ℂ D →ₗ[ℂ] MvPolynomial.restrictTotalDegree ι ℂ D :=
  (finiteTensorHermiteBasis D).constr ℂ fun a ↦
    (Complex.I * (m:ℂ) * (∑ i, eigen i * ((a.val i : ℂ)+1)))⁻¹ • finiteTensorHermiteBasis D a

theorem finiteDiagonalCurlInverse_basis (D : ℕ) (m : ℝ) (eigen : ι → ℂ)
    (a : {a : ι → ℕ | ∑ i, a i ≤ D}) :
    finiteDiagonalCurlInverse D m eigen (finiteTensorHermiteBasis D a) =
      (Complex.I * (m:ℂ) * (∑ i, eigen i * ((a.val i : ℂ)+1)))⁻¹ • finiteTensorHermiteBasis D a := by
  exact (finiteTensorHermiteBasis D).constr_basis ℂ _ a

private def physicalCurlMap (m : ℝ) (r s : ι → ℂ) : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  (gaussianPolynomialDerivative m s).comp (gaussianPolynomialAdjoint m r) -
    (gaussianPolynomialDerivative m r).comp (gaussianPolynomialAdjoint m s)

/-- On the entire finite polynomial space the actual Gaussian row curl of
the same linear inverse is the original forcing. Only its occupied indices,
at total degree at most D, occur in the nonresonance hypothesis. -/
theorem physicalCurl_finiteDiagonalCurlInverse [DecidableEq ι] (D : ℕ) (m : ℝ) (hm : 0 < m)
    (r s eigen : ι → ℂ) (hdiag : ∀ i j, polynomialCurlMatrix r s i j = if i = j then eigen i else 0)
    (hnr : ∀ a : ι → ℕ, (∑ i, a i) ≤ D → ∑ i, eigen i * ((a i : ℂ)+1) ≠ 0)
    (P : MvPolynomial.restrictTotalDegree ι ℂ D) :
    let U : MvPolynomial ι ℂ := (finiteDiagonalCurlInverse D m eigen P).val
    gaussianPolynomialDerivative m s (gaussianPolynomialAdjoint m r U) -
      gaussianPolynomialDerivative m r (gaussianPolynomialAdjoint m s U) = P.val := by
  let incl := (MvPolynomial.restrictTotalDegree ι ℂ D).subtype
  have heq : (physicalCurlMap m r s).comp (incl.comp (finiteDiagonalCurlInverse D m eigen)) = incl := by
    apply (finiteTensorHermiteBasis D).ext
    intro a
    simp only [LinearMap.comp_apply, finiteDiagonalCurlInverse_basis, map_smul]
    change _ • physicalCurlMap m r s ((finiteTensorHermiteBasis D a).val) = (finiteTensorHermiteBasis D a).val
    rw [finiteTensorHermiteBasis_apply]
    simp only [physicalCurlMap, LinearMap.sub_apply, LinearMap.comp_apply,
      gaussianPolynomial_curl_factor m hm.le, polynomialCurl_diagonal_tensorHermiteMode m r s _ eigen hdiag]
    have hne := mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne')) (hnr a.val a.prop)
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
  simpa only [LinearMap.comp_apply, physicalCurlMap, LinearMap.sub_apply, incl, Submodule.subtype_apply] using
    DFunLike.congr_fun heq P

/-- For the curl of two forcing rows in the prescribed degree space, the
specific inverse makes those same two corrected derivative rows compatible. -/
theorem finiteDiagonalCurlInverse_corrected_rows [DecidableEq ι] (D : ℕ) (m : ℝ) (hm : 0 < m)
    (r s eigen : ι → ℂ) (hdiag : ∀ i j, polynomialCurlMatrix r s i j = if i = j then eigen i else 0)
    (hnr : ∀ a : ι → ℕ, (∑ i, a i) ≤ D → ∑ i, eigen i * ((a i : ℂ)+1) ≠ 0)
    (g₁ g₂ : MvPolynomial ι ℂ)
    (hdegree : gaussianPolynomialDerivative m r g₂ - gaussianPolynomialDerivative m s g₁ ∈
      MvPolynomial.restrictTotalDegree ι ℂ D) :
    let U := (finiteDiagonalCurlInverse D m eigen ⟨_, hdegree⟩).val
    gaussianPolynomialDerivative m r (g₂ + gaussianPolynomialAdjoint m s U) =
      gaussianPolynomialDerivative m s (g₁ + gaussianPolynomialAdjoint m r U) := by
  exact gaussianPolynomial_corrected_rows_compatible m r s g₁ g₂ _
    (physicalCurl_finiteDiagonalCurlInverse D m hm r s eigen hdiag hnr ⟨_, hdegree⟩).symm

#print axioms finiteDiagonalCurlInverse_corrected_rows
#print axioms finiteTensorHermiteBasis_apply
#print axioms finiteDiagonalCurlInverse_basis
#print axioms physicalCurl_finiteDiagonalCurlInverse

end CriticalEmbedding.Correction.Phase1
