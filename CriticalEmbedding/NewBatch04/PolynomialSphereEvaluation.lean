module

public import CriticalEmbedding.NewBatch04.PolynomialHardy
public import CriticalEmbedding.NewBatch04.SphereMonomialOrthogonality
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Algebra

/-! Evaluation of complex polynomials on the sphere and in its probability L² space. -/

@[expose] public section
noncomputable section

open MeasureTheory

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

/-- The restriction of the coordinate projection to the Euclidean unit sphere. -/
def sphereCoordinate (m : ℕ) (j : Fin m) : C(ComplexUnitSphere m, ℂ) :=
  ⟨fun u => u.val j, (PiLp.continuous_apply 2 (fun _ : Fin m => ℂ) j).comp continuous_subtype_val⟩

@[simp] theorem sphereCoordinate_apply (j : Fin m) (u : ComplexUnitSphere m) :
    sphereCoordinate m j u = u.val j := rfl

def spherePolynomialContinuous (m : ℕ) :
    KoszulPolynomial m →ₐ[ℂ] C(ComplexUnitSphere m, ℂ) :=
  MvPolynomial.aeval (sphereCoordinate m)

theorem spherePolynomialContinuous_monomial (α : Fin m →₀ ℕ) (c : ℂ) (u : ComplexUnitSphere m) :
    spherePolynomialContinuous m (MvPolynomial.monomial α c) u =
      c * complexMonomial (hardyExponentEquiv m α) u.val := by
  rw [spherePolynomialContinuous, MvPolynomial.aeval_monomial,
    α.prod_fintype (fun i k => sphereCoordinate m i ^ k) (fun _ => pow_zero _)]
  change _ = c * ∏ i, u.val i ^ α i
  have hc : (algebraMap ℂ C(ComplexUnitSphere m, ℂ) c) u = c := rfl
  simp only [ContinuousMap.mul_apply, hc,
    ContinuousMap.prod_apply, ContinuousMap.pow_apply, sphereCoordinate_apply]

/-- The same continuous evaluation, now as an equivalence class of square-integrable functions. -/
def spherePolynomialLp (hm : 0 < m) :
    KoszulPolynomial m →ₗ[ℂ] Lp ℂ 2 (complexSphereProbability hm) :=
  (ContinuousMap.toLp 2 (complexSphereProbability hm) ℂ).toLinearMap.comp
    (spherePolynomialContinuous m).toLinearMap

theorem spherePolynomialLp_apply (hm : 0 < m) (p : KoszulPolynomial m) :
    spherePolynomialLp hm p =
      ContinuousMap.toLp 2 (complexSphereProbability hm) ℂ (spherePolynomialContinuous m p) := rfl

theorem spherePolynomialLp_coeFn (hm : 0 < m) (p : KoszulPolynomial m) :
    (spherePolynomialLp hm p : ComplexUnitSphere m → ℂ) =ᵐ[complexSphereProbability hm]
      spherePolynomialContinuous m p :=
  (spherePolynomialContinuous m p).coeFn_toLp (p := 2) (𝕜 := ℂ) (complexSphereProbability hm)

end CriticalEmbedding.NewBatch04
