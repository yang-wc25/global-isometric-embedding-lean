module

public import CriticalEmbedding.NewBatch04.PolynomialSphereEvaluation
public import Mathlib.MeasureTheory.Function.L2Space

/-! Polynomial evaluation preserves the Hardy coefficient inner product. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

private theorem spherePolynomialLp_unitMonomials_inner (hm : 0 < m) (α β : Fin m →₀ ℕ) :
    inner ℂ (spherePolynomialLp hm (MvPolynomial.monomial α 1))
      (spherePolynomialLp hm (MvPolynomial.monomial β 1)) =
      inner ℂ (polynomialHardy m (MvPolynomial.monomial α 1))
        (polynomialHardy m (MvPolynomial.monomial β 1)) := by
  classical
  have hl : inner ℂ (spherePolynomialLp hm (MvPolynomial.monomial α 1))
        (spherePolynomialLp hm (MvPolynomial.monomial β 1)) =
      if hardyExponentEquiv m α = hardyExponentEquiv m β then
        ((hardyMonomialNorm (hardyExponentEquiv m α) ^ 2 : ℝ) : ℂ) else 0 := by
    rw [spherePolynomialLp_apply, spherePolynomialLp_apply, ContinuousMap.inner_toLp]
    simpa only [spherePolynomialContinuous_monomial, one_mul, starRingEnd_apply] using
      sphereMonomial_gram hm (hardyExponentEquiv m α) (hardyExponentEquiv m β)
  rw [hl, polynomialHardy_monomial, polynomialHardy_monomial, lp.inner_single_left]
  by_cases h : α = β
  · subst β
    simp [pow_two, abs_of_pos (hardyMonomialNorm_pos (hardyExponentEquiv m α))]
  · have he : hardyExponentEquiv m α ≠ hardyExponentEquiv m β :=
      fun h' => h ((hardyExponentEquiv m).injective h')
    rw [ite_eq_right he, lp.single_apply_ne _ _ _ he, inner_zero_right]

private theorem spherePolynomialLp_monomials_inner (hm : 0 < m) (α β : Fin m →₀ ℕ) (c d : ℂ) :
    inner ℂ (spherePolynomialLp hm (MvPolynomial.monomial α c))
      (spherePolynomialLp hm (MvPolynomial.monomial β d)) =
      inner ℂ (polynomialHardy m (MvPolynomial.monomial α c))
        (polynomialHardy m (MvPolynomial.monomial β d)) := by
  have h (γ : Fin m →₀ ℕ) (z : ℂ) :
      MvPolynomial.monomial γ z = z • MvPolynomial.monomial γ 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h α c, h β d]
  simp only [map_smul, inner_smul_left, inner_smul_right, spherePolynomialLp_unitMonomials_inner]

theorem spherePolynomialLp_inner (hm : 0 < m) (p q : KoszulPolynomial m) :
    inner ℂ (spherePolynomialLp hm p) (spherePolynomialLp hm q) =
      inner ℂ (polynomialHardy m p) (polynomialHardy m q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    induction q using MvPolynomial.induction_on' with
    | monomial β d => exact spherePolynomialLp_monomials_inner hm α β c d
    | add p q hp hq => simp only [map_add, inner_add_right, hp, hq]
  | add p q hp hq => simp only [map_add, inner_add_left, hp, hq]

theorem spherePolynomialLp_norm (hm : 0 < m) (p : KoszulPolynomial m) :
    ‖spherePolynomialLp hm p‖ = ‖polynomialHardy m p‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (spherePolynomialLp hm p),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) (polynomialHardy m p), spherePolynomialLp_inner]

theorem spherePolynomialLp_injective (hm : 0 < m) : Function.Injective (spherePolynomialLp hm) := by
  intro p q h
  apply polynomialHardy_injective m
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← map_sub, ← spherePolynomialLp_norm hm, map_sub, h, sub_self, norm_zero]

end CriticalEmbedding.NewBatch04
