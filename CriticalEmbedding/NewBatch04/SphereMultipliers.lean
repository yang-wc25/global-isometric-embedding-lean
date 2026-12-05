module

public import CriticalEmbedding.NewBatch04.PolynomialSphereEvaluation
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Function.Holder

/-! Multiplication by continuous symbols on L² of the normalized complex sphere. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

/-- Hölder multiplication by the L∞ representative of a continuous symbol. -/
def sphereSymbolMultiplier (hm : 0 < m) :
    C(ComplexUnitSphere m, ℂ) →L[ℂ]
      (Lp ℂ 2 (complexSphereProbability hm) →L[ℂ] Lp ℂ 2 (complexSphereProbability hm)) :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL (complexSphereProbability hm) ∞ 2 2).comp
    (ContinuousMap.toLp ∞ (complexSphereProbability hm) ℂ)

theorem sphereSymbolMultiplier_coeFn (hm : 0 < m) (f : C(ComplexUnitSphere m, ℂ))
    (v : Lp ℂ 2 (complexSphereProbability hm)) :
    ⇑(sphereSymbolMultiplier hm f v) =ᵐ[complexSphereProbability hm] fun u => f u * v u := by
  have hmul := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    (ContinuousMap.toLp ∞ (complexSphereProbability hm) ℂ f) v
  filter_upwards [hmul, f.coeFn_toLp (p := ∞) (𝕜 := ℂ) (complexSphereProbability hm)] with u hu hf
  rw [sphereSymbolMultiplier, ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply]
  simpa only [ContinuousLinearMap.mul_apply', hf] using hu

theorem sphereSymbolMultiplier_norm_le (hm : 0 < m) (f : C(ComplexUnitSphere m, ℂ)) :
    ‖sphereSymbolMultiplier hm f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro v
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [sphereSymbolMultiplier_coeFn hm f v] with u hu
  rw [hu, norm_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm u) (norm_nonneg _)

end CriticalEmbedding.NewBatch04
