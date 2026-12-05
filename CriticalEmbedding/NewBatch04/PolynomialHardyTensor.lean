module

public import CriticalEmbedding.NewBatch04.PolynomialHardy
public import CriticalEmbedding.NewBatch04.PolynomialKoszul
public import Mathlib.RingTheory.Flat.Basic

/-! Normalized polynomial inclusion and the Hardy-shift differential on the algebraic tensor. -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

open scoped TensorProduct

variable {m : ℕ}

/-- Insert normalized polynomial coefficients on the left and preserve each exterior vector. -/
def polynomialHardyTensor (m : ℕ) :
    PolynomialKoszulSpace m →ₗ[ℂ] HardySpace m ⊗[ℂ] ExteriorFiber m :=
  (polynomialHardy m).rTensor (ExteriorFiber m)

theorem polynomialHardyTensor_tmul (p : KoszulPolynomial m) (ω : ExteriorFiber m) :
    polynomialHardyTensor m (p ⊗ₜ[ℂ] ω) = polynomialHardy m p ⊗ₜ[ℂ] ω := rfl

theorem polynomialHardyTensor_injective (m : ℕ) :
    Function.Injective (polynomialHardyTensor m) :=
  Module.Flat.rTensor_preserves_injective_linearMap (polynomialHardy m)
    (polynomialHardy_injective m)

/-- Sum of the actual Hardy shifts tensored with the coordinate contractions. -/
def normalizedKoszulDelta (m : ℕ) : Module.End ℂ (HardySpace m ⊗[ℂ] ExteriorFiber m) :=
  ∑ j : Fin m, TensorProduct.map (hardyShift j).toLinearMap (exteriorContract j)

theorem normalizedKoszulDelta_tmul (y : HardySpace m) (ω : ExteriorFiber m) :
    normalizedKoszulDelta m (y ⊗ₜ[ℂ] ω) =
      ∑ j : Fin m, (hardyShift j y) ⊗ₜ[ℂ] exteriorContract j ω := by
  simp [normalizedKoszulDelta, LinearMap.sum_apply]

/-- The same injective map carries the polynomial Koszul differential to the shift differential. -/
theorem polynomialHardyTensor_delta (m : ℕ) :
    (polynomialHardyTensor m).comp (polynomialKoszulDelta m) =
      (normalizedKoszulDelta m).comp (polynomialHardyTensor m) := by
  apply TensorProduct.ext'
  intro p ω
  simp only [LinearMap.comp_apply, polynomialKoszulDelta_tmul, map_sum,
    polynomialHardyTensor_tmul, normalizedKoszulDelta_tmul, polynomialHardy_X_mul]

end CriticalEmbedding.NewBatch04
