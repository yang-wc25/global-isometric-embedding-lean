module

public import CriticalEmbedding.NewBatch04.NormalizedKoszulAlgebra
public import CriticalEmbedding.CompactParametrix.ExteriorAdjoint
public import CriticalEmbedding.CompactParametrix.TensorEuclidean

/-! The bounded Hardy–Koszul differential on the actual complete finite-factor tensor product. -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

open scoped TensorProduct

open CriticalEmbedding.CompactParametrix

/-- The actual tensor inner-product space with the published exterior Hilbert factor. -/
abbrev HardyKoszulSpace (m : ℕ) := HardySpace m ⊗[ℂ] ExteriorHilbert m

theorem hardyKoszulSpace_complete (m : ℕ) : CompleteSpace (HardyKoszulSpace m) :=
  completeSpace_tensorEuclidean ℂ (HardySpace m) (Finset (Fin m))

attribute [local instance] hardyKoszulSpace_complete

/-- Transport only the exterior factor into its published blade coordinates. -/
def hardyKoszulEquiv (m : ℕ) :
    HardySpace m ⊗[ℂ] ExteriorFiber m ≃ₗ[ℂ] HardyKoszulSpace m :=
  TensorProduct.congr (LinearEquiv.refl ℂ (HardySpace m)) (exteriorHilbertEquiv m)

@[simp] theorem hardyKoszulEquiv_tmul {m : ℕ} (x : HardySpace m) (ω : ExteriorFiber m) :
    hardyKoszulEquiv m (x ⊗ₜ[ℂ] ω) = x ⊗ₜ[ℂ] exteriorHilbertEquiv m ω := rfl

def polynomialHilbertKoszulMap (m : ℕ) :
    PolynomialKoszulSpace m →ₗ[ℂ] HardyKoszulSpace m :=
  (hardyKoszulEquiv m).toLinearMap.comp (polynomialHardyTensor m)

theorem polynomialHilbertKoszulMap_injective (m : ℕ) :
    Function.Injective (polynomialHilbertKoszulMap m) :=
  (hardyKoszulEquiv m).injective.comp (polynomialHardyTensor_injective m)

/-- The genuine finite sum of bounded shifts tensored with actual contractions. -/
def hilbertKoszulDelta (m : ℕ) : HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m :=
  ∑ j : Fin m, TensorProduct.mapL (hardyShift j)
    (exteriorHilbertOperator (exteriorContract j))

theorem hilbertKoszulDelta_tmul {m : ℕ} (x : HardySpace m) (ω : ExteriorHilbert m) :
    hilbertKoszulDelta m (x ⊗ₜ[ℂ] ω) =
      ∑ j : Fin m, hardyShift j x ⊗ₜ[ℂ] exteriorHilbertOperator (exteriorContract j) ω := by
  simp [hilbertKoszulDelta]

theorem hilbertKoszulDelta_transport (m : ℕ) :
    (hilbertKoszulDelta m).toLinearMap.comp (hardyKoszulEquiv m).toLinearMap =
      (hardyKoszulEquiv m).toLinearMap.comp (normalizedKoszulDelta m) := by
  apply TensorProduct.ext'
  intro x ω
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe,
    hardyKoszulEquiv_tmul, hilbertKoszulDelta_tmul, exteriorHilbertOperator_apply_equiv,
    normalizedKoszulDelta_tmul, map_sum]

theorem polynomialHilbertKoszulMap_delta (m : ℕ) :
    (polynomialHilbertKoszulMap m).comp (polynomialKoszulDelta m) =
      (hilbertKoszulDelta m).toLinearMap.comp (polynomialHilbertKoszulMap m) := by
  rw [polynomialHilbertKoszulMap, LinearMap.comp_assoc, polynomialHardyTensor_delta,
    ← LinearMap.comp_assoc, ← hilbertKoszulDelta_transport, LinearMap.comp_assoc]

theorem hilbertKoszulDelta_square (m : ℕ) :
    (hilbertKoszulDelta m).comp (hilbertKoszulDelta m) = 0 := by
  have transport (x : HardySpace m ⊗[ℂ] ExteriorFiber m) :
      hilbertKoszulDelta m (hardyKoszulEquiv m x) =
        hardyKoszulEquiv m (normalizedKoszulDelta m x) :=
    congrArg (fun A : (HardySpace m ⊗[ℂ] ExteriorFiber m) →ₗ[ℂ] HardyKoszulSpace m => A x)
      (hilbertKoszulDelta_transport m)
  ext x
  obtain ⟨y, rfl⟩ := (hardyKoszulEquiv m).surjective x
  change hilbertKoszulDelta m (hilbertKoszulDelta m (hardyKoszulEquiv m y)) = 0
  rw [transport, transport]
  have h := congrArg
    (fun A : Module.End ℂ (HardySpace m ⊗[ℂ] ExteriorFiber m) => A y)
    (normalizedKoszulDelta_square m)
  change normalizedKoszulDelta m (normalizedKoszulDelta m y) = 0 at h
  rw [h, map_zero]

private theorem exteriorHilbertOperator_adjoint_contract {m : ℕ} (j : Fin m) :
    (exteriorHilbertOperator (exteriorContract j)).adjoint =
      exteriorHilbertOperator (exteriorCreate j) := by
  have h : (exteriorHilbertOperator (exteriorCreate j)).adjoint =
      exteriorHilbertOperator (exteriorContract j) :=
    exteriorHilbertOperator_adjoint_creation j
  rw [← h, ContinuousLinearMap.adjoint_adjoint]

theorem hilbertKoszulDelta_adjoint (m : ℕ) :
    (hilbertKoszulDelta m).adjoint =
      ∑ j : Fin m, TensorProduct.mapL (hardyShift j).adjoint
        (exteriorHilbertOperator (exteriorCreate j)) := by
  let adj : (HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m) →+
      (HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HardyKoszulSpace m)
      (F := HardyKoszulSpace m)).toLinearEquiv.toLinearMap.toAddMonoidHom
  change adj (∑ j : Fin m, TensorProduct.mapL (hardyShift j)
    (exteriorHilbertOperator (exteriorContract j))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (TensorProduct.mapL (hardyShift j)
    (exteriorHilbertOperator (exteriorContract j))).adjoint = _
  rw [TensorProduct.adjoint_mapL, exteriorHilbertOperator_adjoint_contract]

def hilbertKoszulDirac (m : ℕ) : HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m :=
  hilbertKoszulDelta m + (hilbertKoszulDelta m).adjoint

theorem hilbertKoszulDirac_adjoint (m : ℕ) :
    (hilbertKoszulDirac m).adjoint = hilbertKoszulDirac m := by
  simp [hilbertKoszulDirac, map_add, add_comm]

end CriticalEmbedding.NewBatch04
