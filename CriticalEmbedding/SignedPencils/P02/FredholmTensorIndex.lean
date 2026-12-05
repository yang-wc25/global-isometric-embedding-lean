import CriticalEmbedding.SignedPencils.P02.TensorIndexTrace
import CriticalEmbedding.SignedPencils.P02.FredholmInvolution
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-! # Tensoring the Fredholm index with a finite-dimensional complex factor -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open TensorProduct
open scoped TensorProduct LinearMap.FiniteRangeSetoid


section Bounded

open ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]
    (Q : Type*) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [FiniteDimensional ℂ Q]

private theorem lTensor_leftQuasiInverse {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (u : X →ₗ[ℂ] Y) (v : Y →ₗ[ℂ] X)
    (h : v.IsLeftQuasiInverse u) : (v.lTensor Q).IsLeftQuasiInverse (u.lTensor Q) := by
  apply LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mpr
  have he : (v.lTensor Q).comp (u.lTensor Q) - LinearMap.id =
      (v.comp u - LinearMap.id).lTensor Q := by
    ext q x
    simp
  rw [he]
  exact finiteRange_lTensor Q _ (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp h)

/-- A genuine bounded Fredholm operator remains Fredholm after tensoring by the given
finite-dimensional factor. Its quasi-inverse is the tensor of a quasi-inverse of T. -/
theorem fredholm_lTensor {T : E →L[ℂ] F} (hT : T.IsFredholm) : (T.lTensor Q).IsFredholm := by
  obtain ⟨S, hS⟩ := hT.exists_isQuasiInverse
  apply ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := S.lTensor Q)
  rw [ContinuousLinearMap.toLinearMap_lTensor, ContinuousLinearMap.toLinearMap_lTensor]
  exact ⟨lTensor_leftQuasiInverse Q T.toLinearMap S.toLinearMap hS.1,
    lTensor_leftQuasiInverse Q S.toLinearMap T.toLinearMap hS.2⟩

omit [FiniteDimensional ℂ Q] in
theorem fredholm_lTensor_index (T : E →L[ℂ] F) :
    (T.lTensor Q).index = (Module.finrank ℂ Q : ℤ) * T.index := by
  rw [ContinuousLinearMap.toLinearMap_lTensor]
  exact index_lTensor Q T.toLinearMap

/-- The actual Fredholm kernel-minus-cokernel trace is multiplied by the trace
on the finite factor when both actions are tensored. -/
theorem fredholmIndexTrace_lTensor (T : E →L[ℂ] F) (hT : T.IsFredholm)
    (a : Module.End ℂ E) (b : Module.End ℂ F) (h : ∀ x, T (a x) = b (T x))
    (c : Module.End ℂ Q) :
    fredholmIndexTrace (T.lTensor Q) (TensorProduct.map c a) (TensorProduct.map c b)
      (fun z => by simpa only [ContinuousLinearMap.lTensor_apply] using
        tensor_intertwines T.toLinearMap h c z) =
      LinearMap.trace ℂ Q c * fredholmIndexTrace T a b h := by
  let := hT.finite_ker
  let := hT.finite_coker
  have hlin : ∀ (U : Q ⊗[ℂ] E →ₗ[ℂ] Q ⊗[ℂ] F), U = T.toLinearMap.lTensor Q →
      ∀ hu : ∀ z, U (TensorProduct.map c a z) = TensorProduct.map c b (U z),
      linearIndexTrace U (TensorProduct.map c a) (TensorProduct.map c b) hu =
        LinearMap.trace ℂ Q c * linearIndexTrace T.toLinearMap a b h := by
    rintro _ rfl hu
    exact linearIndexTrace_lTensor T.toLinearMap a b h c
  apply hlin (T.lTensor Q).toLinearMap (ContinuousLinearMap.toLinearMap_lTensor Q T)
  intro z
  rw [ContinuousLinearMap.toLinearMap_lTensor]
  exact tensor_intertwines T.toLinearMap h c z

end Bounded

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.fredholm_lTensor
#print axioms CriticalEmbedding.SignedPencils.P02.fredholm_lTensor_index
#print axioms CriticalEmbedding.SignedPencils.P02.fredholmIndexTrace_lTensor
