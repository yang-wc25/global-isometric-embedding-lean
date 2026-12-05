import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Trace

/-! # Kernel, cokernel and index of tensor amplification over a field -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open TensorProduct
open scoped TensorProduct


variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (Q : Type*) [AddCommGroup Q] [Module K Q]

/-- Tensoring over a field preserves the actual kernel. -/
def tensorKernelEquiv (f : E →ₗ[K] F) :
    Q ⊗[K] f.ker ≃ₗ[K] (f.lTensor Q).ker := by
  exact LinearMap.tensorKerEquiv K Q f

/-- Tensoring commutes with the quotient by the range. -/
def tensorCokernelEquiv (f : E →ₗ[K] F) :
    ((Q ⊗[K] F) ⧸ (f.lTensor Q).range) ≃ₗ[K] Q ⊗[K] (F ⧸ f.range) :=
  _root_.lTensor.equiv Q (LinearMap.exact_map_mkQ_range f) f.range.mkQ_surjective

theorem index_lTensor (f : E →ₗ[K] F) :
    (f.lTensor Q).index = (Module.finrank K Q : ℤ) * f.index := by
  have hk := (tensorKernelEquiv Q f).finrank_eq
  have hc := (tensorCokernelEquiv Q f).finrank_eq
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    ← hk, hc, Module.finrank_tensorProduct, Module.finrank_tensorProduct]
  push_cast
  ring

/-- The finite-dimensional factor keeps every finite-rank parametrix error finite rank. -/
theorem finiteRange_lTensor [FiniteDimensional K Q] (f : E →ₗ[K] F)
    (hf : f.HasFiniteRange) : (f.lTensor Q).HasFiniteRange := by
  let : FiniteDimensional K f.range := Module.Finite.of_fg hf.fg_range
  have hsplit : f.lTensor Q = (f.range.subtype.lTensor Q).comp (f.rangeRestrict.lTensor Q) := by
    ext q x
    rfl
  rw [hsplit]
  exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.index_lTensor
#print axioms CriticalEmbedding.SignedPencils.P02.finiteRange_lTensor
