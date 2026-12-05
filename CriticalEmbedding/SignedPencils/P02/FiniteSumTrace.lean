import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Pi

/-! # Character of a finite direct sum of degree representations -/

namespace CriticalEmbedding.SignedPencils.P02

/-- The trace of a degree-preserving operator on a finite family of
finite-dimensional spaces is the sum of the traces on the actual summands. -/
theorem trace_finite_direct_sum {K ι : Type*} [Field K] [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] (f : ∀ i, Module.End K (V i)) :
    LinearMap.trace K ((i : ι) → V i) (LinearMap.pi fun i => (f i).comp (LinearMap.proj i)) =
      ∑ i, LinearMap.trace K (V i) (f i) := by
  classical
  have hsum : (LinearMap.pi fun i => (f i).comp (LinearMap.proj i)) =
      ∑ i, (LinearMap.single K V i).comp ((f i).comp (LinearMap.proj i)) := by
    ext x j
    simp [Finset.sum_apply]
  rw [hsum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.proj_comp_single_same,
    LinearMap.comp_id]

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.trace_finite_direct_sum
