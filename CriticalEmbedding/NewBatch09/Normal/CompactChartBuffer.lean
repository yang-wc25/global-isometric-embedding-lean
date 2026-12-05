import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! The inverse chart carries a compact observation window to a closed
compact subset of the physical source. -/

open Set

namespace CriticalEmbedding.NewBatch09
set_option autoImplicit false

/-- A compact coordinate window inside the target has a physical closure
buffer before any increment is chosen. -/
theorem chartSourceBuffer_of_compact
    {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
    (a : OpenPartialHomeomorph M X) {Q : Set X} (hQ : IsCompact Q) (hQa : Q ⊆ a.target) :
    IsCompact (a.symm '' Q) ∧ closure (a.symm '' Q) ⊆ a.source := by
  have hcompact := hQ.image_of_continuousOn (a.continuousOn_symm.mono hQa)
  refine ⟨hcompact, ?_⟩
  rw [hcompact.isClosed.closure_eq]
  rintro _ ⟨z, hz, rfl⟩
  exact a.map_target (hQa hz)

end CriticalEmbedding.NewBatch09
