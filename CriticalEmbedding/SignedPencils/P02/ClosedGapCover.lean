import Mathlib.Topology.ShrinkingLemma

namespace CriticalEmbedding.SignedPencils.P02

open Set

/-- A finite open cover of a compact Hausdorff space admits subordinate compact
closed pieces bearing the same indices. Empty pieces are permitted. -/
theorem compactClosedCover {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Finite ι] (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ⋃ i, U i = univ) :
    ∃ Y : ι → Set X, (⋃ i, Y i = univ) ∧
      (∀ i, IsClosed (Y i) ∧ IsCompact (Y i)) ∧ ∀ i, Y i ⊆ U i := by
  obtain ⟨Y, hY, hclosed, hsub⟩ :=
    exists_iUnion_eq_closed_subset hU (fun _ => Set.toFinite _) hcover
  exact ⟨Y, hY, fun i => ⟨hclosed i, (hclosed i).isCompact⟩, hsub⟩

#print axioms compactClosedCover

end CriticalEmbedding.SignedPencils.P02
