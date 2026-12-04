import CriticalEmbedding.Incidence.IncidenceCover
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Buffered incidence neighborhoods on the actual material space

A compact Hausdorff charted space with second-countable model has a compatible
auxiliary metric. Use it only to construct open buffers, then express the
result in the original topology. No metric-space structure, global frame,
connectedness or nonemptiness is added to the material-space hypotheses.
-/

set_option autoImplicit false

open Set Metric

namespace CriticalEmbedding.Incidence

variable {H M ι : Type*} [TopologicalSpace H] [SecondCountableTopology H]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]

include H

/-- Choose all buffers on the same material space. Every forbidden closed-core
intersection remains empty even on the boundaries of the enlarged buffers. -/
theorem exists_material_incidence_buffers
    (K U : ι → Set M) (hK : ∀ i, IsCompact (K i))
    (forbidden : Finset (Finset ι)) (protectedNames : Finset ι)
    (hempty : ∀ f ∈ forbidden, (⋂ i ∈ f, K i) = ∅)
    (hopen : ∀ i ∈ protectedNames, IsOpen (U i))
    (hbuffer : ∀ i ∈ protectedNames, K i ⊆ U i) :
    ∃ V : ι → Set M,
      (∀ i, IsOpen (V i) ∧ K i ⊆ V i ∧ (K i = ∅ → V i = ∅)) ∧
      (∀ i ∈ protectedNames, closure (V i) ⊆ U i) ∧
      (∀ f ∈ forbidden, (⋂ i ∈ f, closure (V i)) = ∅) := by
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  letI : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨r, hr, hgood⟩ := exists_closed_buffers_preserving_intersections
    K U hK forbidden protectedNames hempty hopen hbuffer
  refine ⟨fun i => thickening r (K i), ?_, ?_, ?_⟩
  · intro i
    exact ⟨isOpen_thickening, self_subset_thickening hr _, fun h => by simp [h]⟩
  · intro i hi
    exact (closure_thickening_subset_cthickening r (K i)).trans ((hgood r le_rfl).2 i hi)
  · intro f hf
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply eq_empty_iff_forall_notMem.mp ((hgood r le_rfl).1 f hf) x
    exact mem_iInter.mpr fun i => mem_iInter.mpr fun hi =>
      closure_thickening_subset_cthickening r (K i) (mem_iInter.mp (mem_iInter.mp hx i) hi)

/-- The finite family can be enlarged without creating any new intersection
pattern at all. Every originally nonempty intersection persists as well. -/
theorem exists_material_buffers_preserving_all_incidence [Fintype ι]
    (K U : ι → Set M) (hK : ∀ i, IsCompact (K i))
    (hopen : ∀ i, IsOpen (U i)) (hbuffer : ∀ i, K i ⊆ U i) :
    ∃ V : ι → Set M,
      (∀ i, IsOpen (V i) ∧ K i ⊆ V i ∧ closure (V i) ⊆ U i ∧
        (K i = ∅ → V i = ∅)) ∧
      ∀ f : Finset ι, (⋂ i ∈ f, closure (V i)) = ∅ ↔ (⋂ i ∈ f, K i) = ∅ := by
  classical
  let forbidden : Finset (Finset ι) :=
    Finset.univ.powerset.filter (fun f => (⋂ i ∈ f, K i) = ∅)
  have hempty (f) (hf : f ∈ forbidden) : (⋂ i ∈ f, K i) = ∅ :=
    (Finset.mem_filter.mp hf).2
  obtain ⟨V, hV, hVU, havoid⟩ := exists_material_incidence_buffers (H := H)
    K U hK forbidden Finset.univ hempty (fun i _ => hopen i) (fun i _ => hbuffer i)
  refine ⟨V, (fun i => ⟨(hV i).1, (hV i).2.1, hVU i (Finset.mem_univ i), (hV i).2.2⟩), ?_⟩
  intro f
  constructor
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply eq_empty_iff_forall_notMem.mp h x
    exact mem_iInter.mpr fun i => mem_iInter.mpr fun hi =>
      subset_closure ((hV i).2.1 (mem_iInter.mp (mem_iInter.mp hx i) hi))
  · intro h
    apply havoid f
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ f), h⟩

end CriticalEmbedding.Incidence
