module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.ShrinkingLemma

/-! Finite compact chart buffers for a material manifold. A prescribed open
cover can first be restricted to a finite subcover and then shrunk inside it. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set

/-- From any prescribed open cover of a compact set, select finite labels
and open buffers whose compact closures stay inside the corresponding cover sets. -/
theorem existsFiniteBufferedRefinement {X D : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] (S : Set X) (hS : IsCompact S)
    (U : D → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : S ⊆ ⋃ i, U i) :
    ∃ (t : Finset D) (W : t → Set X), (S ⊆ ⋃ i, W i) ∧
      (∀ i, IsOpen (W i)) ∧ (∀ i, closure (W i) ⊆ U (i : D)) ∧
      ∀ i, IsCompact (closure (W i)) := by
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover U hU hcover
  have hfinite : S ⊆ ⋃ i : t, U (i : D) := by
    intro x hx
    obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨i, hit⟩, hxi⟩
  obtain ⟨W, hW, hopen, hsub, hcompact⟩ := exists_subset_iUnion_closure_subset_t2space hS
    (fun i : t => hU (i : D)) (fun _ _ => Set.toFinite _) hfinite
  exact ⟨t, W, hW, hopen, hsub, hcompact⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M]

/-- A compact material subset has a finite buffered cover in its actual extended charts. -/
theorem existsFiniteBufferedMaterialCharts [LocallyCompactSpace M] (S : Set M) (hS : IsCompact S) :
    ∃ (t : Finset M) (W : t → Set M), (S ⊆ ⋃ i, W i) ∧
      (∀ i, IsOpen (W i)) ∧ (∀ i, closure (W i) ⊆ (extChartAt I (i : M)).source) ∧
      ∀ i, IsCompact (closure (W i)) := by
  apply existsFiniteBufferedRefinement S hS (fun x : M => (extChartAt I x).source)
    (fun x => isOpen_extChartAt_source (I := I) x)
  intro x _
  exact mem_iUnion.mpr ⟨x, mem_extChartAt_source (I := I) x⟩

/-- On a compact Hausdorff material manifold the interiors of finitely many compact
chart buffers cover the whole manifold. Each buffer stays in its own chart source. -/
theorem existsCoveringCompactChartBuffers [CompactSpace M] :
    ∃ (t : Finset M) (K : t → Set M), (∀ i, IsCompact (K i)) ∧
      (∀ i, K i ⊆ (extChartAt I (i : M)).source) ∧
      ∀ x : M, ∃ i : t, x ∈ interior (K i) := by
  obtain ⟨t, W, hcover, hopen, hsub, hcompact⟩ :=
    existsFiniteBufferedMaterialCharts I (univ : Set M) isCompact_univ
  refine ⟨t, fun i => closure (W i), hcompact, hsub, ?_⟩
  intro x
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover (mem_univ x))
  exact ⟨i, (hopen i).subset_interior_closure hxi⟩

#print axioms existsFiniteBufferedRefinement
#print axioms existsFiniteBufferedMaterialCharts
#print axioms existsCoveringCompactChartBuffers

end CriticalEmbedding.Coefficients.Continuation
