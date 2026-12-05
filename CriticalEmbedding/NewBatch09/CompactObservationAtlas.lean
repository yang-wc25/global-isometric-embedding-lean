import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Compactness.Compact

/-! A fixed finite atlas of the actual precompact observation windows.
The paper uses a fixed finite physical atlas for all orders at TeX 3672–3686.

The public constructions and their inputs and outputs are

* `chartObservation (x : M) (W : Set H) : Set M`, the true chart source
  intersected with its preimage of the given coordinate window.
* `IsObservationAtlas (W : M → Set H) (I : Finset M) : Prop`, which displays
  the full cover by centres in `I`, openness, centre membership, and compact
  closure inside each chart target.
* `finiteObservationAtlas W hW hcentre hK hT : ∃ I, IsObservationAtlas W I`.
* `finiteObservationAtlas_with_data P h :
    ∃ W a I, IsObservationAtlas W I ∧ ∀ x, P x (W x) (a x)`.
  Here `h` supplies one local window and witness of `P` at each centre. The
  same windows and witnesses are retained after the finite subcover choice.
  In particular a price sequence or operation family in the local assertion
  remains fixed for all derivative orders and finite prefixes.
-/

open Set

namespace CriticalEmbedding.NewBatch09

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- The portion of the manifold observed through a coordinate window. -/
def chartObservation (x : M) (W : Set H) : Set M :=
  (chartAt H x).source ∩ (chartAt H x) ⁻¹' W

/-- All selected coordinate windows are precompact inside their own true
chart targets. Their corresponding open physical sets cover the whole source. -/
def IsObservationAtlas (W : M → Set H) (I : Finset M) : Prop :=
  (∀ i : I, IsOpen (W i) ∧ (chartAt H (i : M)) i ∈ W i ∧ IsCompact (closure (W i)) ∧
    closure (W i) ⊆ (chartAt H (i : M)).target ∧ IsOpen (chartObservation (i : M) (W i))) ∧
  univ ⊆ ⋃ i : I, chartObservation (i : M) (W i)

/-- A single finite choice preserves the supplied windows on a compact
charted space. The empty space is included. -/
theorem finiteObservationAtlas [CompactSpace M] (W : M → Set H)
    (hW : ∀ x, IsOpen (W x)) (hcentre : ∀ x, (chartAt H x) x ∈ W x)
    (hK : ∀ x, IsCompact (closure (W x))) (hT : ∀ x, closure (W x) ⊆ (chartAt H x).target) :
    ∃ I : Finset M, IsObservationAtlas W I := by
  classical
  let V := fun x => chartObservation x (W x)
  have hopen (x : M) : IsOpen (V x) := (chartAt H x).isOpen_inter_preimage (hW x)
  have hcover : univ ⊆ ⋃ x : M, V x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_chart_source H x, hcentre x⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover V hopen hcover
  refine ⟨I, fun i => ⟨hW i, hcentre i, hK i, hT i, hopen i⟩, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hI hx)
  obtain ⟨hiI, hxi⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i, hiI⟩, hxi⟩

/-- Choose the supplied observations and local data once. The finite subcover
uses those actual windows and leaves all of the local statements available. -/
theorem finiteObservationAtlas_with_data [CompactSpace M] {A : Type*}
    (P : M → Set H → A → Prop)
    (h : ∀ x, ∃ (W : Set H) (a : A), IsOpen W ∧ (chartAt H x) x ∈ W ∧
      IsCompact (closure W) ∧ closure W ⊆ (chartAt H x).target ∧ P x W a) :
    ∃ (W : M → Set H) (a : M → A) (I : Finset M),
      IsObservationAtlas W I ∧ ∀ x, P x (W x) (a x) := by
  choose W a hW hcentre hK hT hP using h
  obtain ⟨I, hI⟩ := finiteObservationAtlas W hW hcentre hK hT
  exact ⟨W, a, I, hI, hP⟩

end CriticalEmbedding.NewBatch09
