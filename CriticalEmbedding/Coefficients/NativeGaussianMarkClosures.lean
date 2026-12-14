import CriticalEmbedding.Coefficients.NativeMaterialMarkSections
import Mathlib.Topology.FiberBundle.Basic

/-! # Boundary lifts for physical Gaussian rooms

A continuous local section gives a neighborhood whose lifts stay on a
compact core of the original chart. Hausdorff separation of the marked
bundle makes the image closed, so every boundary mark lifts to that very
core with the same buffered estimate.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Bundle
open scoped Classical Topology

private theorem gaussian_room_core {X Y Z W : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MetricSpace Z] [ProperSpace Z] [MetricSpace W]
    (markMap : X → Y) (strip : X → Z) (cs : Continuous strip) (x : X)
    (sectionAt : LocalMarkSectionAt markMap x) (y : Y) (hit : markMap x = y)
    (V : Set Z) (hV : V ∈ 𝓝 (strip x)) (R : Z → W) (cr : ContinuousAt R (strip x))
    (r : ℝ) (hr : 0 < r) :
    ∃ (O : Set Y) (K : Set Z), IsOpen O ∧ y ∈ O ∧ IsCompact K ∧ K ⊆ V ∧
      (∀ w ∈ K, Metric.closedBall (R w) (r/2) ⊆ Metric.closedBall (R (strip x)) r) ∧
      ∀ t ∈ O, ∃ z, strip z ∈ K ∧ markMap z = t := by
  have good : V ∩ R ⁻¹' Metric.ball (R (strip x)) (r/2) ∈ 𝓝 (strip x) :=
    inter_mem hV (cr (Metric.ball_mem_nhds _ (half_pos hr)))
  obtain ⟨d,hd,ball⟩ := Metric.mem_nhds_iff.mp good
  let K := Metric.closedBall (strip x) (d/2)
  have inside : K ⊆ V ∩ R ⁻¹' Metric.ball (R (strip x)) (r/2) :=
    (Metric.closedBall_subset_ball (half_lt_self hd)).trans ball
  have pre : strip ⁻¹' K ∈ 𝓝 x := cs.continuousAt (Metric.closedBall_mem_nhds _ (half_pos hd))
  have image := sectionAt.image_mem_nhds pre
  rw [hit] at image
  obtain ⟨O,sub,op,mem⟩ := mem_nhds_iff.mp image
  refine ⟨O,K,op,mem,isCompact_closedBall _ _,fun _ hw => (inside hw).1,?_,fun _ ht => sub ht⟩
  intro w hw u hu
  have h₁ : dist u (R w) ≤ r/2 := hu
  have h₂ : dist (R w) (R (strip x)) < r/2 := (inside hw).2
  exact (dist_triangle u (R w) (R (strip x))).trans
    ((add_le_add h₁ h₂.le).trans (add_halves r).le)

universe uBase uModel uFiber

/-- Distinct marked stresses over one base point separate in a common
trivialization. Over distinct points the bundle projection suffices. -/
theorem gaussian_bundle_totalSpace_t2 {X : Type uBase} {Y : Type uModel} [TopologicalSpace X]
    [TopologicalSpace Y] {V : X → Type uFiber} [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace Y V)] [FiberBundle Y V] [T2Space X] [T2Space Y] :
    T2Space (TotalSpace Y V) := by
  constructor
  intro p q ne
  by_cases h : p.proj = q.proj
  · let e := trivializationAt Y V p.proj
    have hp : p ∈ e.source := e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt Y V p.proj)
    have hq : q ∈ e.source := by
      apply e.mem_source.mpr
      change q.proj ∈ e.baseSet
      rw [← h]
      exact e.mem_source.mp hp
    have separate : e p ≠ e q :=
      fun eq => ne (e.toOpenPartialHomeomorph.injOn hp hq eq)
    obtain ⟨U,W,opU,opW,pu,qw,apart⟩ := t2_separation separate
    refine ⟨e.source ∩ e ⁻¹' U, e.source ∩ e ⁻¹' W,
      e.continuousOn.isOpen_inter_preimage e.open_source opU,
      e.continuousOn.isOpen_inter_preimage e.open_source opW,
      ⟨hp,pu⟩,⟨hq,qw⟩,?_⟩
    exact Set.disjoint_left.mpr fun z hx hy =>
      Set.disjoint_left.mp apart (show e z ∈ U from hx.2) (show e z ∈ W from hy.2)
  · obtain ⟨U,W,opU,opW,pu,qw,apart⟩ := t2_separation h
    have proj := FiberBundle.continuous_proj Y V
    exact ⟨_,_,opU.preimage proj,opW.preimage proj,pu,qw,
      Set.disjoint_left.mpr fun z hx hy =>
        Set.disjoint_left.mp apart (show z.proj ∈ U from hx) (show z.proj ∈ W from hy)⟩

/-- Every boundary point of the marked room lifts to the original compact core. -/
theorem compact_mark_closure {X : Type uBase} {Y : Type uModel} {Z : Type uFiber}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {S : Set X} (mark : S × Y → Z) (continuous : Continuous mark)
    (K : Set (X × Y)) (compact : IsCompact K) (inside : ∀ t∈K,t.1∈S)
    (O : Set Z) (lift : ∀ z∈O,∃ w : S × Y,(w.1.val,w.2)∈K ∧ mark w=z) :
    IsCompact (closure O) ∧ ∀ z∈closure O,∃ w : S × Y,(w.1.val,w.2)∈K ∧ mark w=z := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let restore (t : K) : S × Y := (⟨t.val.1,inside t.val t.property⟩,t.val.2)
  have restoreCont : Continuous restore := by
    have left : Continuous (fun t : K => t.val.1) := continuous_fst.comp continuous_subtype_val
    have right : Continuous (fun t : K => t.val.2) := continuous_snd.comp continuous_subtype_val
    exact (left.subtype_mk (fun t => inside t.val t.property)).prodMk right
  have image := isCompact_range (continuous.comp restoreCont)
  have sub : O ⊆ range (mark ∘ restore) := by
    intro z hz
    obtain ⟨w,hw,hit⟩ := lift z hz
    exact ⟨⟨(w.1.val,w.2),hw⟩,hit⟩
  have buffered := closure_minimal sub image.isClosed
  refine ⟨image.of_isClosed_subset isClosed_closure buffered,?_⟩
  intro z hz
  obtain ⟨t,hit⟩ := buffered hz
  exact ⟨restore t,t.property,hit⟩

/-- Fix the neighborhood and its compact lifting core before any numerical
floor or jet price is purchased. The full closure has lifts in this core,
and every such lift satisfies the same half-ball estimate. -/
theorem gaussian_room_closed_core {X Y Z W : Type*}
    [MetricSpace X] [MetricSpace Y] [ProperSpace (X × Y)]
    [TopologicalSpace Z] [T2Space Z] [MetricSpace W]
    {S : Set X} (mark : S × Y → Z) (continuous : Continuous mark)
    (x : S × Y) (sectionAt : LocalMarkSectionAt mark x)
    (y : Z) (hit : mark x = y)
    (V : Set (X × Y)) (hV : V ∈ 𝓝 (x.1.val,x.2)) (source : ∀ w∈V,w.1∈S)
    (R : X × Y → W) (cr : ContinuousAt R (x.1.val,x.2)) (r : ℝ) (hr : 0 < r) :
    ∃ (O : Set Z) (K : Set (X × Y)), IsOpen O ∧ y ∈ O ∧ IsCompact (closure O) ∧
      IsCompact K ∧ K ⊆ V ∧
      (∀ w ∈ K, Metric.closedBall (R w) (r/2) ⊆ Metric.closedBall (R (x.1.val,x.2)) r) ∧
      ∀ t∈closure O, ∃ z : S × Y, (z.1.val,z.2)∈K ∧ mark z=t := by
  let strip (w : S × Y) : X × Y := (w.1.val,w.2)
  have cs : Continuous strip := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  obtain ⟨O,K,op,member,kc,inside,buffer,lift⟩ :=
    gaussian_room_core mark strip cs x sectionAt y hit V hV R cr r hr
  obtain ⟨compact,all⟩ := compact_mark_closure mark continuous K kc
    (fun w hw => source w (inside hw)) O lift
  exact ⟨O,K,op,member,compact,kc,inside,buffer,all⟩

#print axioms gaussian_bundle_totalSpace_t2
#print axioms compact_mark_closure
#print axioms gaussian_room_closed_core

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
