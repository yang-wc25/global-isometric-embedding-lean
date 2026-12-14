import CriticalEmbedding.Feedback.HistoryObserverReading

/-! # All paid transition derivatives on the observing set

The observation buffer and the closed owner window may differ.
Apply a single atlas bound to their union in each chart, also for
the return differential. No frame or point enters that bound.
-/

noncomputable section
open Set Function Metric Manifold IsManifold GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing
variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n

theorem history_owner_transition (atlas : BufferedScalarAtlas L n M) (window : L → Set M)
    (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (atlas.chart i).source)
    (J : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ site : MixedPhysicalSite (ℕ⊕ℕ) L n M,
    site.atlas = atlas → site.window = window → ∀ o i : L,
    let ob := site.chart o
    let own := site.chart i
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let inv := (ob : M → X) ∘ (own.symm : X → M)
    ∀ z ∈ site.obs o, ob.symm z ∈ site.window i →
      (∀ k, 1 ≤ k → k ≤ max 2 (J+1) → ‖iteratedFDeriv ℝ k back z‖ ≤ A^k) ∧
      ‖fderiv ℝ inv (back z)‖ ≤ A := by
  let cores := fun i => atlas.observationBody i ∪ window i
  have compact (i) : IsCompact (cores i) :=
    (atlas.compact_observationBody i).union (closed i).isCompact
  have valid (i) : cores i ⊆ (atlas.chart i).source :=
    union_subset (atlas.observationBody_subset_source i) (inside i)
  obtain ⟨A,one,paid⟩ := CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.compact_material_native_transition_price atlas.chart atlas.smoothChart
    cores compact valid (max 2 (J+1))
  refine ⟨A,one,?_⟩
  intro site same aligned
  subst atlas
  subst window
  intro o i ob own back inv z seen visit
  have hz : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
  have visible : ob.symm z ∈ own.source := site.inside i visit
  have observed : ob.symm z ∈ cores o := by
    have supported : site.center o+(site.scale:ℝ) • z ∈ tsupport (site.atlas.cutoff o) := by
      change z ∈ tsupport (site.atlas.nativeCutoffs site.center site.scale o) at seen
      rwa [nativeOuterCutoff_tsupport] at seen
    exact Or.inl ⟨_,supported,rfl⟩
  have owned : ob.symm z ∈ cores i := Or.inr visit
  refine ⟨fun k pos bound => paid i o (site.center i) (site.center o) site.scale site.smallScale
    k pos bound z hz ⟨owned,observed⟩,?_⟩
  have both : own.symm (back z) ∈ cores o ∩ cores i := by
    rw [show own.symm (back z) = ob.symm z from own.left_inv visible]
    exact ⟨observed,owned⟩
  simpa only [norm_iteratedFDeriv_one,pow_one] using paid o i (site.center o) (site.center i)
    site.scale site.smallScale 1 le_rfl (by omega) (back z) (own.map_source visible) both

#print axioms history_owner_transition

end CriticalEmbedding.Feedback.PhysicalBand
