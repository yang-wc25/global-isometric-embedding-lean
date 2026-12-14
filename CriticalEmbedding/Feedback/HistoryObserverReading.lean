import CriticalEmbedding.Convergence.PhysicalMaterialCenterReadings
import CriticalEmbedding.Feedback.HistoryCovectorMaps

/-! # The original signed sum in observer coordinates

Buy the transition on the union of the outer observation body and
the charged owner window. The entire signed reading is pulled back
by the same differential used for its individual letters.
-/
noncomputable section
open Set Function Metric Manifold IsManifold GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Cov" => StrongDual ℝ X

theorem history_observer_reading {Key : Type*} [DecidableEq Key]
    (atlas : BufferedScalarAtlas L n M) (window : L → Set M)
    (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (atlas.chart i).source) :
    ∃ fee : ℝ, 1 ≤ fee ∧
    ∀ site : MixedPhysicalSite Key L n M, site.atlas = atlas → site.window = window →
    ∀ o i : L,
    let ob := site.chart o
    let own := site.chart i
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let inv := (ob : M → X) ∘ (own.symm : X → M)
    ∀ z ∈ site.obs o, ob.symm z ∈ site.window i →
    let J := fderiv ℝ back z
    z ∈ ob.target ∧ ob.symm z ∈ own.source ∧ ‖J‖ ≤ fee ∧ ‖fderiv ℝ inv (back z)‖ ≤ fee ∧
    ∀ (word : Key →₀ ℤ) (reference : ℝ) (frozen : Key → Cov) (K : ℝ), 0 ≤ K →
      0 < reference → (∀ a ∈ word.support, reference ≤ site.wavelength o a) →
      (∑ a ∈ word.support, |(word a:ℝ)|) ≤ 4 → (∀ a ∈ word.support, ‖frozen a‖ ≤ K) →
      let pulled := fun a => (frozen a).comp J
      let ξ := materialSignedReading word reference (site.wavelength o) frozen
      ‖ξ‖ ≤ 4*K ∧ (∀ a ∈ word.support, ‖pulled a‖ ≤ K*fee) ∧
      ξ.comp J = materialSignedReading word reference (site.wavelength o) pulled := by
  let cores := fun i => atlas.observationBody i ∪ window i
  have compact (i) : IsCompact (cores i) :=
    (atlas.compact_observationBody i).union (closed i).isCompact
  have sub (i) : cores i ⊆ (atlas.chart i).source :=
    union_subset (atlas.observationBody_subset_source i) (inside i)
  obtain ⟨fee,one,charged⟩ := compact_material_native_transition_price atlas.chart
    atlas.smoothChart cores compact sub 1
  refine ⟨fee,one,?_⟩
  intro site same paid
  subst atlas
  subst window
  intro o i ob own back inv z seen visit J
  have hz : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
  have vis : ob.symm z ∈ own.source := site.inside i visit
  have observed : ob.symm z ∈ cores o := by
    have supported : site.center o+(site.scale:ℝ) • z ∈ tsupport (site.atlas.cutoff o) := by
      change z ∈ tsupport (site.atlas.nativeCutoffs site.center site.scale o) at seen
      rwa [nativeOuterCutoff_tsupport] at seen
    exact Or.inl ⟨_,supported,rfl⟩
  have owned : ob.symm z ∈ cores i := Or.inr visit
  have leg : ‖J‖ ≤ fee := by
    simpa only [norm_iteratedFDeriv_one,pow_one] using charged i o (site.center i)
      (site.center o) site.scale site.smallScale 1 le_rfl le_rfl z hz ⟨owned,observed⟩
  have both : own.symm (back z) ∈ cores o ∩ cores i := by
    rw [show own.symm (back z) = ob.symm z from own.left_inv vis]
    exact ⟨observed,owned⟩
  have reverse : ‖fderiv ℝ inv (back z)‖ ≤ fee := by
    simpa only [norm_iteratedFDeriv_one,pow_one] using charged o i (site.center o)
      (site.center i) site.scale site.smallScale 1 le_rfl le_rfl (back z) (own.map_source vis) both
  refine ⟨hz,vis,leg,reverse,?_⟩
  intro word reference frozen K kn hp fastest mass bound pulled ξ
  refine ⟨materialSignedReading_norm word reference hp _ _ kn bound fastest mass,?_,?_⟩
  · intro a ha
    exact ((frozen a).opNorm_comp_le J).trans (mul_le_mul (bound a ha) leg (norm_nonneg _) kn)
  · let read : Cov →L[ℝ] Cov := (ContinuousLinearMap.compL ℝ X X ℝ).flip J
    change read (∑ a ∈ word.support, ((word a:ℝ)*(reference/site.wavelength o a)) • frozen a) = _
    rw [map_sum]
    simp only [map_smul] <;> rfl

#print axioms history_observer_reading

end CriticalEmbedding.Feedback.PhysicalBand
