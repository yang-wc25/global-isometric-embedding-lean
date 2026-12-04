import CriticalEmbedding.Endpoint.ChartTransport
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Choosing a receiving buffer for the physical increments

An actual smooth material chart through `x` determines the transition from
the preferred chart. Shrink inside their overlap and the physical material
window once. Compactness bounds every order of this one transition on the
same set, independently of the correction operation (TeX 3323–3331, 3664–3672).
-/

open Manifold IsManifold Set Filter
open scoped ContDiff Topology

namespace CriticalEmbedding.Endpoint

variable {X V M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [LocallyCompactSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold 𝓘(ℝ, X) ∞ M]

local notation "IM" => 𝓘(ℝ, X)

/-- The interior of one compact buffer contains the observed point. The entire
buffer stays in the overlap and has one finite transition bound at every order. -/
theorem exists_compact_chart_buffer (x : M) (material : OpenPartialHomeomorph M X)
    (hmaterial : material ∈ maximalAtlas IM ∞ M) (hx : x ∈ material.source)
    {P : Set X} (hP : IsOpen P) (hPx : material x ∈ P) :
    ∃ K : Set X, IsCompact K ∧ extChartAt IM x x ∈ interior K ∧ K ⊆ (chartAt X x).target ∧
      MapsTo (extChartAt IM x).symm K material.source ∧
      MapsTo (material ∘ (extChartAt IM x).symm) K P ∧
      ContDiffOn ℝ ∞ (material ∘ (extChartAt IM x).symm) (interior K) ∧
      ∃ T : ℕ → ℝ, (∀ i, 0 ≤ T i) ∧ ∀ i y, y ∈ K →
        ‖iteratedFDeriv ℝ i (material ∘ (extChartAt IM x).symm) y‖ ≤ T i := by
  let coord := chartAt X x
  let e := coord.symm.trans material
  let transition := material ∘ (extChartAt IM x).symm
  have hreg : ContDiffOn ℝ ∞ transition e.source := by
    have h := (𝓘(ℝ, X)).contDiffOn_extendCoordChange (chart_mem_maximalAtlas x) hmaterial
    rw [(𝓘(ℝ, X)).extendCoordChange_source, modelWithCornersSelf_coe, Set.image_id] at h
    exact h
  have hcoord : x ∈ coord.source := mem_chart_source X x
  have horigin : coord x ∈ e.source := by
    change coord x ∈ (coord.symm.trans material).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨coord.map_source hcoord, ?_⟩
    change coord.symm (coord x) ∈ material.source
    rwa [coord.left_inv hcoord]
  have htarget : e (coord x) ∈ P := by
    change material (coord.symm (coord x)) ∈ P
    rwa [coord.left_inv hcoord]
  obtain ⟨K, hKn, hKsub, hKc⟩ :=
    local_compact_nhds ((e.isOpen_inter_preimage hP).mem_nhds ⟨horigin, htarget⟩)
  have hsource : K ⊆ e.source := fun _ hy ↦ (hKsub hy).1
  have hpreferred : K ⊆ coord.target := by
    intro y hy
    have h : y ∈ (coord.symm.trans material).source := hsource hy
    rw [OpenPartialHomeomorph.trans_source] at h
    exact h.1
  have hback : MapsTo (extChartAt IM x).symm K material.source := by
    intro y hy
    have h : y ∈ (coord.symm.trans material).source := hsource hy
    rw [OpenPartialHomeomorph.trans_source] at h
    exact h.2
  have hmaps : MapsTo transition K P := fun _ hy ↦ (hKsub hy).2
  have hbound (i : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ y ∈ K, ‖iteratedFDeriv ℝ i transition y‖ ≤ A := by
    have hcont : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ i transition y‖) K :=
      ((ContinuousOn.continuousOn_iteratedFDeriv hreg e.open_source (by simp)).norm).mono hsource
    obtain ⟨A, hA⟩ := hKc.bddAbove_image hcont
    exact ⟨max 0 A, le_max_left _ _, fun y hy ↦ (hA (mem_image_of_mem _ hy)).trans (le_max_right _ _)⟩
  choose T hT hbounds using hbound
  exact ⟨K, hKc, mem_interior_iff_mem_nhds.mpr hKn, hpreferred, hback, hmaps,
    hreg.mono (interior_subset.trans hsource), T, hT, hbounds⟩

/-- Actual increments represented in one smooth material chart yield the
preferred-chart data required by the smooth series theorem at `x`. The spatial
rescaling must still map its physical window into the native domain. -/
theorem chartJets_of_material_atlas (x : M) (material : OpenPartialHomeomorph M X)
    (hmaterial : material ∈ maximalAtlas IM ∞ M) (hx : x ∈ material.source)
    (U : ℕ → M → V) (native : ℕ → X → V) (s : {r : ℝ // 0 < r}) (μ : ℝ) (hμ : 0 ≤ μ)
    (c : X) {P O : Set X} (hP : IsOpen P) (hPx : material x ∈ P) (hO : IsOpen O)
    (hscale : MapsTo (fun z ↦ (s : ℝ)⁻¹ • (z - c)) P O)
    (hnative : ∀ j, ContDiffOn ℝ ∞ (native j) O)
    (hid : ∀ j, EqOn (U j ∘ material.symm)
      (fun z ↦ ((s : ℝ) * μ) • native j ((s : ℝ)⁻¹ • (z - c))) P)
    (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) (B : ℕ → Finset ℕ) (grade : ℕ → ℕ)
    (hbound : ∀ i : ℕ, ∃ C : ℝ, ∀ r, i ≤ grade r → ∀ j ∈ B r, ∀ z ∈ O,
      ‖iteratedFDeriv ℝ i (native j) z‖ ≤ C * t j) :
    ∃ W : Set X, IsOpen W ∧ extChartAt IM x x ∈ W ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) W) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ r, k ≤ grade r → ∀ j ∈ B r, ∀ y ∈ W,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) W y‖ ≤ C * t j) := by
  obtain ⟨K, _, hc, _, hback, hmap, hreg, T, hT, hinner⟩ :=
    exists_compact_chart_buffer x material hmaterial hx hP hPx
  refine ⟨interior K, chartJets_of_nativeIncrements x material U native s μ hμ c
    (interior K) P O isOpen_interior hc hP hO ?_ ?_ hscale hreg T hT ?_
    hnative hid t ht B grade hbound⟩
  · exact fun _ hy ↦ hback (interior_subset hy)
  · exact fun _ hy ↦ hmap (interior_subset hy)
  · exact fun i _ y hy ↦ hinner i y (interior_subset hy)

end CriticalEmbedding.Endpoint
