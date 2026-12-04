import CriticalEmbedding.Installation.NativeMetricBounds
import CriticalEmbedding.Coefficients.Continuation.CompactChartBuffers

/-!
# A fixed finite physical chart cover with uniform prescribed-metric bounds

The buffer interiors cover the material manifold. Their exact chart images
are compact coordinate blocks. The metric and this cover determine the two
constants before the installation chooses a map, a center, or a scale.
-/

noncomputable section

open Bundle Manifold Set
open scoped ContDiff

namespace CriticalEmbedding.Installation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [CompactSpace M] [T2Space M]

/-- A finite family of genuine chart blocks covering the closed manifold,
with common ellipticity constants for the independently fixed metric.
Both the physical point and its coordinate belong to block interiors. -/
theorem exists_covering_native_metric_bounds
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ, E n) : M → Type _)) :
    ∃ (t : Finset M) (P : t → Set M) (K : t → Set (E n)),
      (∀ i : t, let e := chartAt (E n) (i : M)
        IsCompact (P i) ∧ P i ⊆ e.source ∧ K i = e '' (P i) ∧
          IsCompact (K i) ∧ K i ⊆ e.target) ∧
      (∀ x : M, ∃ i : t, x ∈ interior (P i) ∧ chartAt (E n) (i : M) x ∈ interior (K i)) ∧
      ∃ B > (0 : ℝ), ∃ a > (0 : ℝ), ∀ i, ∀ z ∈ K i, ∀ v : E n,
        let e := chartAt (E n) (i : M)
        let D := inverseChartDifferential e z
        a ^ 2 * ‖v‖ ^ 2 ≤ g.inner (e.symm z) (D v) (D v) ∧
          g.inner (e.symm z) (D v) (D v) ≤ B ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨t, P, hP, hsub, hcover⟩ :=
    Coefficients.Continuation.existsCoveringCompactChartBuffers (M := M) 𝓘(ℝ, E n)
  let e := fun i : t => chartAt (E n) (i : M)
  let K := fun i : t => (e i) '' (P i)
  have hs (i : t) : P i ⊆ (e i).source := by
    simpa only [extChartAt_source] using hsub i
  have hK (i : t) : IsCompact (K i) :=
    (hP i).image_of_continuousOn ((e i).continuousOn.mono (hs i))
  have hKt (i : t) : K i ⊆ (e i).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (e i).map_source (hs i hx)
  refine ⟨t, P, K, fun i => ⟨hP i, hs i, rfl, hK i, hKt i⟩, ?_, ?_⟩
  · intro x
    obtain ⟨i, hx⟩ := hcover x
    have ho : IsOpen ((e i) '' interior (P i)) :=
      (e i).isOpen_image_of_subset_source isOpen_interior (interior_subset.trans (hs i))
    have hi : (e i) '' interior (P i) ⊆ interior (K i) :=
      interior_maximal (image_mono interior_subset) ho
    exact ⟨i, hx, hi ⟨x, hx, rfl⟩⟩
  · exact exists_finite_native_metric_bounds g e (fun i => IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E n)) (i : M))
      K hK hKt

#print axioms exists_covering_native_metric_bounds

end CriticalEmbedding.Installation
