import CriticalEmbedding.Coefficients.NativeFundedPolarChartCover

/-!
# Original room owners at every native scale

Choose the physical owner from the funded cover once. Recentring and
rescaling then use the actual coordinate formula for that same owner.
The native center maps back to the original point and remains in the
original observation set and the original normal patch.
-/

noncomputable section
open Set Function Manifold GlobalEmbedding.Paper
open scoped Classical ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation Installation.FiniteInstallationFamily

variable {n count : ℕ} {M idx patchIndex : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  [Fintype idx] {atlas : BufferedScalarAtlas idx n M}
  {U : PrefixChartCollars atlas count} {patch : patchIndex → Set M}

local notation "Model" => CriticalEmbedding.E n

/-- The chosen physical slot is independent of every later native origin,
radius and state. All later centers are the actual native chart images. -/
theorem FundedPolarChartCover.registered_room_centers
    (rooms : FundedPolarChartCover atlas U patch) :
    ∃ slot : M → M, (∀ x, slot x ∈ rooms.centers) ∧
      let owner := fun x ↦ rooms.chart (slot x)
      (∀ x, x ∈ (atlas.chart (owner x)).source ∧
        atlas.chart (owner x) x ∈ Metric.ball (atlas.chart (owner x) (slot x)) (rooms.radius (slot x)/8) ∧
        atlas.cutoff (owner x) (atlas.chart (owner x) x) = 1 ∧
        x ∈ patch (rooms.frame (slot x))) ∧
      ∀ (c : idx → Model) (s : Scale) (unit : (s:ℝ) ≤ 1),
        let native := TransferAtlas.ofBufferedScalarAtlas atlas c s unit
        let center := fun x ↦ (s:ℝ)⁻¹ • (atlas.chart (owner x) x-c (owner x))
        ∀ x,
          x ∈ (native.chart (owner x)).source ∧
          center x = native.chart (owner x) x ∧
          center x ∈ (native.chart (owner x)).target ∧
          (native.chart (owner x)).symm (center x) = x ∧
          c (owner x)+(s:ℝ) • center x ∈
            Metric.ball (atlas.chart (owner x) (slot x)) (rooms.radius (slot x)/8) ∧
          center x ∈ atlas.observationSet c s (owner x) := by
  classical
  choose slot member source core using rooms.covers
  refine ⟨slot,member,?_⟩
  intro owner
  have physical (x : M) :
      atlas.cutoff (owner x) (atlas.chart (owner x) x) = 1 ∧
      x ∈ patch (rooms.frame (slot x)) := by
    have radius : rooms.radius (slot x)/8 ≤ rooms.radius (slot x) := by
      linarith only [rooms.positive (slot x)]
    have closed : atlas.chart (owner x) x ∈
        Metric.closedBall (atlas.chart (owner x) (slot x)) (rooms.radius (slot x)) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball radius (core x))
    have paid := rooms.supported (slot x) (atlas.chart (owner x) x) closed
    refine ⟨paid.2.1,?_⟩
    simpa only [(atlas.chart (owner x)).left_inv (source x)] using paid.2.2
  refine ⟨fun x ↦ ⟨source x,core x,(physical x).1,(physical x).2⟩,?_⟩
  intro c s unit native center x
  have original : x ∈ (native.chart (owner x)).source := source x
  have same : center x = native.chart (owner x) x := rfl
  have target : center x ∈ (native.chart (owner x)).target := by
    rw [same]
    exact (native.chart (owner x)).map_source original
  have inverse : (native.chart (owner x)).symm (center x) = x := by
    rw [same]
    exact (native.chart (owner x)).left_inv original
  have point : c (owner x)+(s:ℝ) • center x = atlas.chart (owner x) x := by
    change c (owner x)+(s:ℝ) • ((s:ℝ)⁻¹ • (atlas.chart (owner x) x-c (owner x))) = _
    rw [smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]
    exact (add_comm _ _).trans (sub_add_cancel _ _)
  have covered : c (owner x)+(s:ℝ) • center x ∈
      Metric.ball (atlas.chart (owner x) (slot x)) (rooms.radius (slot x)/8) := by
    rw [point]
    exact core x
  have observed : center x ∈ atlas.observationSet c s (owner x) := by
    change center x ∈ tsupport (nativeOuterCutoff (atlas.cutoff (owner x)) (c (owner x)) s)
    rw [nativeOuterCutoff_tsupport]
    change c (owner x)+(s:ℝ) • center x ∈ tsupport (atlas.cutoff (owner x))
    rw [point]
    exact subset_tsupport _ ((physical x).1.trans_ne one_ne_zero)
  exact ⟨original,same,target,inverse,covered,observed⟩

#print axioms FundedPolarChartCover.registered_room_centers

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
