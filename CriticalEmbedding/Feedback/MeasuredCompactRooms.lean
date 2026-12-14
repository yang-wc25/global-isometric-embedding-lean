import CriticalEmbedding.Coefficients.NativeFundedPolarChartCover
import CriticalEmbedding.Convergence.PhysicalLowNeighbourhood

/-!
# Compact samples inside the actual funded rooms

The eighth-radius balls cover the manifold. An arbitrary smaller fixed
fraction need not cover it. Pick a finite family of compact samples whose
interiors still cover before specifying the terminal centers and scale.
Their native images stay in the working windows and the corresponding
cutoff supports, including their boundaries.
-/

noncomputable section
open Set Filter Manifold GlobalEmbedding.Paper
open scoped Classical Topology ContDiff

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Installation Installation.FiniteInstallationFamily Convergence Convergence.Smoothing
variable {n m : ℕ} {M idx A : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype idx]
local notation "Model" => CriticalEmbedding.E n
variable {atlas : BufferedScalarAtlas idx n M} {U : PrefixChartCollars atlas m} {P : A → Set M}

/-- The index set and the physical samples are chosen from this cover.
Only the final coordinate change depends on the terminal centers and width. -/
theorem FundedPolarChartCover.measured_compact_rooms (rooms : FundedPolarChartCover atlas U P) :
    ∃ (I : Finset M) (a : M → M) (K : M → Set Model),
    (∀ x, a x ∈ rooms.centers ∧ IsCompact (K x) ∧
      K x ⊆ Metric.ball (atlas.chart (rooms.chart (a x)) (a x)) (rooms.radius (a x)/8)) ∧
    ∀ (c : idx → Model) (s : {r : ℝ // 0 < r}),
      let tag := fun x ↦ rooms.chart (a x)
      let sample := fun x ↦ (nativeCoordinateHomeomorph (c (tag x)) s) '' K x
      let domain := fun x ↦ (fun y : Model ↦ c (tag x) + (s:ℝ) • y) ⁻¹'
        Metric.ball (atlas.chart (tag x) (a x)) (rooms.radius (a x)/8)
      (∀ x, IsOpen (domain x) ∧ IsCompact (sample x) ∧ sample x ⊆ domain x ∧
        domain x ⊆ atlas.observationSet c s (tag x) ∧
        domain x ⊆ (atlas.nativeCharts c s (tag x)).target) ∧
      ∀ p : M, ∃ x ∈ I, p ∈ (atlas.nativeCharts c s (tag x)).source ∧
        atlas.nativeCharts c s (tag x) p ∈ interior (sample x) := by
  classical
  have each (x : M) : ∃ (a : M) (K : Set Model),
      a ∈ rooms.centers ∧ IsCompact K ∧
      K ⊆ Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8) ∧
      x ∈ (atlas.chart (rooms.chart a)).source ∧ atlas.chart (rooms.chart a) x ∈ interior K := by
    obtain ⟨a,mem,src,belongs⟩ := rooms.covers x
    obtain ⟨K,hK,pad,inside⟩ := exists_compact_between
      (isCompact_singleton (x:=atlas.chart (rooms.chart a) x))
      Metric.isOpen_ball (singleton_subset_iff.mpr belongs)
    exact ⟨a,K,mem,hK,inside,src,pad (mem_singleton _)⟩
  choose a K good using each
  let e := fun x ↦ atlas.chart (rooms.chart (a x))
  let opens := fun x ↦ (e x).source ∩ e x ⁻¹' interior (K x)
  have opened (x : M) : IsOpen (opens x) :=
    (e x).continuousOn.isOpen_inter_preimage (e x).open_source isOpen_interior
  have cover : univ ⊆ ⋃ x, opens x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,(good x).2.2.2⟩
  obtain ⟨I,chosen⟩ := isCompact_univ.elim_finite_subcover opens opened cover
  refine ⟨I,a,K,fun x ↦ ⟨(good x).1,(good x).2.1,(good x).2.2.1⟩,?_⟩
  intro c s tag sample domain
  let coord := fun x ↦ nativeCoordinateHomeomorph (c (tag x)) s
  constructor
  · intro x
    have support : domain x ⊆ atlas.observationSet c s (tag x) := by
      intro y hy
      have le : rooms.radius (a x)/8 ≤ rooms.radius (a x) := by linarith only [rooms.positive (a x)]
      have covered := rooms.supported (a x) _
        (Metric.ball_subset_closedBall ((Metric.ball_subset_ball le) hy))
      apply subset_tsupport
      change atlas.cutoff (tag x) (c (tag x)+(s:ℝ) • y) ≠ 0
      exact covered.2.1.trans_ne one_ne_zero
    refine ⟨Metric.isOpen_ball.preimage (coord x).symm.continuous,
      (good x).2.1.image (coord x).continuous,?_,support,
      support.trans (nativeOuterCutoff_support_in_chart (atlas.supportCutoff (tag x)) _ _)⟩
    rintro _ ⟨y,hy,rfl⟩
    change (coord x).symm (coord x y) ∈ Metric.ball (e x (a x)) (rooms.radius (a x)/8)
    rw [(coord x).symm_apply_apply]
    exact (good x).2.2.1 hy
  · intro p
    obtain ⟨x,hx,src,inK⟩ := mem_iUnion₂.mp (chosen (mem_univ p))
    refine ⟨x,hx,src,?_⟩
    have openImage : IsOpen ((coord x) '' interior (K x)) :=
      (coord x).isOpenMap _ isOpen_interior
    exact interior_maximal (image_mono interior_subset) openImage ⟨e x p,inK,rfl⟩

#print axioms FundedPolarChartCover.measured_compact_rooms
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
