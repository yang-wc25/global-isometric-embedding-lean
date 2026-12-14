import CriticalEmbedding.Coefficients.NativeFundedPolarChartCover

/-! Choose the material cover inside the nonzero set of its actual atlas
partition. The same cover then supplies an open neighborhood inside every
physical window that contains that partition's support. No later native
center or scale changes the cover, its normal-frame labels, or its collars. -/

noncomputable section
open Set Filter Manifold GlobalEmbedding.Paper
open scoped Classical Topology ContDiff

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.FiniteInstallationFamily Convergence Convergence.Smoothing

private theorem chart_nonzero_window {M X : Type*} [TopologicalSpace M]
    [TopologicalSpace X] (e : OpenPartialHomeomorph M X) {f : M → ℝ}
    (hf : Continuous f) (V : Set M) (sub : Function.support f ⊆ V)
    {y : X} (hy : y ∈ e.target) (nonzero : f (e.symm y) ≠ 0) :
    y ∈ interior (e.target ∩ e.symm ⁻¹' V) := by
  have opened : IsOpen (Function.support f) := by
    change IsOpen {x : M | f x ≠ 0}
    exact isOpen_ne_fun hf continuous_const
  have neighborhood := (e.isOpen_inter_preimage_symm opened).mem_nhds ⟨hy,nonzero⟩
  exact mem_interior_iff_mem_nhds.mpr <| mem_of_superset neighborhood
    (fun z hz => ⟨hz.1,sub hz.2⟩)

variable {n m : ℕ} {M «ι» A : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype «ι»]

/-- Select the polar cover and its nonzero partition neighborhood together,
before the seeds or any native scales are selected. The original funded
cover, including all of its cutoff and polar-patch conclusions, is retained. -/
theorem exists_registered_window_cover (atlas : BufferedScalarAtlas «ι» n M)
    (U : PrefixChartCollars atlas m) (P : A → Set M)
    (opened : ∀ a, IsOpen (P a)) (cover : ∀ x, ∃ a, x ∈ P a) :
    ∃ C : FundedPolarChartCover atlas U P,
      ∀ a y, y ∈ Metric.closedBall (atlas.chart (C.chart a) a) (C.radius a) →
        atlas.part (C.chart a) ((atlas.chart (C.chart a)).symm y) ≠ 0 := by
  classical
  have localCover (x : M) : ∃ i : «ι», ∃ a : A, ∃ r > (0 : ℝ), ∃ W : Set M,
      IsOpen W ∧ x ∈ W ∧
      (∀ z ∈ W, z ∈ (atlas.chart i).source ∧
        atlas.chart i z ∈ Metric.ball (atlas.chart i x) (r/8)) ∧
      ∀ y ∈ Metric.closedBall (atlas.chart i x) r,
        (y ∈ U.patch i ∧ atlas.cutoff i y = 1 ∧ (atlas.chart i).symm y ∈ P a) ∧
        atlas.part i ((atlas.chart i).symm y) ≠ 0 := by
    obtain ⟨a,ha⟩ := cover x
    obtain ⟨i,pos⟩ := atlas.part.exists_pos_of_mem (mem_univ x)
    have active := subset_tsupport (atlas.part i) pos.ne'
    have hs := atlas.subordinate i active
    let e := atlas.chart i
    let c := e x
    have inv : e.symm c = x := e.left_inv hs
    have inTarget : c ∈ e.target := e.map_source hs
    have isIn : e.symm c ∈ P a := by rw [inv]; exact ha
    have nearPolar : (e.symm : CriticalEmbedding.E n → M) ⁻¹' P a ∈ 𝓝 c :=
      (e.symm.continuousAt inTarget).preimage_mem_nhds ((opened a).mem_nhds isIn)
    have partOpen : IsOpen {z : M | atlas.part i z ≠ 0} :=
      isOpen_ne_fun (atlas.part i).contMDiff.continuous continuous_const
    have partAt : atlas.part i (e.symm c) ≠ 0 := by rw [inv]; exact pos.ne'
    have nearPart : (e.symm : CriticalEmbedding.E n → M) ⁻¹'
        {z : M | atlas.part i z ≠ 0} ∈ 𝓝 c :=
      (e.symm.continuousAt inTarget).preimage_mem_nhds (partOpen.mem_nhds partAt)
    have all : (Metric.ball c atlas.radius ∩
        ((e.symm : CriticalEmbedding.E n → M) ⁻¹' P a)) ∩
        ((e.symm : CriticalEmbedding.E n → M) ⁻¹' {z : M | atlas.part i z ≠ 0}) ∈ 𝓝 c :=
      inter_mem (inter_mem (Metric.ball_mem_nhds c atlas.radius_pos) nearPolar) nearPart
    obtain ⟨d,hd,ball⟩ := Metric.mem_nhds_iff.mp all
    let r := d/2
    have hr : 0 < r := half_pos hd
    have er : e.source ∩ (e ⁻¹' Metric.ball c (r/8)) ∈ 𝓝 x :=
      inter_mem (e.open_source.mem_nhds hs) ((e.continuousAt hs).preimage_mem_nhds
        (Metric.ball_mem_nhds c (by positivity)))
    obtain ⟨W,hW,opW,inW⟩ := mem_nhds_iff.mp er
    refine ⟨i,a,r,hr,W,opW,inW,fun _ hz => hW hz,?_⟩
    intro y hy
    have inner := ball (Metric.closedBall_subset_ball (half_lt_self hd) hy)
    have plateau := atlas.plateau i x active inner.1.1
    exact ⟨⟨U.observes i (subset_tsupport _ (plateau.trans_ne one_ne_zero)),
      plateau,inner.1.2⟩,inner.2⟩
  choose i a r hr W opW inW small paid using localCover
  have all : (univ : Set M) ⊆ ⋃ x, W x := fun x _ => mem_iUnion.mpr ⟨x,inW x⟩
  obtain ⟨centers,finite⟩ := isCompact_univ.elim_finite_subcover W opW all
  let C : FundedPolarChartCover atlas U P := {
    centers := centers
    chart := i
    frame := a
    radius := r
    positive := hr
    supported := fun x y hy => (paid x y hy).1
    covers := by
      intro x
      obtain ⟨z,hz⟩ := mem_iUnion.mp (finite (mem_univ x))
      obtain ⟨member,hx⟩ := mem_iUnion.mp hz
      exact ⟨z,member,small z x hx⟩
  }
  exact ⟨C,fun x y hy => (paid x y hy).2⟩

namespace FundedPolarChartCover

/-- At every native coordinate in a purchased material ball, the actual
nonzero partition set is an open neighborhood contained in the chosen
physical window. The chart and radius belong to this same funded cover. -/
theorem registered_native_window {atlas : BufferedScalarAtlas «ι» n M}
    {U : PrefixChartCollars atlas m} {P : A → Set M}
    (C : FundedPolarChartCover atlas U P)
    (active : ∀ a y, y ∈ Metric.closedBall (atlas.chart (C.chart a) a) (C.radius a) →
      atlas.part (C.chart a) ((atlas.chart (C.chart a)).symm y) ≠ 0)
    (window : «ι» → Set M) (supportAt : ∀ i, tsupport (atlas.part i) ⊆ window i)
    (center : «ι» → CriticalEmbedding.E n) (s : Scale) (a : M)
    (y : CriticalEmbedding.E n)
    (hy : center (C.chart a) + (s : ℝ) • y ∈
      Metric.closedBall (atlas.chart (C.chart a) a) (C.radius a)) :
    y ∈ interior ((atlas.nativeCharts center s (C.chart a)).target ∩
      (atlas.nativeCharts center s (C.chart a)).symm ⁻¹' window (C.chart a)) := by
  have target : y ∈ (atlas.nativeCharts center s (C.chart a)).target := by
    change center (C.chart a) + (s : ℝ) • y ∈ (atlas.chart (C.chart a)).target
    exact U.patch_target _ (C.supported a _ hy).1
  apply chart_nonzero_window (atlas.nativeCharts center s (C.chart a))
    (atlas.part (C.chart a)).contMDiff.continuous (window (C.chart a))
    (fun z hz => supportAt _ (subset_tsupport _ hz)) target
  change atlas.part (C.chart a)
    ((atlas.chart (C.chart a)).symm (center (C.chart a) + (s : ℝ) • y)) ≠ 0
  exact active a _ hy

/-- The full closed unit ball used by the registered sampler lies in the
source interior of the same native chart. Its eighth-radius physical
placement is the one already returned by the selected room. -/
theorem registered_native_ball {atlas : BufferedScalarAtlas «ι» n M}
    {U : PrefixChartCollars atlas m} {P : A → Set M}
    (C : FundedPolarChartCover atlas U P)
    (active : ∀ a y, y ∈ Metric.closedBall (atlas.chart (C.chart a) a) (C.radius a) →
      atlas.part (C.chart a) ((atlas.chart (C.chart a)).symm y) ≠ 0)
    (window : «ι» → Set M) (supportAt : ∀ i, tsupport (atlas.part i) ⊆ window i)
    (center : «ι» → CriticalEmbedding.E n) (s : Scale) (a : M)
    (y : CriticalEmbedding.E n)
    (ball : Metric.closedBall y 1 ⊆
      (fun z : CriticalEmbedding.E n => center (C.chart a) + (s : ℝ) • z) ⁻¹'
        Metric.ball (atlas.chart (C.chart a) a) (C.radius a/8)) :
    Metric.closedBall y 1 ⊆ interior ((atlas.nativeCharts center s (C.chart a)).target ∩
      (atlas.nativeCharts center s (C.chart a)).symm ⁻¹' window (C.chart a)) := by
  intro z hz
  apply C.registered_native_window active window supportAt center s a z
  exact Metric.ball_subset_closedBall
    (Metric.ball_subset_ball (by linarith [C.positive a]) (ball hz))

end FundedPolarChartCover

#print axioms exists_registered_window_cover
#print axioms FundedPolarChartCover.registered_native_window
#print axioms FundedPolarChartCover.registered_native_ball

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
