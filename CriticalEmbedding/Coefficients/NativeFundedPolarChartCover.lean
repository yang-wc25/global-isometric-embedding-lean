import CriticalEmbedding.Convergence.BufferedPairMoments
import CriticalEmbedding.Coefficients.NativeFundedShapeDomains
import CriticalEmbedding.Coefficients.NativePrefixChartMaterials

/-! Finite simultaneous localization of the positive material cutoff
and the original normal frame. Its balls and all prefix collars are
chosen in physical chart coordinates before the terminal scales. -/

noncomputable section
open Set Filter Manifold GlobalEmbedding.Paper
open scoped Classical Topology ContDiff

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.FiniteInstallationFamily Convergence Convergence.Smoothing

variable {n m : ℕ} {M «ι» A : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype «ι»]
local notation "X" => CriticalEmbedding.E n

/-- Select the actual preferred charts before the polar rooms and terminal
scales. Clipping the original outer buffers preserves those charts and
gives the unit cutoff bound used by the physical coefficient prices. -/
theorem exists_preferred_unit_bufferedScalarAtlas :
    ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
      (∀ i w, |atlas.cutoff i w| ≤ 1) ∧
      ∀ i : indices, (atlas.chart i).toPartialEquiv =
        extChartAt 𝓘(ℝ,X) (i : M) := by
  classical
  let U (x : M) := (chartAt X x).source
  have cover : univ ⊆ ⋃ x, U x :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_chart_source X x⟩
  obtain ⟨indices,covered⟩ :=
    isCompact_univ.elim_finite_subcover U (fun x => (chartAt X x).open_source) cover
  let e (i : indices) := chartAt X (i : M)
  have cover' : univ ⊆ ⋃ i : indices, (e i).source := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (covered hx)
    obtain ⟨member,inside⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,member⟩,inside⟩
  obtain ⟨part,cutoff,r,subordinate,positive,buffers⟩ :=
    exists_finite_chart_buffers e (fun i => (e i).source)
      (fun i => (e i).open_source) cover' (fun _ => Subset.rfl)
  let original : BufferedScalarAtlas indices n M := {
    chart := e
    smoothChart := fun i => IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,X)) (i : M)
    part := part
    subordinate := subordinate
    cutoff := cutoff
    smoothCutoff := fun i => (buffers i).1
    compactCutoff := fun i => (buffers i).2.1
    supportCutoff := fun i => (buffers i).2.2.1
    radius := r
    radius_pos := positive
    plateau := fun i => (buffers i).2.2.2.2
  }
  let clipped (i : indices) := Real.smoothTransition ∘ original.cutoff i
  have support (i : indices) : tsupport (clipped i) ⊆ tsupport (original.cutoff i) :=
    tsupport_comp_subset Real.smoothTransition.zero (original.cutoff i)
  let atlas : BufferedScalarAtlas indices n M := {
    original with
    cutoff := clipped
    smoothCutoff := fun i => Real.smoothTransition.contDiff.comp (original.smoothCutoff i)
    compactCutoff := fun i =>
      (original.compactCutoff i).of_isClosed_subset (isClosed_tsupport _) (support i)
    supportCutoff := fun i => (support i).trans (original.supportCutoff i)
    plateau := fun i x hx y hy => by
      change Real.smoothTransition (original.cutoff i y) = 1
      rw [original.plateau i x hx hy,Real.smoothTransition.one]
  }
  refine ⟨indices,atlas,?_,?_⟩
  · intro i w
    change |Real.smoothTransition (original.cutoff i w)| ≤ 1
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · intro i
    change (chartAt X (i : M)).toPartialEquiv = extChartAt 𝓘(ℝ,X) (i : M)
    exact ((chartAt X (i : M)).toPartialEquiv.trans_refl).symm

/-- Material balls with fixed centers and normal-frame labels. Each
entire closed ball stays in one original normal patch and in the
plateau of the original chart cutoff. Eighth-radius balls cover the
manifold and leave room for all earlier collars. -/
structure FundedPolarChartCover (atlas : BufferedScalarAtlas «ι» n M) (U : PrefixChartCollars atlas m)
    (P : A→Set M) where
  centers : Finset M
  chart : M → «ι»
  frame : M → A
  radius : M → ℝ
  positive : ∀ a, 0<radius a
  supported : ∀ a y, y∈Metric.closedBall (atlas.chart (chart a) a) (radius a) →
    y∈U.patch (chart a) ∧ atlas.cutoff (chart a) y=1 ∧
      (atlas.chart (chart a)).symm y∈P (frame a)
  covers : ∀ x, ∃ a∈centers, x∈(atlas.chart (chart a)).source ∧
    atlas.chart (chart a) x ∈Metric.ball (atlas.chart (chart a) a) (radius a/8)

theorem exists_funded_polar_chart_cover (atlas : BufferedScalarAtlas «ι» n M) (U : PrefixChartCollars atlas m)
    (P : A→Set M) (opened : ∀ a,IsOpen (P a)) (cover : ∀ x,∃ a,x∈P a) :
    Nonempty (FundedPolarChartCover atlas U P) := by
  classical
  have localCover (x : M) : ∃ i : «ι»,∃ a : A,∃ r> (0:ℝ),∃ W : Set M,
      IsOpen W ∧ x∈W ∧
      (∀ z∈W,z∈(atlas.chart i).source ∧ atlas.chart i z∈Metric.ball (atlas.chart i x) (r/8)) ∧
      ∀ y∈Metric.closedBall (atlas.chart i x) r, y∈U.patch i ∧ atlas.cutoff i y=1 ∧
        (atlas.chart i).symm y∈P a := by
    obtain ⟨a,ha⟩ := cover x
    obtain ⟨i,pos⟩ := atlas.part.exists_pos_of_mem (mem_univ x)
    have active := subset_tsupport (atlas.part i) pos.ne'
    have hs := atlas.subordinate i active
    let e := atlas.chart i
    let c := e x
    have inv : e.symm c=x := e.left_inv hs
    have inTarget : c∈e.target := e.map_source hs
    have isIn : e.symm c∈P a := by rw [inv]; exact ha
    have «near» : (e.symm : X→M) ⁻¹' P a ∈ 𝓝 c :=
      (e.symm.continuousAt inTarget).preimage_mem_nhds ((opened a).mem_nhds isIn)
    have all : Metric.ball c atlas.radius ∩ ((e.symm : X→M) ⁻¹' P a) ∈ 𝓝 c :=
      inter_mem (Metric.ball_mem_nhds c atlas.radius_pos) «near»
    obtain ⟨d,hd,ball⟩ := Metric.mem_nhds_iff.mp all
    let r := d/2
    have hr : 0<r := half_pos hd
    have er : e.source ∩ (e ⁻¹' Metric.ball c (r/8)) ∈ 𝓝 x :=
      inter_mem (e.open_source.mem_nhds hs) ((e.continuousAt hs).preimage_mem_nhds
        (Metric.ball_mem_nhds c (by positivity)))
    obtain ⟨W,hW,opW,inW⟩ := mem_nhds_iff.mp er
    refine ⟨i,a,r,hr,W,opW,inW,fun _ hz => hW hz,?_⟩
    intro y hy
    have inner := ball (Metric.closedBall_subset_ball (half_lt_self hd) hy)
    have plateau := atlas.plateau i x active inner.1
    exact ⟨U.observes i (subset_tsupport _ (plateau.trans_ne one_ne_zero)),plateau,inner.2⟩
  choose i a r hr W opW inW small paid using localCover
  have all : (univ : Set M)⊆⋃ x,W x := fun x _ => mem_iUnion.mpr ⟨x,inW x⟩
  obtain ⟨centers,finite⟩ := isCompact_univ.elim_finite_subcover W opW all
  refine ⟨⟨centers,i,a,r,hr,paid,?_⟩⟩
  intro x
  obtain ⟨z,hz⟩ := mem_iUnion.mp (finite (mem_univ x))
  obtain ⟨mem,hx⟩ := mem_iUnion.mp hz
  exact ⟨z,mem,small z x hx⟩

namespace FundedPolarChartCover

def collarRadius (r : ℝ) (j : ℕ) : ℝ := r/4+r/((j:ℝ)+2)

private theorem collar_strict {r : ℝ} (hr : 0<r) (j : ℕ) :
    collarRadius r (j+1)<collarRadius r j := by
  unfold collarRadius
  refine add_lt_add_of_le_of_lt (le_refl _) ?_
  apply div_lt_div_of_pos_left hr (by positivity)
  push_cast
  linarith

/-- Explicit nested domains for every ordinary stage, a compact
pulse buffer, and room for a compact initial seed price. -/
theorem stage_collars {atlas : BufferedScalarAtlas «ι» n M} {U : PrefixChartCollars atlas m}
    {P : A→Set M} (C : FundedPolarChartCover atlas U P) (a : M) :
    let c := atlas.chart (C.chart a) a
    let r := C.radius a
    let before := fun j : ℕ => Metric.ball c (collarRadius r j)
    let mid := fun j : Fin m => Metric.closedBall c (collarRadius r (j.val+1))
    let pulse := Metric.closedBall c (r/4)
    (∀ j,IsOpen (before j)) ∧ (∀ j, IsCompact (mid j)) ∧
    (∀ j,mid j⊆before j.val) ∧ (∀ j : Fin m,before (j.val+1)⊆mid j) ∧
    IsCompact pulse ∧ pulse⊆before m ∧
    (∀ j,before j⊆Metric.closedBall c (3*r/4)) ∧
    IsCompact (Metric.closedBall c (3*r/4)) ∧
    Metric.closedBall c (3*r/4)⊆Metric.ball c r ∧
    (∀ y∈Metric.ball c r, y∈U.patch (C.chart a) ∧ atlas.cutoff (C.chart a) y=1 ∧
      (atlas.chart (C.chart a)).symm y∈P (C.frame a)) := by
  intro c r before mid pulse
  have hr : 0<r := C.positive a
  refine ⟨fun _ => Metric.isOpen_ball,fun _ => isCompact_closedBall _ _,
    fun j => Metric.closedBall_subset_ball (collar_strict hr j.val),
    fun _ => Metric.ball_subset_closedBall,isCompact_closedBall _ _,?_,?_,
    isCompact_closedBall _ _,Metric.closedBall_subset_ball (by linarith),?_⟩
  · apply Metric.closedBall_subset_ball
    unfold collarRadius
    exact lt_add_of_pos_right _ (div_pos hr (by positivity))
  · intro j
    apply Metric.ball_subset_closedBall.trans
    apply Metric.closedBall_subset_closedBall
    have div : r/((j:ℝ)+2)≤r/2 := by
      apply div_le_div_of_nonneg_left hr.le (by norm_num)
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    unfold collarRadius
    linarith
  · intro y hy
    exact C.supported a y (Metric.ball_subset_closedBall hy)

set_option maxHeartbeats 650000 in
/-- Each late native center and scale reads the same preselected
material ball. Its open domain and compact material core are contained
in the already funded old observations. -/
theorem native_observation_rooms {atlas : BufferedScalarAtlas «ι» n M} {U : PrefixChartCollars atlas m}
    {P : A→Set M} (C : FundedPolarChartCover atlas U P) (center : «ι»→X) (s : FiniteInstallationFamily.Scale) (x : M) :
    ∃ a∈C.centers, ∃ y : X,
      let i := C.chart a
      let c := atlas.chart i a
      let r := C.radius a
      let pt := fun z : X => center i+(s:ℝ) • z
      let V := pt ⁻¹' Metric.ball c (r/8)
      let K := Metric.closedBall c (r/8)
      let Ω := Metric.ball c (r/4)
      (atlas.chart i).symm (pt y)=x ∧ y∈V ∧ IsOpen V ∧ IsCompact K ∧ IsOpen Ω ∧
      MapsTo pt V K ∧ K⊆Ω ∧ Ω⊆U.patch i ∧ V⊆pt ⁻¹' tsupport (atlas.cutoff i) ∧
      MapsTo (atlas.chart i).symm Ω (P (C.frame a)) := by
  obtain ⟨a,ha,hx,core⟩ := C.covers x
  let i := C.chart a
  let y := (s:ℝ)⁻¹ • (atlas.chart i x-center i)
  have py : center i+(s:ℝ) • y = atlas.chart i x := by
    dsimp only [y]
    rw [smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]
    exact (add_comm _ _).trans (sub_add_cancel _ _)
  refine ⟨a,ha,y,?_⟩
  intro i' c r pt V K Ω
  have hr : 0<r := C.positive a
  have room : K⊆Ω := Metric.closedBall_subset_ball (by dsimp [r]; linarith [C.positive a])
  have publicRows (z : X) (hz : z∈Ω) := C.supported a z
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (show r/4≤r by linarith) hz))
  have cont : Continuous pt := by
    change Continuous (fun z : X => center i' + (s : ℝ) • z)
    fun_prop
  have coreMap : MapsTo pt V K := fun z hz =>
    Metric.ball_subset_closedBall (show pt z ∈ Metric.ball c (r/8) from hz)
  refine ⟨?_,?_,Metric.isOpen_ball.preimage cont,
    isCompact_closedBall _ _,Metric.isOpen_ball,coreMap,
    room,fun _ hz => (publicRows _ hz).1,?_,fun _ hz => (publicRows _ hz).2.2⟩
  · change (atlas.chart i).symm (center i+(s:ℝ) • y)=x
    rw [py,(atlas.chart i).left_inv hx]
  · change center i+(s:ℝ) • y∈Metric.ball c (r/8)
    rwa [py]
  · intro z hz
    exact subset_tsupport _ ((publicRows (pt z) (room (coreMap hz))).2.1.trans_ne one_ne_zero)

end FundedPolarChartCover
#print axioms exists_preferred_unit_bufferedScalarAtlas

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
