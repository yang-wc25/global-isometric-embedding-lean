import CriticalEmbedding.Convergence.Smoothing.NativeChartTransitions
import CriticalEmbedding.Convergence.Smoothing.AtlasTaylorWindows
import CriticalEmbedding.Convergence.Smoothing.ChartDisplacementGain
import CriticalEmbedding.Convergence.Smoothing.UnifiedEstimates

/-!
# Smoothing in a fixed physical atlas at every native scale

For scalar or ambient-vector-valued inputs the reference charts may be
recentered before every use. The outer cutoff is pulled back by the same
coordinate dilation as the input. Consequently the entire assembled operator
at native width `b` agrees with the physical operator at width `s*b`.

The compact observation regions below are the supports of the outer cutoffs.
An active transition is estimated only where this region meets the topological
support of its inner weight. Both are compactly contained in their respective
charts. This supplies the partition and transition constants in the low,
gain, and moment bounds of the buffered smoothing argument (TeX 3323–3331,
3441–3455 and 3542–3561). The constants apply to arbitrary chart origins and
all common native scales at most one.
-/

noncomputable section
open Set Function Metric MeasureTheory Manifold IsManifold GlobalEmbedding.Offline
open scoped Topology ContDiff BigOperators

namespace CriticalEmbedding.Convergence.Smoothing

section Affine

variable {X M V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A fixed physical cutoff expressed at native center `c` and radius `s`. -/
def nativeOuterCutoff (θ : X → ℝ) (c : X) (s : {r : ℝ // 0 < r}) : X → ℝ :=
  θ ∘ (nativeCoordinateHomeomorph c s).symm

theorem nativeOuterCutoff_tsupport (θ : X → ℝ) (c : X) (s : {r : ℝ // 0 < r}) :
    tsupport (nativeOuterCutoff θ c s) = (fun y => c + (s : ℝ) • y) ⁻¹' tsupport θ :=
  tsupport_comp_eq_preimage θ (nativeCoordinateHomeomorph c s).symm

theorem nativeOuterCutoff_contDiff {θ : X → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (c : X) (s : {r : ℝ // 0 < r}) : ContDiff ℝ ∞ (nativeOuterCutoff θ c s) :=
  hθ.comp (contDiff_const.add (contDiff_const.smul contDiff_id))

theorem nativeOuterCutoff_hasCompactSupport {θ : X → ℝ} (hθ : HasCompactSupport θ)
    (c : X) (s : {r : ℝ // 0 < r}) : HasCompactSupport (nativeOuterCutoff θ c s) :=
  hθ.comp_homeomorph (nativeCoordinateHomeomorph c s).symm

theorem nativeOuterCutoff_support_in_chart {e : OpenPartialHomeomorph M X} {θ : X → ℝ}
    (hθ : tsupport θ ⊆ e.target) (c : X) (s : {r : ℝ // 0 < r}) :
    tsupport (nativeOuterCutoff θ c s) ⊆ (nativeChart e c s).target := by
  rw [nativeOuterCutoff_tsupport]
  exact fun _ hy => hθ hy

/-- One physical plateau radius is admissible in every contracted native
scale. There is no upper bound on the displacement of the chart origin. -/
theorem nativeOuterCutoff_plateau (e : OpenPartialHomeomorph M X) (θ : X → ℝ)
    (c : X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (x : M) {τ : ℝ}
    (hone : EqOn θ (fun _ => 1) (ball (e x) τ)) :
    EqOn (nativeOuterCutoff θ c s) (fun _ => 1) (ball (nativeChart e c s x) τ) := by
  intro y hy
  apply hone
  have hcenter : c + (s : ℝ) • nativeChart e c s x = e x :=
    (nativeCoordinateHomeomorph c s).symm_apply_apply (e x)
  apply mem_ball.mpr
  calc
    dist (c + (s : ℝ) • y) (e x) =
        dist (c + (s : ℝ) • y) (c + (s : ℝ) • nativeChart e c s x) :=
      congrArg (dist (c + (s : ℝ) • y)) hcenter.symm
    _ = (s : ℝ) * dist y (nativeChart e c s x) := by
      rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos s.property, dist_eq_norm]
    _ ≤ dist y (nativeChart e c s x) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (dist_nonneg (x := y) (y := nativeChart e c s x))
    _ < τ := mem_ball.mp hy

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

/-- Exact width conversion for an actual weighted-chart convolution, including
its extension by the outer cutoff. The identity holds at every point as a
statement about the chosen coordinate functions. -/
theorem chartConvolution_nativeOuterCutoff (μ : Measure X) [μ.IsAddHaarMeasure]
    (K : X → ℝ) (e : OpenPartialHomeomorph M X) (θ : X → ℝ) (u : M → V)
    (c : X) (s : {r : ℝ // 0 < r}) {b : ℝ} (hb : 0 < b) (x : M) :
    chartConvolution μ (scaledMomentKernel b K) (nativeChart e c s)
      (nativeOuterCutoff θ c s) u x =
      chartConvolution μ (scaledMomentKernel ((s : ℝ)*b) K) e θ u x := by
  let a := nativeChart e c s
  have hcenter : c + (s : ℝ) • a x = e x :=
    (nativeCoordinateHomeomorph c s).symm_apply_apply (e x)
  have h := nativeConvolution_affine_transport μ K (cutoffCoordinateInput e θ u)
    c (a x) (1 : ℝ) s.property hb
  simp only [one_smul, hcenter] at h
  exact h

/-- Chartwise affine transport commutes with the actual partition sum. Thus
working in the smaller physical convolution balls preserves the very same
smoothed global map used in the comparison. -/
theorem chartSmoothing_nativeOuterCutoff [ChartedSpace X M] {ι : Type*} [Fintype ι]
    (μ : Measure X) [μ.IsAddHaarMeasure] (K : X → ℝ)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,X) M univ)
    (e : ι → OpenPartialHomeomorph M X) (θ : ι → X → ℝ) (u : M → V)
    (c : ι → X) (s : {r : ℝ // 0 < r}) {b : ℝ} (hb : 0 < b) :
    chartSmoothing μ (scaledMomentKernel b K) part (fun i => nativeChart (e i) (c i) s)
      (fun i => nativeOuterCutoff (θ i) (c i) s) u =
      chartSmoothing μ (scaledMomentKernel ((s : ℝ)*b) K) part e θ u := by
  funext x
  rw [chartSmoothing_eq_sum, chartSmoothing_eq_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun v => part i x • v)
    (chartConvolution_nativeOuterCutoff μ K (e i) (θ i) u (c i) s hb x)

end Affine

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)

/-- Physical finite-atlas data, chosen on the manifold before its native
spatial scale, output grade or scalar input. -/
structure BufferedScalarAtlas (ι : Type*) (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (E n) M] where
  chart : ι → OpenPartialHomeomorph M (E n)
  smoothChart : ∀ i, chart i ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M
  part : SmoothPartitionOfUnity ι 𝓘(ℝ,E n) M univ
  subordinate : part.IsSubordinate (fun i => (chart i).source)
  cutoff : ι → E n → ℝ
  smoothCutoff : ∀ i, ContDiff ℝ ∞ (cutoff i)
  compactCutoff : ∀ i, HasCompactSupport (cutoff i)
  supportCutoff : ∀ i, tsupport (cutoff i) ⊆ (chart i).target
  radius : ℝ
  radius_pos : 0 < radius
  plateau : ∀ i, ∀ x ∈ tsupport (part i), EqOn (cutoff i) (fun _ => 1) (ball (chart i x) radius)

/-- On a compact manifold, finitely many preferred charts and their actual
smooth partition and outer buffers realize the data, also for an empty manifold. -/
theorem exists_bufferedScalarAtlas [CompactSpace M] [T2Space M] [IsManifold IM ∞ M] :
    ∃ I : Finset M, Nonempty (BufferedScalarAtlas I n M) := by
  classical
  let U (x : M) := (chartAt X x).source
  have cover : univ ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source X x⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover U (fun x => (chartAt X x).open_source) cover
  let e (i : I) := chartAt X i.val
  have cover' : univ ⊆ ⋃ i : I, (e i).source := by
    intro x hx
    obtain ⟨i, h⟩ := mem_iUnion.mp (hI hx)
    obtain ⟨hi, hx'⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩
  obtain ⟨part,θ,r,hpart,hr,hθ⟩ := exists_finite_chart_buffers e (fun i => (e i).source)
    (fun i => (e i).open_source) cover' (fun _ => Subset.rfl)
  exact ⟨I, ⟨⟨e, fun i => chart_mem_maximalAtlas (I := IM) i.val,
    part, hpart, θ, fun i => (hθ i).1, fun i => (hθ i).2.1, fun i => (hθ i).2.2.1,
    r, hr, fun i => (hθ i).2.2.2.2⟩⟩⟩

namespace BufferedScalarAtlas

variable {ι : Type*} [Fintype ι] (A : BufferedScalarAtlas ι n M)

/-- Observe the whole physical compact region in which the outer cutoff is supported. -/
def observationBody (i : ι) : Set M := (A.chart i).symm '' tsupport (A.cutoff i)

theorem compact_observationBody (i : ι) : IsCompact (A.observationBody i) :=
  (A.compactCutoff i).image_of_continuousOn ((A.chart i).symm.continuousOn.mono (A.supportCutoff i))

theorem observationBody_subset_source (i : ι) : A.observationBody i ⊆ (A.chart i).source := by
  rintro _ ⟨w,hw,rfl⟩
  exact (A.chart i).map_target (A.supportCutoff i hw)

/-- Chart `l` observes an active weight `i` precisely on the indicated
compact part of their overlap, expressed in the coordinates of `l`. -/
def activeOverlap (i l : ι) : Set X :=
  A.chart l '' (A.observationBody l ∩ tsupport (A.part i))

theorem compact_activeOverlap (i l : ι) : IsCompact (A.activeOverlap i l) := by
  apply ((A.compact_observationBody l).inter_right (isClosed_tsupport (A.part i))).image_of_continuousOn
  exact (A.chart l).continuousOn.mono (fun _ hx => A.observationBody_subset_source l hx.1)

theorem activeOverlap_subset (i l : ι) :
    A.activeOverlap i l ⊆ (A.chart l).target ∩ (A.chart l).symm ⁻¹' (A.chart i).source := by
  rintro _ ⟨x,⟨hx,ha⟩,rfl⟩
  have hxl := A.observationBody_subset_source l hx
  refine ⟨(A.chart l).map_source hxl, ?_⟩
  change (A.chart l).symm (A.chart l x) ∈ (A.chart i).source
  rw [(A.chart l).left_inv hxl]
  exact A.subordinate i ha

/-- Native charts keep their fixed physical bases, with independent origins. -/
abbrev nativeCharts (c : ι → X) (s : {r : ℝ // 0 < r}) (i : ι) :=
  nativeChart (A.chart i) (c i) s

abbrev nativeCutoffs (c : ι → X) (s : {r : ℝ // 0 < r}) (i : ι) :=
  nativeOuterCutoff (A.cutoff i) (c i) s

theorem native_window_subset_cutoff (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    (i : ι) : closure (atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius) ⊆
      tsupport (A.nativeCutoffs c s i) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro y hy
  obtain ⟨_, ⟨x,hx,rfl⟩, hd⟩ := mem_thickening_iff.mp hy
  have h := nativeOuterCutoff_plateau (A.chart i) (A.cutoff i) (c i) s hs x (A.plateau i x hx)
  exact subset_tsupport _ (ne_of_eq_of_ne (h (mem_ball.mpr hd)) one_ne_zero)

theorem compact_native_window (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    (i : ι) : IsCompact (closure (atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius)) :=
  (nativeOuterCutoff_hasCompactSupport (A.compactCutoff i) (c i) s).of_isClosed_subset
    isClosed_closure (A.native_window_subset_cutoff c s hs i)

theorem mem_activeOverlap {c : ι → X} {s : {r : ℝ // 0 < r}} {l : ι} {z : X}
    (hz : z ∈ tsupport (A.nativeCutoffs c s l)) (i : ι)
    (hi : i ∈ A.part.fintsupport ((A.nativeCharts c s l).symm z)) :
    c l + (s : ℝ) • z ∈ A.activeOverlap i l := by
  rw [nativeOuterCutoff_tsupport] at hz
  have hphys : c l + (s : ℝ) • z ∈ tsupport (A.cutoff l) := hz
  refine ⟨(A.nativeCharts c s l).symm z, ⟨⟨_,hphys,rfl⟩,(A.part.mem_fintsupport_iff _ i).mp hi⟩, ?_⟩
  exact (A.chart l).right_inv (A.supportCutoff l hphys)

/-- One finite derivative price for the weights and one for the active chart
transitions. Both are fixed before the centers and the spatial scale. -/
theorem exists_native_observation_prices (J : ℕ) :
    ∃ P T : ℝ, 0 ≤ P ∧ 1 ≤ T ∧ ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ l z, z ∈ tsupport (A.nativeCutoffs c s l) →
      ∀ i ∈ A.part.fintsupport ((A.nativeCharts c s l).symm z),
      (∀ k ≤ J, ‖iteratedFDeriv ℝ k ((A.part i) ∘ (A.nativeCharts c s l).symm) z‖ ≤ P) ∧
      (∀ k, 1 ≤ k → k ≤ J →
        ‖iteratedFDeriv ℝ k ((A.nativeCharts c s i) ∘ (A.nativeCharts c s l).symm) z‖ ≤ T^k) := by
  classical
  have reg (i l : ι) : ContDiffOn ℝ ∞ ((A.part i) ∘ (A.chart l).symm) (A.chart l).target := by
    intro z hz
    exact (((A.part i).contMDiff.contMDiffAt.comp z
      (contMDiffAt_symm_of_mem_maximalAtlas (A.smoothChart l) hz)).contDiffAt).contDiffWithinAt
  choose C hC hjet using fun (i l : ι) => GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    (A.compactCutoff l) (A.chart l).open_target (A.supportCutoff l)
    ((A.part i) ∘ (A.chart l).symm) (reg i l)
  let price (a : ι × ι × Fin (J+1)) : ℝ := C a.1 a.2.1 a.2.2.val
  have hprice (a) : 0 ≤ price a := hC _ _ _
  let P : ℝ := ∑ a, price a
  have hP : 0 ≤ P := Finset.sum_nonneg fun a _ => hprice a
  obtain ⟨T,hT,htrans⟩ := exists_finite_nativeTransition_power_bound A.chart A.smoothChart
    A.activeOverlap A.compact_activeOverlap A.activeOverlap_subset J
  refine ⟨P,T,hP,hT,?_⟩
  intro c s hs l z hz i hi
  constructor
  · intro k hk
    have hphys : c l + (s : ℝ) • z ∈ tsupport (A.cutoff l) := by
      rwa [nativeOuterCutoff_tsupport] at hz
    let f : X → ℝ := (A.part i) ∘ (A.chart l).symm
    have hscale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
      f (c l) (inv_ne_zero s.property.ne') k z
    simp only [inv_inv] at hscale
    change ‖iteratedFDeriv ℝ k (fun y => f (c l + (s : ℝ) • y)) z‖ ≤ P
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg s.property.le _)]
    calc
      _ ≤ 1 * ‖iteratedFDeriv ℝ k f (c l + (s : ℝ) • z)‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ s.property.le hs) (norm_nonneg _)
      _ ≤ C i l k := by simpa only [one_mul] using hjet i l k _ hphys
      _ ≤ P := Finset.single_le_sum (f := price) (fun a _ => hprice a)
        (Finset.mem_univ (i,l,⟨k,by omega⟩))
  · intro k hk hJ
    exact htrans i l (c i) (c l) s hs k hk hJ z (A.mem_activeOverlap hz i hi)

/-- The native windows cover the manifold by open neighborhoods. The whole
closure of each window lies in its own outer support. -/
theorem native_windows_cover (c : ι → X) (s : {r : ℝ // 0 < r}) (x : M) :
    ∃ i, x ∈ (A.nativeCharts c s i).source ∧ A.nativeCharts c s i x ∈
      atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius := by
  obtain ⟨i,hi⟩ := A.part.exists_pos_of_mem (mem_univ x)
  have hactive : x ∈ tsupport (A.part i) := subset_tsupport (A.part i) hi.ne'
  exact ⟨i, A.subordinate i hactive, mem_thickening_iff.mpr
    ⟨_,⟨x,hactive,rfl⟩,by simpa only [dist_self] using A.radius_pos⟩⟩

theorem ball_subset_native_window (c : ι → X) (s : {r : ℝ // 0 < r}) (i : ι)
    {x : M} (hx : x ∈ tsupport (A.part i)) {b : ℝ} (hb : 2*b ≤ A.radius) :
    ball (A.nativeCharts c s i x) (2*b) ⊆ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius :=
  (ball_subset_ball hb).trans (ball_subset_thickening
    (show A.nativeCharts c s i x ∈ A.nativeCharts c s i '' tsupport (A.part i) from ⟨x,hx,rfl⟩) _)

theorem native_plateau (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    (i : ι) {x : M} (hx : x ∈ tsupport (A.part i)) {b : ℝ} (hb : 2*b ≤ A.radius) :
    EqOn (A.nativeCutoffs c s i) (fun _ => 1) (ball (A.nativeCharts c s i x) (2*b)) :=
  (nativeOuterCutoff_plateau (A.chart i) (A.cutoff i) (c i) s hs x (A.plateau i x hx)).mono
    (ball_subset_ball hb)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A single scalar or ambient-vector smoother in the coordinates used for the iteration. -/
def smoothMap (c : ι → X) (s : {r : ℝ // 0 < r}) (m : ℕ) (b : ℝ) (u : M → V) : M → V :=
  chartSmoothing volume (scaledMomentKernel b (smoothingKernel n m)) A.part
    (A.nativeCharts c s) (A.nativeCutoffs c s) u

theorem smoothMap_eq_physical (c : ι → X) (s : {r : ℝ // 0 < r}) (m : ℕ)
    {b : ℝ} (hb : 0 < b) (u : M → V) :
    A.smoothMap c s m b u = chartSmoothing volume (scaledMomentKernel ((s : ℝ)*b) (smoothingKernel n m))
      A.part A.chart A.cutoff u :=
  chartSmoothing_nativeOuterCutoff volume (smoothingKernel n m) A.part A.chart A.cutoff u c s hb

variable [IsManifold 𝓘(ℝ, E n) ∞ M]

theorem smoothMap_contMDiff (c : ι → X) (s : {r : ℝ // 0 < r}) (m : ℕ) (b : ℝ)
    {u : M → V} (hu : ContMDiff IM 𝓘(ℝ,V) ∞ u) : ContMDiff IM 𝓘(ℝ,V) ∞ (A.smoothMap c s m b u) :=
  chartSmoothing_contMDiff volume ((scaledMomentKernel_contDiff (smoothingKernel_spec n m).1 b).continuous.locallyIntegrable)
    A.part (fun i => nativeChart_mem_maximalAtlas (A.smoothChart i) _ _) A.subordinate
    (fun i => nativeOuterCutoff_contDiff (A.smoothCutoff i) _ _)
    (fun i => nativeOuterCutoff_hasCompactSupport (A.compactCutoff i) _ _)
    (fun i => nativeOuterCutoff_support_in_chart (A.supportCutoff i) _ _) hu

/-- The low constant precedes all kernel orders, native scales, origins,
widths, and inputs. Source estimates are required only on the windows
sampled by the convolution. The estimates for the output extend to the whole
outer support of every observing chart. -/
theorem exists_smoothMap_C3_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (m : ℕ) (b : ℝ), 0 < b → 2*b ≤ A.radius →
      ∀ (u : M → V), ContMDiff IM 𝓘(ℝ,V) ∞ u → ∀ B : ℝ, 0 ≤ B →
      (∀ i, ∀ j ≤ 3, ∀ w ∈ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius,
        ‖iteratedFDeriv ℝ j (u ∘ (A.nativeCharts c s i).symm) w‖ ≤ B) →
      ∀ l, ∀ z ∈ tsupport (A.nativeCutoffs c s l), ∀ j ≤ 3,
        ‖iteratedFDeriv ℝ j (A.smoothMap c s m b u ∘ (A.nativeCharts c s l).symm) z‖ ≤ C*B := by
  obtain ⟨P,T,hP,hT,hprice⟩ := A.exists_native_observation_prices 3
  let C := atlasC3Cost (Fintype.card ι) P T
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro c s hs m b hb hbτ u hu B hB hsource l z hz j hj
  have hk := smoothingKernel_spec n m
  have htarget := nativeOuterCutoff_support_in_chart (A.supportCutoff l) (c l) s hz
  have hactive := hprice c s hs l z hz
  apply (chartSmoothing_native_C3_le volume hk.1 hk.2.1 hk.2.2.1 (smoothingKernel_L1_le_two n m)
    A.part (A.nativeCharts c s) (fun i => nativeChart_mem_maximalAtlas (A.smoothChart i) _ _)
    A.subordinate (A.nativeCutoffs c s) (fun i => nativeOuterCutoff_contDiff (A.smoothCutoff i) _ _)
    (fun i => nativeOuterCutoff_hasCompactSupport (A.compactCutoff i) _ _)
    (fun i => nativeOuterCutoff_support_in_chart (A.supportCutoff i) _ _) u hu
    (A.nativeCharts c s l) (nativeChart_mem_maximalAtlas (A.smoothChart l) _ _) htarget hj hb
    (Fintype.card ι) hP hB (zero_le_one.trans hT) (Finset.card_le_univ _)
    (fun i hi => (hactive i hi).1) (fun i hi => (hactive i hi).2)
    (fun i hi => A.native_plateau c s hs i ((A.part.mem_fintsupport_iff _ i).mp hi) hbτ) ?_).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 C) hB)
  intro i hi a ha w hw
  exact hsource i a ha w (A.ball_subset_native_window c s i ((A.part.mem_fintsupport_iff _ i).mp hi) hbτ hw)

/-- Higher derivatives of the same map cost `k` inverse widths when three
source derivatives are available. Compactness supplies the observation
prices at order `3+k` before choosing the kernel and both spatial scales. -/
theorem exists_smoothMap_gain_bound (k : ℕ) :
    ∃ P T : ℝ, 0 ≤ P ∧ 1 ≤ T ∧ ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (m : ℕ) (b : ℝ), 0 < b → b ≤ 1 → 2*b ≤ A.radius →
      ∀ (u : M → V), ContMDiff IM 𝓘(ℝ,V) ∞ u → ∀ B : ℝ, 0 ≤ B →
      (∀ i, ∀ j ≤ 3, ∀ w ∈ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius,
        ‖iteratedFDeriv ℝ j (u ∘ (A.nativeCharts c s i).symm) w‖ ≤ B) →
      ∀ l, ∀ z ∈ tsupport (A.nativeCutoffs c s l),
        ‖iteratedFDeriv ℝ (3+k) (A.smoothMap c s m b u ∘ (A.nativeCharts c s l).symm) z‖ ≤
          (atlasJetCost (Fintype.card ι) P T (3+k) * kernelJetBudget volume (smoothingKernel n m) k) *
            (B * (b⁻¹)^k) := by
  obtain ⟨P,T,hP,hT,hprice⟩ := A.exists_native_observation_prices (3+k)
  refine ⟨P,T,hP,hT,?_⟩
  intro c s hs m b hb hb1 hbτ u hu B hB hsource l z hz
  let e := A.nativeCharts c s
  let θ := A.nativeCutoffs c s
  have hk := smoothingKernel_spec n m
  have htarget := nativeOuterCutoff_support_in_chart (A.supportCutoff l) (c l) s hz
  have hactive := hprice c s hs l z hz
  obtain ⟨hU,hV,_,_,hone,hmem,_,hseg⟩ := atlasTaylorWindow_spec A.part e θ A.radius_pos
    (fun i => nativeOuterCutoff_support_in_chart (A.supportCutoff i) _ _)
    (fun i x hx => nativeOuterCutoff_plateau (A.chart i) (A.cutoff i) (c i) s hs x (A.plateau i x hx))
  apply chartSmoothing_displacement_high_gain A.part e
    (fun i => nativeChart_mem_maximalAtlas (A.smoothChart i) _ _) A.subordinate θ
    (fun i => nativeOuterCutoff_contDiff (A.smoothCutoff i) _ _)
    (fun i => nativeOuterCutoff_hasCompactSupport (A.compactCutoff i) _ _)
    (fun i => nativeOuterCutoff_support_in_chart (A.supportCutoff i) _ _)
    (e l) (nativeChart_mem_maximalAtlas (A.smoothChart l) _ _) htarget k (Fintype.card ι)
    hP (zero_le_one.trans hT) (Finset.card_le_univ _)
    (fun i hi => (hactive i hi).1) (fun i hi => (hactive i hi).2)
    _ _ hU hV (fun i hi => hmem i _ ((A.part.mem_fintsupport_iff _ i).mp hi))
    (fun i _ => hone i) volume hk.1 hk.2.1 hb hb1 ?_ u hu hB (fun i _ => hsource i)
  intro i _ w hw y hy
  simpa only [one_smul] using hseg (smoothingKernel n m) hk.2.2.1 b hb hbτ i w hw y hy 1
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)

/-- The signed moment remainder receives the full native power `b^(m+3-j)`
through order `m+2`. The output is compared with the original unfiltered map
in every observing chart. -/
theorem exists_smoothMap_moment_bound (m : ℕ) :
    ∃ P T : ℝ, 0 ≤ P ∧ 1 ≤ T ∧ ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ b : ℝ, 0 < b → b ≤ 1 → 2*b ≤ A.radius →
      ∀ (u : M → V), ContMDiff IM 𝓘(ℝ,V) ∞ u → ∀ B : ℝ, 0 ≤ B →
      (∀ i, ∀ w ∈ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius,
        ‖iteratedFDeriv ℝ (m+3) (u ∘ (A.nativeCharts c s i).symm) w‖ ≤ B) →
      ∀ l, ∀ z ∈ tsupport (A.nativeCutoffs c s l), ∀ j ≤ m+2,
        ‖iteratedFDeriv ℝ j (fun w => A.smoothMap c s m b u ((A.nativeCharts c s l).symm w) -
          u ((A.nativeCharts c s l).symm w)) z‖ ≤
          atlasJetCost (Fintype.card ι) P T j * (2*B*b^(m+3-j)) := by
  obtain ⟨P,T,hP,hT,hprice⟩ := A.exists_native_observation_prices (m+2)
  refine ⟨P,T,hP,hT,?_⟩
  intro c s hs b hb hb1 hbτ u hu B hB hsource l z hz j hj
  have htarget := nativeOuterCutoff_support_in_chart (A.supportCutoff l) (c l) s hz
  have hactive := hprice c s hs l z hz
  have hball i (hi : i ∈ A.part.fintsupport ((A.nativeCharts c s l).symm z)) :=
    A.ball_subset_native_window c s i ((A.part.mem_fintsupport_iff _ i).mp hi) hbτ
  apply chartSmoothing_displacement_error_jet_le n m j hj A.part (A.nativeCharts c s)
    (fun i => nativeChart_mem_maximalAtlas (A.smoothChart i) _ _) A.subordinate
    (A.nativeCutoffs c s) (fun i => nativeOuterCutoff_contDiff (A.smoothCutoff i) _ _)
    (fun i => nativeOuterCutoff_hasCompactSupport (A.compactCutoff i) _ _)
    (fun i => nativeOuterCutoff_support_in_chart (A.supportCutoff i) _ _) u hu
    (A.nativeCharts c s l) (nativeChart_mem_maximalAtlas (A.smoothChart l) _ _) htarget hb hb1
    (Fintype.card ι) hP hB (zero_le_one.trans hT) (Finset.card_le_univ _)
    (fun i hi k hk => (hactive i hi).1 k (hk.trans hj))
    (fun i hi k hk hk' => (hactive i hi).2 k hk (hk'.trans hj)) ?_
    (fun i hi => A.native_plateau c s hs i ((A.part.mem_fintsupport_iff _ i).mp hi) hbτ)
    (fun i hi w hw => hsource i w (hball i hi hw))
  intro i hi w hw
  exact nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s
    (A.native_window_subset_cutoff c s hs i (subset_closure (hball i hi hw)))

end BufferedScalarAtlas
end CriticalEmbedding.Convergence.Smoothing
end
