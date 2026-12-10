import CriticalEmbedding.Endpoint.GaussianMaterialCoefficients
import CriticalEmbedding.Endpoint.FixedGaussianPlacement
import CriticalEmbedding.Convergence.PhysicalFixedMomentPrimary

/-!
# A common physical placement for a material Gaussian source

The raw zeros off the physical chart body and the actual values on that
body identify a pair of global fields. All positive-width chart germs
then follow from the chart indicator construction. A single open center
buffer and a single width work for every angular mark. For a growing
normalized cutoff, the physical radius that must fit is d/ρ.
-/

noncomputable section

open Set Filter Function Metric MeasureTheory Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Topology ContDiff Classical BigOperators

namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 220000

section Window

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A common open neighborhood of the compact set of centers. The
offset window is fixed before the center and physical displacement. -/
structure GaussianSourceTube (K W U : Set X) where
  cap : ℝ
  positive : 0 < cap
  centerWindow : Set X
  openCenters : IsOpen centerWindow
  centers : K ⊆ centerWindow
  inside : centerWindow ⊆ U
  flight : ∀ a : ℝ, |a| ≤ cap → ∀ x ∈ centerWindow, ∀ y ∈ W, x+a • y ∈ U

theorem exists_gaussianSourceTube (K W U : Set X) (hK : IsCompact K) (hW : IsCompact W)
    (op : IsOpen U) (inside : K ⊆ U) : Nonempty (GaussianSourceTube K W U) := by
  let track := fun t : ℝ × (X × X) ↦ t.2.1 + t.1 • t.2.2
  have reg : Continuous track := (continuous_fst.comp continuous_snd).add
    (continuous_fst.smul (continuous_snd.comp continuous_snd))
  obtain ⟨cap,pos,V,vopen,cover,move⟩ := exists_material_track_tube (K ×ˢ W) (hK.prod hW) U op track
    (fun _ _ ↦ reg.continuousAt) (fun p hp ↦ by simpa [track] using inside hp.1)
  obtain ⟨O,Y,hO,hY,kO,wY,rect⟩ := generalized_tube_lemma hK hW vopen cover
  refine ⟨⟨cap,pos,O ∩ U,hO.inter op,fun x hx ↦ ⟨kO hx,inside hx⟩,inter_subset_right,?_⟩⟩
  intro a ha x hx y hy
  exact move a ha (x,y) (rect ⟨hx.1,wY hy⟩)

/-- One common positive cutoff width for a finite collection of tubes.
No inhabited index is needed. The individual chart buffers are kept. -/
theorem exists_finite_gaussian_width {«ι» : Type*} [Fintype «ι»] (K W U : «ι» → Set X)
    (T : ∀ i, GaussianSourceTube (K i) (W i) (U i)) :
    ∃ d > 0, ∀ i, d ≤ (T i).cap := by
  classical
  let fees : Finset ℝ := insert 1 (Finset.univ.image fun i ↦ (T i).cap)
  let present : fees.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨fees.min' present,?_,?_⟩
  · have hm := fees.min'_mem present
    rcases Finset.mem_insert.mp hm with eq | member
    · rw [eq]; norm_num
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp member
      rw [← eq]
      exact (T i).positive
  · intro i
    exact fees.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- A compact physical chart body constrains d/ρ. Every element of
the rescaled normalized support maps to an offset in the original
support, independently of the value of either amplitude. -/
theorem GaussianSourceTube.cutoff_body {K W U : Set X} (T : GaussianSourceTube K W U)
    (χ : X → ℝ) (support : tsupport χ ⊆ W) (x : X) (hx : x ∈ T.centerWindow)
    (d : {a : ℝ // 0 < a}) {ρ : ℝ} (hr : ρ ≠ 0) (small : |(d:ℝ)/ρ| ≤ T.cap) :
    (fun y : X ↦ x+(d:ℝ) • y) '' tsupport (fun y : X ↦ χ (ρ • y)) ⊆ U := by
  rintro _ ⟨y,hy,rfl⟩
  have sy : ρ • y ∈ tsupport χ :=
    tsupport_comp_subset_preimage χ (continuous_const.smul continuous_id) hy
  have h := T.flight ((d:ℝ)/ρ) small x hx (ρ • y) (support sy)
  simpa only [smul_smul,div_mul_cancel₀ _ hr] using h

/-- A radius schedule reaches a common physical width, before any
center, angle, physical positions or quadrature nodes are selected. -/
theorem exists_gaussian_radius_width {ρ : ℝ → ℝ} (cap : ℝ) (pos : 0 < cap)
    (small : Tendsto (fun d ↦ d/ρ d) (𝓝[>] (0:ℝ)) (𝓝 0))
    (nonzero : ∀ᶠ d in 𝓝[>] (0:ℝ), ρ d ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ d ∈ Ioc 0 η, ρ d ≠ 0 ∧ |d/ρ d| ≤ cap := by
  have paid : ∀ᶠ d in 𝓝[>] (0:ℝ), ρ d ≠ 0 ∧ |d/ρ d| ≤ cap := by
    have lim : Tendsto (fun d ↦ |d/ρ d|) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using small.abs
    filter_upwards [nonzero,lim.eventually_lt_const pos] with d hd bd using ⟨hd,bd.le⟩
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp paid)
  refine ⟨r/2,by linarith,?_⟩
  intro d hd
  have mem : d ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd.1]
    linarith [hd.2]
  exact ball mem hd.1

theorem gaussian_power_effective_radius {ν : ℝ} (small : ν < 1) :
    Tendsto (fun d : ℝ ↦ d/d^ν) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := gaussian_inverseRadius_tendsto (show Tendsto (fun d : ℝ ↦ d) (𝓝[>] (0:ℝ)) (𝓝 0)
    from nhdsWithin_le_nhds) (show 0 < 1-ν by linarith)
  apply h.congr'
  filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))] with d hd
  rw [Real.rpow_sub hd,Real.rpow_one]

end Window

section Material

variable {n : ℕ} {«ι» M Ω : Type*} [Fintype «ι»] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IV" => 𝓘(ℝ,V)
local notation "Pos" => {d : ℝ // 0 < d}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance gspChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance gspChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance gspFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

/-- The existing fixed-site implementations use the same source-chart
indicator. The observation compact is independent of either global
position; an empty observation compact suffices for this comparison. -/
def fixedGaussianEndpointSite {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} (B : FixedGaussianMaterial site) :
    FixedGaussianSite n M where
  chart := B.chart
  maximal := nativeChart_mem_maximalAtlas (site.atlas.smoothChart B.source) _ _
  center := B.center
  width := B.width
  covector := B.frequency
  cutoff := B.cutoff
  smoothCutoff := B.regular
  compactCutoff := B.compact
  reAmplitude := B.cosine
  imAmplitude := B.sine
  smoothReal := B.cosine_regular
  smoothImag := B.sine_regular
  footprintIn := B.target
  observation := ∅
  compactObservation := isCompact_empty
  observationIn := empty_subset _

/-- Strict identity on the two whole global position maps. No
comparison via spectra or scalar Gram values is needed. -/
theorem fixedGaussian_sourceFamily_eq {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} (B : Ω → FixedGaussianMaterial site) :
    fixedGaussianPrimary (fun θ ↦ fixedGaussianEndpointSite (B θ)) = FixedGaussianMaterial.family B := rfl

/-- Coefficients may vary with angle and center, but the polynomial
menu is common. One mark determines all spatial offsets of a placed
pair. Its physical width is inserted from the actual width argument. -/
structure CenteredGaussianMenu (Ω : Type*) (n : ℕ) where
  size : ℕ
  coordinate : Fin n → E n →L[ℝ] ℝ
  grade : Fin size → ℕ
  multi : Fin size → Fin n → ℕ
  cutoff : E n → ℝ
  regularCutoff : ContDiff ℝ ∞ cutoff
  compactCutoff : HasCompactSupport cutoff
  plateau : ∀ y : E n, ‖y‖ < 1 → cutoff y = 1
  data : Ω → ℝ × E n → PolynomialMark (Fin size) n (criticalDim n)
  smooth : ∀ θ, PolynomialMarkSmooth (data θ)

namespace CenteredGaussianMenu

variable (G : CenteredGaussianMenu Ω n)

def mark (θ : Ω) (p : ℝ × X) := { G.data θ p with width := p.1 }

theorem mark_smooth (θ : Ω) : PolynomialMarkSmooth (G.mark θ) :=
  ⟨contDiff_fst,(G.smooth θ).weight,(G.smooth θ).frequency,(G.smooth θ).damping,
    (G.smooth θ).chirp,(G.smooth θ).realCoeff,(G.smooth θ).imagCoeff⟩

/-- Uncut slow shapes include anisotropic damping and chirp. The
fixed source's compact cutoff is applied separately and exactly once. -/
def amplitude (θ : Ω) (p : ℝ × X) (imag : Bool) : X → V :=
  (G.mark θ p).chartAmplitude G.cutoff G.coordinate G.grade G.multi false imag 0

private theorem smoothRelativeDamping {Q : X → ℝ} (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (relativeFactor Q) := by
  unfold relativeFactor
  have hsq : ContDiff ℝ ∞ (fun y : X => ‖y‖ ^ 2) := by
    have heq : (fun y : X => ‖y‖ ^ 2) = fun y : X => inner ℝ y y :=
      funext fun y => (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    exact (contDiff_id (E := X)).inner ℝ contDiff_id
  exact (contDiff_const.mul (hsq.sub hQ)).exp

private theorem uncut_regular {J : Type} [Fintype J] (m : PolynomialMark J n (criticalDim n))
    (χ : X → ℝ) (coord : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ)
    (imag : Bool) : ContDiff ℝ ∞ (m.chartAmplitude χ coord grade multi false imag 0) := by
  have poly (c : J → V) : ContDiff ℝ ∞ (m.polynomial coord grade multi c) := by
    unfold PolynomialMark.polynomial
    fun_prop
  have phase : ContDiff ℝ ∞ (fun y : X ↦ m.chirp y y / 2) := by fun_prop
  have gaussian : ContDiff ℝ ∞ (relativeFactor (fun y : X ↦ m.damping y y)) :=
    smoothRelativeDamping (m.damping.contDiff.clm_apply contDiff_id)
  have wave : ContDiff ℝ ∞ (m.chirped coord grade multi imag) := by
    cases imag
    · exact (phase.cos.smul (poly _)).sub (phase.sin.smul (poly _))
    · exact (phase.sin.smul (poly _)).add (phase.cos.smul (poly _))
  exact gaussian.smul wave

theorem amplitude_regular (θ : Ω) (p : ℝ × X) (imag : Bool) : ContDiff ℝ ∞ (G.amplitude θ p imag) :=
  uncut_regular (G.mark θ p) G.cutoff G.coordinate G.grade G.multi imag

theorem cut_amplitude (θ : Ω) (p : ℝ × X) (imag : Bool) (ρ : ℝ) :
    (fun y ↦ G.cutoff (ρ • y) • G.amplitude θ p imag y) =
      (G.mark θ p).chartAmplitude G.cutoff G.coordinate G.grade G.multi true imag ρ := by
  funext y
  change G.cutoff (ρ • y) • (relativeFactor _ y • _) = relativeFactor _ y • (G.cutoff (ρ • y) • _)
  exact smul_comm _ _ _

/-- The actual common open part of the chosen native chart and its
prescribed physical window. Membership in a closed window alone would
not allow movement of the center. -/
def sourceInterior (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι») : Set X :=
  interior ((site.chart i).target ∩ ((site.chart i).symm ⁻¹' site.window i))
private theorem sourceInterior_mem {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {v : X}
    (h : v ∈ sourceInterior site i) : v ∈ (site.chart i).target ∧ (site.chart i).symm v ∈ site.window i :=
  show v ∈ ((site.chart i).target ∩ ((site.chart i).symm ⁻¹' site.window i)) from interior_subset h


def material {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {K W : Set X}
    (T : GaussianSourceTube K W (sourceInterior site i)) (support : tsupport G.cutoff ⊆ W)
    (d : Pos) (x : X) (hx : x ∈ T.centerWindow) (θ : Ω) (ρ : ℝ) (hr : ρ ≠ 0)
    (small : |(d:ℝ)/ρ| ≤ T.cap) : FixedGaussianMaterial site where
  source := i
  center := x
  width := d
  frequency := (G.mark θ (d,x)).frequency
  cutoff y := G.cutoff (ρ • y)
  regular := G.regularCutoff.comp (contDiff_id.const_smul ρ)
  compact := G.compactCutoff.comp_smul hr
  cosine := G.amplitude θ (d,x) false
  sine := G.amplitude θ (d,x) true
  cosine_regular := G.amplitude_regular θ (d,x) false
  sine_regular := G.amplitude_regular θ (d,x) true
  target := fun _ hy ↦ (sourceInterior_mem (T.cutoff_body G.cutoff support x hx d hr small hy)).1
  window := by
    rintro _ ⟨v,hv,rfl⟩
    exact (sourceInterior_mem (T.cutoff_body G.cutoff support x hx d hr small hv)).2

/-- Both indicator positions have their prescribed Gaussian germs at
every point of the native chart, including points outside the support.
They are the same fields used to select the finite cubature nodes. -/
theorem material_germs {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {K W : Set X}
    (T : GaussianSourceTube K W (sourceInterior site i)) (support : tsupport G.cutoff ⊆ W)
    (d : Pos) (x : X) (hx : x ∈ T.centerWindow) (θ : Ω) (ρ : ℝ) (hr : ρ ≠ 0)
    (small : |(d:ℝ)/ρ| ≤ T.cap) (v : X) (hv : v ∈ (site.chart i).target) :
    let B := G.material T support d x hx θ ρ hr small
    let m := G.mark θ (d,x)
    let c := m.chartAmplitude G.cutoff G.coordinate G.grade G.multi true
    (B.onManifold B.nativeReal ∘ ((site.chart i).symm : X → M)) =ᶠ[𝓝 v]
      GaussianPrimary.realPosition m.frequency (c false ρ) (c true ρ) x d ∧
    (B.onManifold B.nativeImag ∘ ((site.chart i).symm : X → M)) =ᶠ[𝓝 v]
      GaussianPrimary.imagPosition m.frequency (c false ρ) (c true ρ) x d := by
  intro B m c
  have ra : B.realShape = c false ρ := G.cut_amplitude θ (d,x) false ρ
  have ia : B.imagShape = c true ρ := G.cut_amplitude θ (d,x) true ρ
  have real := B.real_spec.2.2 v hv
  have imag := B.imag_spec.2.2 v hv
  refine ⟨real.trans ?_,imag.trans ?_⟩
  · unfold FixedGaussianMaterial.nativeReal
    rw [ra,ia]
    exact Filter.EventuallyEq.rfl
  · unfold FixedGaussianMaterial.nativeImag
    rw [ra,ia]
    exact Filter.EventuallyEq.rfl

end CenteredGaussianMenu

/-- An inverse radius may be nonsmooth at zero. One physical upper
width controls all angular marks and all centers in the open buffer.
The test window is fixed before that width is obtained. -/
structure GaussianSourcePlan (G : CenteredGaussianMenu Ω n) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι»)
    (K W : Set X) (ρ : ℝ → ℝ) where
  tube : GaussianSourceTube K (tsupport G.cutoff ∪ W) (CenteredGaussianMenu.sourceInterior site i)
  cap : ℝ
  positive : 0 < cap
  cutoffScale : ∀ d ∈ Ioc 0 cap, ρ d ≠ 0 ∧ |d/ρ d| ≤ tube.cap
  observeScale : cap ≤ tube.cap

theorem exists_gaussianSourcePlan (G : CenteredGaussianMenu Ω n) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι»)
    (K W : Set X) (hk : IsCompact K) (hw : IsCompact W)
    (inside : K ⊆ CenteredGaussianMenu.sourceInterior site i)
    (ρ : ℝ → ℝ) (nonzero : ∀ᶠ d in 𝓝[>] (0:ℝ), ρ d ≠ 0)
    (shrink : Tendsto (fun d ↦ d/ρ d) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Nonempty (GaussianSourcePlan G site i K W ρ) := by
  obtain ⟨T⟩ := exists_gaussianSourceTube K (tsupport G.cutoff ∪ W) _
    hk (G.compactCutoff.union hw) isOpen_interior inside
  obtain ⟨η,hη,small⟩ := exists_gaussian_radius_width T.cap T.positive shrink nonzero
  exact ⟨⟨T,min η T.cap,lt_min hη T.positive,fun _ hd ↦
    small _ ⟨hd.1,hd.2.trans (min_le_left _ _)⟩,min_le_right _ _⟩⟩

namespace GaussianSourcePlan

variable {G : CenteredGaussianMenu Ω n} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {K W : Set (E n)} {ρ : ℝ → ℝ}
  (P : GaussianSourcePlan G site i K W ρ)

def selected (d : ℝ) (hd : d ∈ Ioc 0 P.cap) (x : X) (hx : x ∈ P.tube.centerWindow) (θ : Ω) :
    FixedGaussianMaterial site :=
  G.material P.tube subset_union_left ⟨d,hd.1⟩ x hx θ (ρ d)
    (P.cutoffScale d hd).1 (P.cutoffScale d hd).2

theorem observed {x : X} (hx : x ∈ P.tube.centerWindow) {y : X} (hy : y ∈ W)
    {d : ℝ} (hd : d ∈ Ioc 0 P.cap) : x+d • y ∈ (site.chart i).target := by
  have small : |d| ≤ P.tube.cap := by rw [abs_of_pos hd.1]; exact hd.2.trans P.observeScale
  exact (CenteredGaussianMenu.sourceInterior_mem (P.tube.flight d small x hx y (Or.inr hy))).1

theorem observed_eventually {x : X} (hx : x ∈ P.tube.centerWindow) (y : X) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), x+d • y ∈ (site.chart i).target := by
  have here := (CenteredGaussianMenu.sourceInterior_mem (P.tube.inside hx)).1
  have c : Continuous (fun d : ℝ ↦ x+d • y) := continuous_const.add (continuous_id.smul continuous_const)
  have hit : x+(0:ℝ) • y ∈ (site.chart i).target := by simpa using here
  exact nhdsWithin_le_nhds (c.continuousAt.preimage_mem_nhds ((site.chart i).open_target.mem_nhds hit))

theorem placed_widths : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioc 0 P.cap := by
  filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ)),
    (eventually_lt_nhds P.positive).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with d hd h
  exact ⟨hd,h.le⟩

/-- The globally defined angular positions used by the source. The
irrelevant widths and centers have the zero global field, so global
regularity of each positive-width position needs no continuation of
the chart through its boundary. -/
def family (d : ℝ) (x : X) : GlobalSamplingPrimary Ω n M :=
  if h : d ∈ Ioc 0 P.cap ∧ x ∈ P.tube.centerWindow then
    FixedGaussianMaterial.family (P.selected d h.1 x h.2)
  else
    { realPosition := fun _ _ ↦ 0
      imagPosition := fun _ _ ↦ 0
      realSmooth := fun _ ↦ contMDiff_const
      imagSmooth := fun _ ↦ contMDiff_const }

theorem family_at (d : ℝ) (hd : d ∈ Ioc 0 P.cap) (x : X) (hx : x ∈ P.tube.centerWindow) :
    P.family d x = FixedGaussianMaterial.family (P.selected d hd x hx) := dif_pos ⟨hd,hx⟩

theorem family_endpoint (d : ℝ) (hd : d ∈ Ioc 0 P.cap) (x : X) (hx : x ∈ P.tube.centerWindow) :
    P.family d x = fixedGaussianPrimary (fun θ ↦ fixedGaussianEndpointSite (P.selected d hd x hx θ)) :=
  (P.family_at d hd x hx).trans (fixedGaussian_sourceFamily_eq _).symm

/-- This is a simultaneous assertion on every direction of the
original angular space, on an early common window of test offsets. -/
theorem family_chart_germs {d : ℝ} (hd : d ∈ Ioc 0 P.cap) {x : X} (hx : x ∈ P.tube.centerWindow)
    (θ : Ω) {v : X} (hv : v ∈ (site.chart i).target) :
    let m := G.mark θ (d,x)
    let c := m.chartAmplitude G.cutoff G.coordinate G.grade G.multi true
    (((P.family d x).realPosition θ) ∘ ((site.chart i).symm : X → M)) =ᶠ[𝓝 v]
      GaussianPrimary.realPosition m.frequency (c false (ρ d)) (c true (ρ d)) x d ∧
    (((P.family d x).imagPosition θ) ∘ ((site.chart i).symm : X → M)) =ᶠ[𝓝 v]
      GaussianPrimary.imagPosition m.frequency (c false (ρ d)) (c true (ρ d)) x d := by
  rw [P.family_at d hd x hx]
  exact G.material_germs P.tube subset_union_left ⟨d,hd.1⟩ x hx θ (ρ d)
    (P.cutoffScale d hd).1 (P.cutoffScale d hd).2 v hv

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {k : ℕ}
  [MeasurableSpace Ω] {σ : ℝ} {F : M → E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω}

local notation "Cov" => StrongDual ℝ S

/-- Native point values on the actual chart body and zeros on its
physical complement determine the previously selected pair at this
width, including its germ beyond the boundary of the body. -/
theorem original_family_of_values (L : MaterialPrimarySource A) {d : ℝ} (hd : d ∈ Ioc 0 P.cap)
    {x : X} (hx : x ∈ P.tube.centerWindow)
    (native : ∀ θ, let B := P.selected d hd x hx θ
      ∀ v ∈ B.body, L.realPosition d x θ (B.chart.symm v) = B.nativeReal v ∧
        L.imagPosition d x θ (B.chart.symm v) = B.nativeImag v)
    (off : ∀ θ, let B := P.selected d hd x hx θ
      ∀ w ∉ B.chart.symm '' B.body, L.realPosition d x θ w = 0 ∧ L.imagPosition d x θ w = 0) :
    GlobalSamplingPrimary.ofMaterialSource L hd.1 (fun _ : Ω ↦ x) id = P.family d x := by
  rw [P.family_at d hd x hx]
  exact FixedGaussianMaterial.family_eq_of_chart_values _ _ native off

theorem original_growing_placement (L : MaterialPrimarySource A) {d : ℝ} (hd : d ∈ Ioc 0 P.cap)
    {x : X} (hx : x ∈ P.tube.centerWindow) (y : X) (θ : Ω)
    (hit : x+d • y ∈ (site.chart i).target)
    (positions : GlobalSamplingPrimary.ofMaterialSource L hd.1 (fun _ : Ω ↦ x) id = P.family d x)
    (observation : L.observation d x y = x+d • y) (scalar : L.scalar d x y θ = (G.mark θ (d,x)).weight) :
    GrowingGaussianPlacement L (G.mark θ (d,x)) G.cutoff G.coordinate G.grade G.multi d (ρ d) x y θ := by
  have r := congrArg (fun f : GlobalSamplingPrimary Ω n M ↦ f.realPosition θ) positions
  have b := congrArg (fun f : GlobalSamplingPrimary Ω n M ↦ f.imagPosition θ) positions
  change L.realPosition d x θ = _ at r
  change L.imagPosition d x θ = _ at b
  obtain ⟨rg,ig⟩ := P.family_chart_germs hd hx θ hit
  exact ⟨rfl,hit,observation,scalar,by rw [r]; exact rg,by rw [b]; exact ig⟩

/-- The whole center/offset/law interface of BufferedGaussianMaterial.
One may establish the raw point values by reflexivity when the source
was built from the selected indicator positions. For the original
abstract source, the two primitive fields must actually have these
values. Every width germ and every angular-a.e. statement is derived. -/
def original_buffered (L : MaterialPrimarySource A) (center : L.center ∈ K)
    (vanish : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 0))
    (native : ∀ d (hd : d ∈ Ioc 0 P.cap) x (hx : x ∈ P.tube.centerWindow) θ,
      let B := P.selected d hd x hx θ
      ∀ v ∈ B.body, L.realPosition d x θ (B.chart.symm v) = B.nativeReal v ∧
        L.imagPosition d x θ (B.chart.symm v) = B.nativeImag v)
    (off : ∀ d (hd : d ∈ Ioc 0 P.cap) x (hx : x ∈ P.tube.centerWindow) θ,
      let B := P.selected d hd x hx θ
      ∀ w ∉ B.chart.symm '' B.body, L.realPosition d x θ w = 0 ∧ L.imagPosition d x θ w = 0)
    (observation : ∀ d ∈ Ioc 0 P.cap, ∀ x ∈ P.tube.centerWindow, ∀ y, L.observation d x y = x+d • y)
    (scalar : ∀ d ∈ Ioc 0 P.cap, ∀ x ∈ P.tube.centerWindow, ∀ y θ, L.scalar d x y θ = (G.mark θ (d,x)).weight) :
    BufferedGaussianMaterial L := by
  apply BufferedGaussianMaterial.ofVanishingRadius L G.size G.coordinate G.grade G.multi
    G.cutoff G.regularCutoff G.plateau (fun _ θ ↦ G.mark θ) (fun _ θ ↦ G.mark_smooth θ)
    (fun _ _ p ↦ ρ p.1) P.tube.centerWindow P.tube.openCenters (P.tube.centers center)
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) _ _)
  · intro x hx y
    exact ae_of_all _ fun _ ↦ vanish
  · intro x hx y
    apply ae_of_all
    intro θ
    filter_upwards [P.placed_widths,P.observed_eventually hx y] with d hd hit
    exact P.original_growing_placement L hd hx y θ hit
      (P.original_family_of_values L hd hx (native d hd x hx) (off d hd x hx))
      (observation d hd x hx y) (scalar d hd x hx y θ)

/-- Actual corrected nodes of any fixed positive moment rule, all at the
same admissible width and on the same compact physical observation.
The rule weight appears once, from the two square-root-weighted fields;
the separate material scalar stays attached to the original mark. -/
theorem selected_node_hermitian {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] {μ : Measure Ω} {φ : Ω → Z} {N : ℕ}
    (R : PositiveMomentRule μ φ N) {d : ℝ} (hd : d ∈ Ioc 0 P.cap)
    {x : X} (hx : x ∈ P.tube.centerWindow) {y : X} (hy : y ∈ W) (j : Fin N) (u v : X) :
    let m := G.mark (R.node j) (d,x)
    m.weight * (R.positions (P.family d x)).chartMean (site.chart i) j (x+d • y) u v =
      R.weight j * m.cutSlot G.cutoff G.coordinate G.grade G.multi (ρ d) y u v := by
  intro m
  let material := fun θ ↦ fixedGaussianEndpointSite (P.selected d hd x hx θ)
  let S := material (R.node j)
  let c := m.chartAmplitude G.cutoff G.coordinate G.grade G.multi true
  have real : S.realProfile = c false (ρ d) := G.cut_amplitude (R.node j) (d,x) false (ρ d)
  have imag : S.imagProfile = c true (ρ d) := G.cut_amplitude (R.node j) (d,x) true (ρ d)
  have fee := correctedGaussian_hermitian R material j y u v (P.observed hx hy hd)
  change (R.positions (fixedGaussianPrimary material)).chartMean (site.chart i) j (x+d • y) u v =
    R.weight j * kernel m.frequency S.realProfile S.imagProfile d y u v at fee
  rw [real,imag] at fee
  rw [P.family_endpoint d hd x hx,fee]
  exact mul_left_comm m.weight (R.weight j) (kernel m.frequency (c false (ρ d)) (c true (ρ d)) d y u v)

end GaussianSourcePlan

namespace CenteredGaussianMenu

variable (G : CenteredGaussianMenu Ω n)

/-- The same two slow shapes at radius zero. This removes the cutoff
from the pointwise limit while retaining the full Gaussian damping and
chirp. -/
theorem zero_cut_amplitude (θ : Ω) (p : ℝ × X) (imag : Bool) :
    (G.mark θ p).chartAmplitude G.cutoff G.coordinate G.grade G.multi true imag 0 =
      G.amplitude θ p imag := by
  rw [← G.cut_amplitude]
  funext y
  simp only [zero_smul,G.plateau 0 (by simp),one_smul]

private theorem kernel_germ (ξ : X →L[ℝ] ℝ) {a b f g : X → V} (d : ℝ) (y u v : X)
    (ha : a =ᶠ[𝓝 y] f) (hb : b =ᶠ[𝓝 y] g) :
    kernel ξ a b d y u v = kernel ξ f g d y u v := by
  simp only [kernel,realRow,imagRow,envelopeRow,ha.eq_of_nhds,hb.eq_of_nhds,
    ha.fderiv_eq (𝕜 := ℝ),hb.fderiv_eq (𝕜 := ℝ)]

private theorem plateau_amplitude (θ : Ω) (p : ℝ × X) {r : ℝ} {y : X}
    (inside : ‖r • y‖ < 1) (im : Bool) :
    (G.mark θ p).chartAmplitude G.cutoff G.coordinate G.grade G.multi true im r =ᶠ[𝓝 y]
      (G.mark θ p).chartAmplitude G.cutoff G.coordinate G.grade G.multi true im 0 := by
  rw [← G.cut_amplitude, G.zero_cut_amplitude]
  have small : ∀ᶠ z in 𝓝 y, ‖r • z‖ < 1 :=
    (show Continuous (fun z : X ↦ ‖r • z‖) by fun_prop).continuousAt.eventually_lt continuousAt_const inside
  filter_upwards [small] with z good
  simp only [G.plateau _ good, one_smul]

private theorem mark_slot (θ : Ω) (p : ℝ × X) (r : ℝ) (y u v : X) :
    (G.mark θ p).cutSlot G.cutoff G.coordinate G.grade G.multi r y u v =
      (G.mark θ p).weight * kernel (G.mark θ p).frequency
        ((G.mark θ p).chartAmplitude G.cutoff G.coordinate G.grade G.multi true false r)
        ((G.mark θ p).chartAmplitude G.cutoff G.coordinate G.grade G.multi true true r)
        p.1 y u v := rfl

theorem plateau_slot {θ : Ω} {p : ℝ × X} {r : ℝ} {y : X} (inside : ‖r • y‖ < 1) (u v : X) :
    (G.mark θ p).cutSlot G.cutoff G.coordinate G.grade G.multi r y u v =
      (G.mark θ p).cutSlot G.cutoff G.coordinate G.grade G.multi 0 y u v := by
  rw [G.mark_slot, G.mark_slot, kernel_germ (G.mark θ p).frequency p.1 y u v
    (G.plateau_amplitude θ p inside false) (G.plateau_amplitude θ p inside true)]

/-- At zero width the envelope-derivative terms vanish in both physical
rows. The scalar is the sum of the squared norms of the two complex
quadratures, with the factor one half. -/
theorem zero_slot (x y u v : X) (θ : Ω) :
    (G.mark θ (0,x)).cutSlot G.cutoff G.coordinate G.grade G.multi 0 y u v =
      (1/2 : ℝ) * ((G.mark θ (0,x)).weight * Real.exp (-‖y‖^2) *
        (‖G.amplitude θ (0,x) false y‖^2 + ‖G.amplitude θ (0,x) true y‖^2)) *
        ((G.mark θ (0,x)).frequency u * (G.mark θ (0,x)).frequency v) := by
  unfold PolynomialMark.cutSlot
  rw [G.zero_cut_amplitude,G.zero_cut_amplitude]
  change _ * kernel _ _ _ 0 y u v = _
  simp only [kernel,realRow,imagRow,zero_smul,zero_sub,zero_add,inner_neg_left,inner_neg_right,
    neg_neg,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

end CenteredGaussianMenu

section BuildSource

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace Ω] {k : ℕ} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ} {F : M → E (criticalDim n)}
  {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω}
local notation "Cov" => StrongDual ℝ S
variable {G : CenteredGaussianMenu Ω n} {K W : Set (E n)} {ρ : ℝ → ℝ}
  (P : GaussianSourcePlan G site i K W ρ)

/-- Only the measure, menu, scalar profile and its normalization are
provided. Source positions, tensor representatives, germs, and all
leading and higher tensor coefficients will be constructed. -/
structure GaussianSourceMeasure {e : OpenPartialHomeomorph M (E n)}
    {«D» : NormalMeanChart S k F e σ} (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω) where
  center : X
  assign : X → Option ((z : «D».domain) × (b : Fin (A z).count) × Fin ((A z).menu b).count)
  jacobian : X → ℝ
  measure : Measure X
  transport : Cov ≃L[ℝ] Cov
  profile : X → X → Ω → ℝ
  mass : ∀ x (z : «D».domain) (b : Fin (A z).count) (l : Fin ((A z).menu b).count),
    assign x = some ⟨z,b,l⟩ → ∀ θ, jacobian x * (∫ y, profile x y θ ∂measure) = 1
  integrableProfile : ∀ x (z : «D».domain) (b : Fin (A z).count) (l : Fin ((A z).menu b).count),
    assign x = some ⟨z,b,l⟩ → Integrable (fun p : X × Ω ↦
      profile x p.1 p.2 • «D».primaryIntegrand z.1 (((A z).menu b).mark l p.2))
        (measure.prod (((A z).menu b).law l))
  sigmaNative : SFinite measure
  sigmaAngular : ∀ z b l, SFinite (((A z).menu b).law l)

/-- Preserving the original measure data is literal also when the input
was previously stored in a general physical source. Extracting these
fields makes no change of coordinates or angular reweighting. -/
def MaterialPrimarySource.gaussianMeasure (L : MaterialPrimarySource A) : GaussianSourceMeasure A :=
  ⟨L.center,L.site,L.centerJacobian,L.nativeMeasure,L.transport,L.profile,L.profileMass,
    L.productIntegrable,L.sigmaNative,L.sigmaAngular⟩

namespace GaussianSourcePlan

/-- A smooth, complete stress-fiber extension of the explicitly placed
pair, expressed in the observation coordinates before inverse source
transport. All normalized profiles outside the chart are handled later
by the zero source scalar. -/
def extended (y : X) (θ : Ω) (p : ℝ × X) : Cov :=
  «D».ofNativeSlots (fun j ↦ (G.mark θ p).cutSlot G.cutoff G.coordinate G.grade G.multi 0 y
    (nativeSlotBasis n j.1) (nativeSlotBasis n j.2))

theorem extended_smooth (y : X) (θ : Ω) :
    ContDiff ℝ ∞ (extended («D» := «D») (G := G) y θ) := by
  apply «D».ofNativeSlots.contDiff.comp
  apply contDiff_pi.mpr
  intro j
  exact (PolynomialMark.cutSlot_joint (G.mark θ) (G.mark_smooth θ) G.cutoff G.regularCutoff
    G.coordinate G.grade G.multi (fun _ ↦ 0) contDiff_const (nativeSlotBasis n j.1) (nativeSlotBasis n j.2)).comp
      (contDiff_id.prodMk contDiff_const)

private theorem chart_reading (R I : M → V) (hr : ContMDiff IM IV ∞ R) (hi : ContMDiff IM IV ∞ I)
    (z u v : X) (hit : z ∈ (site.chart i).target) :
    «D».readGlobalMeanTensor (physicalHermitianMeanTensor R I) z
      («D».stress.symm (symmetricSquareProduct X u v)) =
      (1/2:ℝ)*(inner ℝ (fderiv ℝ (R ∘ ((site.chart i).symm : X → M)) z u)
        (fderiv ℝ (R ∘ ((site.chart i).symm : X → M)) z v) +
          inner ℝ (fderiv ℝ (I ∘ ((site.chart i).symm : X → M)) z u)
            (fderiv ℝ (I ∘ ((site.chart i).symm : X → M)) z v)) := by
  have hc := nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  rw [«D».readGlobalMeanTensor_slot]
  simp only [fderiv_chart_repr_apply R _ hc hit (hr.contMDiffAt.mdifferentiableAt (by simp)),
    fderiv_chart_repr_apply I _ hc hit (hi.contMDiffAt.mdifferentiableAt (by simp))] <;> rfl

private theorem placed_profile_smooth (θ : Ω) (p : ℝ × X) (r : ℝ) (b : Bool) :
    ContDiff ℝ ∞ ((G.mark θ p).chartAmplitude G.cutoff G.coordinate G.grade G.multi true b r) := by
  rw [← G.cut_amplitude]
  have lin : ContDiff ℝ ∞ (fun y : X ↦ r • y) := by fun_prop
  exact (G.regularCutoff.comp lin).smul (G.amplitude_regular θ p b)

theorem actual_slot {d : ℝ} (hd : d ∈ Ioc 0 P.cap) {x : X} (hx : x ∈ P.tube.centerWindow)
    (y u v : X) (θ : Ω) (hit : x+d • y ∈ (site.chart i).target) :
    let H := P.family d x
    (G.mark θ (d,x)).weight * «D».readGlobalMeanTensor
      (physicalHermitianMeanTensor (H.realPosition θ) (H.imagPosition θ)) (x+d • y)
        («D».stress.symm (symmetricSquareProduct X u v)) =
      (G.mark θ (d,x)).cutSlot G.cutoff G.coordinate G.grade G.multi (ρ d) y u v := by
  intro H
  rw [G.mark_slot, chart_reading (H.realPosition θ) (H.imagPosition θ)
    (H.realSmooth θ) (H.imagSmooth θ) (x+d • y) u v hit]
  obtain ⟨r,b⟩ := P.family_chart_germs hd hx θ hit
  rw [r.fderiv_eq (𝕜 := ℝ), b.fderiv_eq (𝕜 := ℝ)]
  rw [GaussianPrimary.actual_hermitian (G.mark θ (d,x)).frequency _ _ hd.1.ne' x y u v
    ((placed_profile_smooth (G := G) θ (d,x) (ρ d) false).differentiable (by simp) y)
    ((placed_profile_smooth (G := G) θ (d,x) (ρ d) true).differentiable (by simp) y)]

/-- For each fixed offset the entire physical tensor has the same
positive-width germ as the jointly smooth Gaussian extension. No
physical germ occurs among the inputs of this theorem. -/
theorem actual_cov_germ (vanish : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 0)) {x : X}
    (hx : x ∈ P.tube.centerWindow) (y : X) (θ : Ω) :
    (fun d ↦
      let H := P.family d x
      (G.mark θ (d,x)).weight • «D».readGlobalMeanTensor
        (physicalHermitianMeanTensor (H.realPosition θ) (H.imagPosition θ)) (x+d • y)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun d ↦ extended («D» := «D») (G := G) y θ (d,x)) := by
  have lim : Tendsto (fun d ↦ ‖ρ d • y‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_smul,norm_zero] using (vanish.smul (tendsto_const_nhds (x := y))).norm
  filter_upwards [P.placed_widths,P.observed_eventually hx y,lim.eventually_lt_const zero_lt_one] with d hd hit inside
  let H := P.family d x
  let t := (G.mark θ (d,x)).weight • «D».readGlobalMeanTensor
    (physicalHermitianMeanTensor (H.realPosition θ) (H.imagPosition θ)) (x+d • y)
  have slots : «D».nativeSlotMap t = (fun j ↦ (G.mark θ (d,x)).cutSlot G.cutoff G.coordinate G.grade G.multi 0 y
      (nativeSlotBasis n j.1) (nativeSlotBasis n j.2)) := by
    funext j
    exact (P.actual_slot («D» := «D») hd hx y (nativeSlotBasis n j.1) (nativeSlotBasis n j.2) θ hit).trans
      (G.plateau_slot inside _ _)
  change t = «D».ofNativeSlots _
  rw [← slots,«D».ofNativeSlots_read]

end GaussianSourcePlan

/-- At an active native center the two leading slow amplitudes have
one material polarization and their scalar Gaussian mass is normalized
against the original profile. These are data on the frequency and
amplitudes, before the Gram tensor is formed. -/
structure GaussianSourcePolarization (P : GaussianSourcePlan G site i K W ρ)
    (B : GaussianSourceMeasure A) : Prop where
  active : ∀ x z b l, B.assign x = some ⟨z,b,l⟩ → x ∈ P.tube.centerWindow
  direction : ∀ x z b l, B.assign x = some ⟨z,b,l⟩ → ∀ θ,
    (G.mark θ (0,x)).frequency = (((A z).menu b).mark l θ).direction
  shapes : ∀ x z b l, B.assign x = some ⟨z,b,l⟩ → ∀ y θ,
    let m := ((A z).menu b).mark l θ
    ∃ a b : ℝ,
      G.amplitude θ (0,x) false y = a • «D».primaryVector z.1 m ∧
      G.amplitude θ (0,x) true y = b • «D».primaryVector z.1 m ∧
      (G.mark θ (0,x)).weight * Real.exp (-‖y‖^2) * (a^2+b^2) = B.profile x y θ * m.mass

namespace GaussianSourcePlan

variable (B : GaussianSourceMeasure A) (Q : GaussianSourcePolarization P B)

include Q in
/-- The limiting full tensor is produced by two independent slots. The
norm includes the actual normal frame already present in primaryVector. -/
theorem leading_at (x : X) (z : «D».domain) (b : Fin (A z).count) (l : Fin ((A z).menu b).count)
    (active : B.assign x = some ⟨z,b,l⟩) (y : X) (θ : Ω) :
    extended («D» := «D») (G := G) y θ (0,x) =
      B.profile x y θ • «D».primaryIntegrand z.1 (((A z).menu b).mark l θ) := by
  let m := ((A z).menu b).mark l θ
  let v := «D».primaryVector z.1 m
  let H := B.profile x y θ • «D».primaryIntegrand z.1 m
  obtain ⟨a,c,re,im,normalized⟩ := Q.shapes x z b l active y θ
  have energy : (G.mark θ (0,x)).weight * Real.exp (-‖y‖^2) *
      (‖G.amplitude θ (0,x) false y‖^2 + ‖G.amplitude θ (0,x) true y‖^2) =
        B.profile x y θ * m.mass * ‖v‖^2 := by
    rw [re,im,← normalized]
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,v]
    ring
  have eq : (fun j : Fin n × Fin n ↦ (G.mark θ (0,x)).cutSlot G.cutoff G.coordinate G.grade G.multi 0 y
      (nativeSlotBasis n j.1) (nativeSlotBasis n j.2)) = «D».nativeSlotMap H := by
    funext j
    let u := nativeSlotBasis n j.1
    let w := nativeSlotBasis n j.2
    change (G.mark θ (0,x)).cutSlot G.cutoff G.coordinate G.grade G.multi 0 y u w =
      B.profile x y θ * «D».primaryIntegrand z.1 m («D».stress.symm (symmetricSquareProduct X u w))
    rw [G.zero_slot,energy,Q.direction x z b l active θ,«D».primaryIntegrand_slot]
    dsimp only [v,m]
    ring
  change «D».ofNativeSlots _ = H
  rw [eq,«D».ofNativeSlots_read]

/-- Agreement in the physical stress fiber. Independent real and imaginary
ground polarizations only have to produce the correct Hermitian tensor.
The producer evaluates the two actual native velocity slots. -/
structure EnergyAgreement (P : GaussianSourcePlan G site i K W ρ) (B : GaussianSourceMeasure A) : Prop where
  active : ∀ x z b l, B.assign x = some ⟨z,b,l⟩ → x ∈ P.tube.centerWindow
  leading : ∀ x z b l, B.assign x = some ⟨z,b,l⟩ → ∀ y θ,
    extended («D» := «D») (G := G) y θ (0,x) =
      B.profile x y θ • «D».primaryIntegrand z.1 (((A z).menu b).mark l θ)

/-- Legacy collinear amplitudes still construct the same two global
fields and all the same data. -/
def energyOfPolarization : EnergyAgreement P B :=
  ⟨Q.active,P.leading_at B Q⟩

instance : Coe (GaussianSourcePolarization P B) (EnergyAgreement P B) :=
  ⟨P.energyOfPolarization B⟩

/-- Construct all fields of MaterialPrimarySource with the same chosen
site, native measure, Jacobian, transport, and angular menu. Both global
positions are literally the selected indicator family. Outside the
source center window its scalar is zero. -/
def materialFromEnergy (E : EnergyAgreement P B) (order : ℕ) (vanish : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 0)) : MaterialPrimarySource A where
  center := B.center
  site := B.assign
  centerJacobian := B.jacobian
  nativeMeasure := B.measure
  observation d x y := x+d • y
  scalar d x _ θ := if x ∈ P.tube.centerWindow then (G.mark θ (d,x)).weight else 0
  realPosition d x := (P.family d x).realPosition
  imagPosition d x := (P.family d x).imagPosition
  realSmooth d _ x := (P.family d x).realSmooth
  imagSmooth d _ x := (P.family d x).imagSmooth
  order := order
  resolved x y θ d := if x ∈ P.tube.centerWindow then
    B.transport.symm (extended («D» := «D») (G := G) y θ (d,x)) else 0
  regular x y θ := by
    by_cases hx : x ∈ P.tube.centerWindow
    · simp only [if_pos hx]
      exact ((B.transport.symm.toContinuousLinearMap.contDiff.comp
        ((extended_smooth («D» := «D») (G := G) y θ).comp (contDiff_id.prodMk contDiff_const))).contDiffAt).of_le (by simp)
    · simp only [if_neg hx]
      exact contDiffAt_const
  transport := B.transport
  physical x y θ := by
    by_cases hx : x ∈ P.tube.centerWindow
    · simp only [if_pos hx]
      filter_upwards [P.actual_cov_germ («D» := «D») vanish hx y θ] with d eq
      exact congrArg B.transport.symm eq.symm
    · simp only [if_neg hx,zero_smul,map_zero] <;> exact Filter.EventuallyEq.rfl
  profile := B.profile
  leading x z b l chosen y θ := by
    have hx := E.active x z b l chosen
    simp only [if_pos hx]
    have smooth : ContDiff ℝ ∞ (fun d : ℝ ↦ extended («D» := «D») (G := G) y θ (d,x)) :=
      (extended_smooth («D» := «D») (G := G) y θ).comp (contDiff_id.prodMk contDiff_const)
    have lim := (smooth.continuous.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    rw [← E.leading x z b l chosen y θ]
    exact lim.congr' (P.actual_cov_germ («D» := «D») vanish hx y θ).symm
  profileMass := B.mass
  productIntegrable := B.integrableProfile
  sigmaNative := B.sigmaNative
  sigmaAngular := B.sigmaAngular

/-- Compatibility entry for callers possessing a single real ground line. -/
def materialSource (order : ℕ) (vanish : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 0)) : MaterialPrimarySource A :=
  P.materialFromEnergy B (P.energyOfPolarization B Q) order vanish

/-- All placement hypotheses disappear for this actual source. In
particular its center law needs no extra regularity or null-set lookup
in order to identify the positive-width germs. -/
def materialSource_buffered (order : ℕ) (vanish : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 0))
    (center : B.center ∈ K) : BufferedGaussianMaterial (P.materialSource B Q order vanish) := by
  let L := P.materialSource B Q order vanish
  apply BufferedGaussianMaterial.ofVanishingRadius L G.size G.coordinate G.grade G.multi
    G.cutoff G.regularCutoff G.plateau (fun _ θ ↦ G.mark θ) (fun _ θ ↦ G.mark_smooth θ) (fun _ _ p ↦ ρ p.1)
    P.tube.centerWindow P.tube.openCenters (P.tube.centers center)
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) _ _)
  · intro x hx y
    exact ae_of_all _ fun _ ↦ vanish
  · intro x hx y
    apply ae_of_all
    intro θ
    filter_upwards [P.placed_widths,P.observed_eventually hx y] with d hd hit
    obtain ⟨r,b⟩ := P.family_chart_germs hd hx θ hit
    exact ⟨rfl,hit,rfl,if_pos hx,r,b⟩

/-- For an active center and a compact test window the original chart
observation, the two actual germs, and the native Gaussian comparison
hold for every positive width in the same preselected interval. The
statement is simultaneous in the complete angular law. -/
theorem materialSource_uniform (order : ℕ) (vanish : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∀ d ∈ Ioc 0 P.cap, ∀ x ∈ P.tube.centerWindow, ∀ y ∈ W, ∀ θ,
      GrowingGaussianPlacement (P.materialSource B Q order vanish) (G.mark θ (d,x)) G.cutoff
        G.coordinate G.grade G.multi d (ρ d) x y θ := by
  intro d hd x hx y hy θ
  have hit := P.observed hx hy hd
  obtain ⟨r,b⟩ := P.family_chart_germs hd hx θ hit
  exact ⟨rfl,hit,rfl,if_pos hx,r,b⟩

/-- Pulling back an existing measure record preserves its original
center-dependent angular law, signed intensity, Jacobian, and outer
spatial measure. Identification of pre-existing *positions* is the
separate point-value statement original_family_of_values. -/
theorem materialSource_originalMeasures (L : MaterialPrimarySource A)
    (pol : GaussianSourcePolarization P L.gaussianMeasure)
    (order : ℕ) (vanish : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 0)) :
    let T := P.materialSource L.gaussianMeasure pol order vanish
    T.siteLaw = L.siteLaw ∧ T.siteIntensity = L.siteIntensity ∧ T.centerJacobian = L.centerJacobian ∧
      T.nativeMeasure = L.nativeMeasure ∧ T.transport = L.transport ∧ T.site = L.site :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end GaussianSourcePlan
end BuildSource
end Material
end CriticalEmbedding.Endpoint
end
