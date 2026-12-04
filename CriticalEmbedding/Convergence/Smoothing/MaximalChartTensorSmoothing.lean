module

public import CriticalEmbedding.Convergence.Smoothing.ChartTensorFrames

/-! Actual smoothing of a covariant two-tensor with any prescribed finite
smooth chart cover. Source localization, output reconstruction, and both
tangent-slot transformations use the very same supplied charts. -/

@[expose] public section
noncomputable section
open Function Set MeasureTheory Manifold IsManifold Bundle Filter
open scoped ContDiff Topology Convolution BigOperators

namespace CriticalEmbedding.Convergence.Smoothing

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Equality of all coordinate components recovers the actual tensor in
the fiber over the inverse-chart point. -/
theorem maximalTensorCoordinates_injective {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {z : E} (hz : z ∈ e.target)
    (S D : (x : M) → TangentForm E x)
    (h : maximalTensorCoordinates e S z = maximalTensorCoordinates e D z) :
    S (e.symm z) = D (e.symm z) := by
  have hsurj : Surjective (backwardChartFrame e z) := by
    have h' := (maximalChart_mdifferentiable he).symm.mfderiv_surjective hz
    exact h'.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.surjective
  ext v w
  obtain ⟨a, rfl⟩ := hsurj v
  obtain ⟨b, rfl⟩ := hsurj w
  exact congrArg (fun B : ChartForm E => B a b) h

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem maximalTensorReconstruct_coordinates_self {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (D : (x : M) → TangentForm E x) {x : M}
    (hx : x ∈ e.source) : maximalTensorReconstruct e (maximalTensorCoordinates e D) x = D x := by
  have h := maximalTensorCoordinates_injective he (e.map_source hx)
    (maximalTensorReconstruct e (maximalTensorCoordinates e D)) D
    (maximalTensorCoordinates_reconstruct_self he (e.map_source hx) (maximalTensorCoordinates e D))
  exact (congrArg (fun q => maximalTensorReconstruct e (maximalTensorCoordinates e D) q = D q)
    (e.left_inv hx)).mp h

/-- Smoothness of the coefficient representative in the distinguished
chart about a point gives true bundle-valued smoothness there. -/
private theorem section_contMDiffAt_of_coordinates (S : (x : M) → TangentForm E x)
    (c : M) {x : M} (hx : x ∈ (chartAt E c).source)
    (hs : ContDiffAt ℝ ∞ (maximalTensorCoordinates (chartAt E c) S) (chartAt E c x)) :
    ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun q => TotalSpace.mk' (ChartForm E) q (S q)) x := by
  have hm : x ∈ (formTriv E c).baseSet := ⟨hx,hx,mem_univ _⟩
  apply ((formTriv E c).contMDiffAt_section_iff (IB := 𝓘(ℝ,E)) (s := S) hm).mpr
  have hlocal := hs.contMDiffAt.comp x
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) c) hx)
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [(chartAt E c).open_source.mem_nhds hx] with w hw
  rw [comp_apply, maximalTensorCoordinates_chartAt c ((chartAt E c).map_source hw), (chartAt E c).left_inv hw]
  rfl

private theorem isometry_comp_local {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F ≃ₗᵢ[ℝ] G) {f : E → F} {U : Set E} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (L ∘ f) U := L.contDiff.comp_contDiffOn hf

/-- Two varying linear arguments and smooth model coefficients give a
smooth pullback in a fixed model frame. -/
theorem chartForm_pullback_contDiffOn {U : Set E} {A : E → ChartForm E} {J : E → E →L[ℝ] E}
    (hA : ContDiffOn ℝ ∞ A U) (hJ : ContDiffOn ℝ ∞ J U) :
    ContDiffOn ℝ ∞ (fun z => (A z).bilinearComp (J z) (J z)) U := by
  let flip : ChartForm E ≃ₗᵢ[ℝ] ChartForm E := ContinuousLinearMap.flipₗᵢ ℝ E E ℝ
  let q : E → ChartForm E := fun z => (A z).comp (J z)
  have hq : ContDiffOn ℝ ∞ q U := hA.clm_comp hJ
  have hflip := isometry_comp_local (F := ChartForm E) (G := ChartForm E) flip hq
  exact isometry_comp_local (F := ChartForm E) (G := ChartForm E) flip (hflip.clm_comp hJ)

theorem maximalTensorReconstruct_contMDiffOn {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {B : E → ChartForm E} (hB : ContDiffOn ℝ ∞ B e.target) :
    ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun q => TotalSpace.mk' (ChartForm E) q (maximalTensorReconstruct e B q)) e.source := by
  intro x hx
  let d := chartAt E x
  have hdx : x ∈ d.source := mem_chart_source E x
  let U := d.target ∩ d.symm ⁻¹' e.source
  have hU : IsOpen U := d.isOpen_inter_preimage_symm e.open_source
  have hz : d x ∈ U := ⟨d.map_source hdx, by change d.symm (d x) ∈ e.source; rwa [d.left_inv hdx]⟩
  let T := (e : M → E) ∘ (d.symm : E → M)
  have hT : ContDiffOn ℝ ∞ T U := by
    intro w hw
    exact (((contMDiffAt_of_mem_maximalAtlas he hw.2).comp w
      (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) x) hw.1)).contDiffAt).contDiffWithinAt
  have hA : ContDiffOn ℝ ∞ (B ∘ T) U := hB.comp hT (fun _ hw => e.map_source hw.2)
  have hJ := (contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hT |>.2
  have hcoord : ContDiffOn ℝ ∞ (maximalTensorCoordinates d (maximalTensorReconstruct e B)) U :=
    (chartForm_pullback_contDiffOn hA hJ).congr (fun w hw => maximalTensorCoordinates_reconstruct he
      (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) x) hw.1 hw.2 B)
  exact (section_contMDiffAt_of_coordinates _ x hdx (hcoord.contDiffAt (hU.mem_nhds hz))).contMDiffWithinAt

/-- Outer localization of the genuine coefficient map in the supplied chart. -/
def maximalTensorInput (e : OpenPartialHomeomorph M E) (θ : E → ℝ) (D : (x : M) → TangentForm E x)
    (z : E) : ChartForm E := θ z • maximalTensorCoordinates e D z

private theorem localized_smooth {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {V : Set E} (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ V) :
    ContDiff ℝ ∞ (fun z => θ z • f z) := by
  apply contMDiff_iff_contDiff.mp
  apply contMDiff_of_tsupport
  intro z hz
  have hmem := hs (tsupport_smul_subset_left θ f hz)
  exact hθ.contMDiff.contMDiffAt.smul (((hf.contDiffAt (hV.mem_nhds hmem))).contMDiffAt)

omit [NormedSpace ℝ E] in
private theorem localized_compact {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → G) {θ : E → ℝ} (hθ : HasCompactSupport θ) : HasCompactSupport (fun z => θ z • f z) :=
  hθ.smul_right

theorem maximalTensorInput_contDiff {e : OpenPartialHomeomorph M E} (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ e.target)
    {D : (x : M) → TangentForm E x}
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (D x))) : ContDiff ℝ ∞ (maximalTensorInput e θ D) := by
  exact localized_smooth (G := ChartForm E) e.open_target (maximalTensorCoordinates_contDiffOn he hD) hθ hs

variable [MeasurableSpace E] [BorelSpace E]

/-- Actual Euclidean convolution of a localized coordinate representative. -/
def chartKernelIntegral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) (K : E → ℝ) (f : E → G) : E → G := K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f

private theorem chartKernelIntegral_contDiff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) {K : E → ℝ} (hK : LocallyIntegrable K μ) {f : E → G}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (chartKernelIntegral μ K f) :=
  modelConvolution_contDiff μ hK hc hf

/-- The integrand defining the coordinate convolution at its observation point. -/
def chartKernelIntegrand {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : E → ℝ) (f : E → G) (z y : E) : G := K y • f (z - y)

abbrev chartKernelIntegralExists {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) (K : E → ℝ) (f : E → G) (z : E) : Prop :=
  Integrable (chartKernelIntegrand K f z) μ

omit [NormedSpace ℝ E] in
private theorem chartKernelIntegrand_integrable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) {K : E → ℝ} (hK : LocallyIntegrable K μ) {f : E → G} (hc : HasCompactSupport f)
    (hf : Continuous f) (z : E) : Integrable (chartKernelIntegrand K f z) μ :=
  hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G) hK hf z

theorem maximalTensorInput_integrable (μ : Measure E) {K : E → ℝ} (hK : LocallyIntegrable K μ)
    {e : OpenPartialHomeomorph M E} (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hcompact : HasCompactSupport θ) (hs : tsupport θ ⊆ e.target)
    {D : (x : M) → TangentForm E x}
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (D x))) (z : E) :
    chartKernelIntegralExists μ K (maximalTensorInput e θ D) z :=
  chartKernelIntegrand_integrable (G := ChartForm E) μ hK
    (localized_compact (G := ChartForm E) (maximalTensorCoordinates e D) hcompact)
    (maximalTensorInput_contDiff he hθ hs hD).continuous z

/-- Reconstruct the actual coefficient convolution through the same supplied chart. -/
def maximalChartTensorTerm (μ : Measure E) (K : E → ℝ) (e : OpenPartialHomeomorph M E)
    (θ : E → ℝ) (D : (x : M) → TangentForm E x) (x : M) : TangentForm E x :=
  maximalTensorReconstruct e (chartKernelIntegral μ K (maximalTensorInput e θ D)) x

omit [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace E] in
theorem maximalChartTensorTerm_observed (μ : Measure E) (K : E → ℝ)
    {e d : OpenPartialHomeomorph M E} (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hd : d ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (θ : E → ℝ) (D : (x : M) → TangentForm E x)
    {z : E} (hz : z ∈ d.target) (hsource : d.symm z ∈ e.source) :
    maximalTensorCoordinates d (maximalChartTensorTerm μ K e θ D) z =
      (chartKernelIntegral μ K (maximalTensorInput e θ D) (e (d.symm z))).bilinearComp
        (fderiv ℝ ((e : M → E) ∘ (d.symm : E → M)) z) (fderiv ℝ ((e : M → E) ∘ (d.symm : E → M)) z) :=
  maximalTensorCoordinates_reconstruct he hd hz hsource _

def maximalChartTensorSmoothing [Fintype ι] (μ : Measure E) (K : E → ℝ)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (e : ι → OpenPartialHomeomorph M E)
    (θ : ι → E → ℝ) (D : (x : M) → TangentForm E x) (x : M) : TangentForm E x :=
  ∑ i, part i x • maximalChartTensorTerm μ K (e i) (θ i) D x

private theorem maximalTensorConvolution_contDiff (μ : Measure E) {K : E → ℝ} (hK : LocallyIntegrable K μ)
    {e : OpenPartialHomeomorph M E} (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hcompact : HasCompactSupport θ) (hs : tsupport θ ⊆ e.target)
    {D : (x : M) → TangentForm E x}
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (D x))) :
    ContDiff ℝ ∞ (chartKernelIntegral μ K (maximalTensorInput e θ D)) :=
  chartKernelIntegral_contDiff (G := ChartForm E) μ hK
    (localized_compact (G := ChartForm E) (maximalTensorCoordinates e D) hcompact)
    (maximalTensorInput_contDiff he hθ hs hD)

theorem maximalChartTensorTerm_contMDiffOn (μ : Measure E) {K : E → ℝ} (hK : LocallyIntegrable K μ)
    {e : OpenPartialHomeomorph M E} (he : e ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hcompact : HasCompactSupport θ) (hs : tsupport θ ⊆ e.target)
    {D : (x : M) → TangentForm E x}
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (D x))) :
    ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (maximalChartTensorTerm μ K e θ D x)) e.source :=
  maximalTensorReconstruct_contMDiffOn (B := chartKernelIntegral μ K (maximalTensorInput e θ D)) he
    (maximalTensorConvolution_contDiff μ hK he hθ hcompact hs hD).contDiffOn

theorem maximalChartTensorSmoothing_contMDiff [Fintype ι] (μ : Measure E) {K : E → ℝ}
    (hK : LocallyIntegrable K μ) (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ)
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hpart : part.IsSubordinate (fun i => (e i).source)) {θ : ι → E → ℝ}
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (e i).target) {D : (x : M) → TangentForm E x}
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (D x))) :
    ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (maximalChartTensorSmoothing μ K part e θ D x)) := by
  apply ContMDiff.sum_section
  intro i _
  exact (part i).contMDiff.contMDiffOn.smul_section_of_tsupport (e i).open_source (hpart i)
    (maximalChartTensorTerm_contMDiffOn μ hK (he i) (hθ i) (hc i) (hs i) hD)

omit [MeasurableSpace E] [BorelSpace E] in
theorem maximalTensorInput_chartAt (c : M) {θ : E → ℝ} (hs : tsupport θ ⊆ (chartAt E c).target)
    (D : (x : M) → TangentForm E x) :
    maximalTensorInput (chartAt E c) θ D = tensorCoordinateInput E c θ D := by
  funext z
  by_cases hz : z ∈ (chartAt E c).target
  · rw [maximalTensorInput, maximalTensorCoordinates_chartAt c hz]
    rfl
  · have h0 : θ z = 0 := by
      by_contra h
      exact hz (hs (subset_tsupport θ h))
    ext v w
    simp only [maximalTensorInput, tensorCoordinateInput, cutoffCoordinateInput, h0,
      smul_apply, smul_eq_mul, zero_mul]

omit [MeasurableSpace E] [BorelSpace E] in
theorem maximalTensorReconstruct_chartAt (c : M) {x : M} (hx : x ∈ (chartAt E c).source)
    (B : E → ChartForm E) :
    maximalTensorReconstruct (chartAt E c) B x = formFromChart E c x (B (chartAt E c x)) := by
  ext v w
  change B _ (forwardChartFrame (chartAt E c) x v) (forwardChartFrame (chartAt E c) x w) = _
  rw [forwardChartFrame_chartAt c hx, formFromChart_apply E hx]

omit [BorelSpace E] in
/-- Specializing to the distinguished finite cover gives exactly the same
operator as the earlier quantitative estimates, including all exterior
zero-extension values and inactive partition summands. -/
theorem maximalChartTensorSmoothing_chartAt [Fintype ι] (μ : Measure E) (K : E → ℝ)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (c : ι → M)
    (hpart : part.IsSubordinate (fun i => (chartAt E (c i)).source))
    (θ : ι → E → ℝ) (hs : ∀ i, tsupport (θ i) ⊆ (chartAt E (c i)).target)
    (D : (x : M) → TangentForm E x) :
    maximalChartTensorSmoothing μ K part (fun i => chartAt E (c i)) θ D =
      chartTensorSmoothing E μ K part c θ D := by
  funext x
  unfold maximalChartTensorSmoothing chartTensorSmoothing
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : part i x = 0
  · rw [hi]
    ext v w
    simp only [smul_apply, smul_eq_mul, zero_mul]
  · have hx := hpart i (subset_tsupport (part i) hi)
    apply congrArg (fun A : TangentForm E x => part i x • A)
    rw [maximalChartTensorTerm, maximalTensorInput_chartAt (c i) (hs i),
      maximalTensorReconstruct_chartAt (c i) hx]
    rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace E] in
/-- Exact value of the finite atlas operator seen in any other supplied
chart. Each nonzero partition term applies the transition to both slots at
the observation coordinate. -/
theorem maximalChartTensorSmoothing_observed [Fintype ι] (μ : Measure E) (K : E → ℝ)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (e : ι → OpenPartialHomeomorph M E)
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hpart : part.IsSubordinate (fun i => (e i).source))
    (θ : ι → E → ℝ) (D : (x : M) → TangentForm E x) (d : OpenPartialHomeomorph M E)
    (hd : d ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {z : E} (hz : z ∈ d.target) :
    maximalTensorCoordinates d (maximalChartTensorSmoothing μ K part e θ D) z =
      ∑ i, part i (d.symm z) •
        (chartKernelIntegral μ K (maximalTensorInput (e i) (θ i) D) (e i (d.symm z))).bilinearComp
          (fderiv ℝ ((e i) ∘ d.symm) z) (fderiv ℝ ((e i) ∘ d.symm) z) := by
  ext v w
  simp only [maximalTensorCoordinates, maximalChartTensorSmoothing, ContinuousLinearMap.bilinearComp_apply,
    sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : part i (d.symm z) = 0
  · simp [h]
  · exact congrArg (fun a : ℝ => part i (d.symm z) * a) (congrArg (fun A : ChartForm E => A v w)
      (maximalChartTensorTerm_observed μ K (he i) hd (θ i) D hz (hpart i (subset_tsupport (part i) h))))

omit [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace E] in
/-- The same formula on an entire germ uses only the finite support at the
center. The cardinality of this local support prices the observed jets. -/
theorem maximalChartTensorSmoothing_observed_activeSum [Fintype ι]
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (e : ι → OpenPartialHomeomorph M E)
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hpart : part.IsSubordinate (fun i => (e i).source))
    (θ : ι → E → ℝ) (d : OpenPartialHomeomorph M E) (hd : d ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (μ : Measure E) (K : E → ℝ) (D : (x : M) → TangentForm E x) {z : E} (hz : z ∈ d.target) :
    maximalTensorCoordinates d (maximalChartTensorSmoothing μ K part e θ D) =ᶠ[𝓝 z] fun w =>
      ∑ i ∈ part.fintsupport (d.symm z), part i (d.symm w) •
        (chartKernelIntegral μ K (maximalTensorInput (e i) (θ i) D) (e i (d.symm w))).bilinearComp
          (fderiv ℝ ((e i) ∘ d.symm) w) (fderiv ℝ ((e i) ∘ d.symm) w) := by
  classical
  have h := (part.eventually_finsupport_subset (d.symm z)).filter_mono
    (show map (d.symm : E → M) (𝓝 z) ≤ 𝓝 (d.symm z) from d.continuousAt_symm hz)
  filter_upwards [h, d.open_target.mem_nhds hz] with w hw htarget
  rw [maximalChartTensorSmoothing_observed μ K part e he hpart θ D d hd htarget]
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro i _ hi
  have hzero : part i (d.symm w) = 0 := by
    by_contra hne
    exact hi (hw ((part.mem_finsupport _).2 hne))
  rw [hzero]
  ext v t
  simp only [smul_apply, zero_apply, smul_eq_mul, zero_mul]

/-- Choose the actual atlas partition, cutoffs and a common positive buffer
before the width-scaled kernel or tensor input. For every later kernel
supported in this ball, every active sample is the original coordinate tensor.
The same choices give the smooth global operator on every later smooth input. -/
theorem exists_buffered_maximal_tensor_smoothing [Fintype ι] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (V : ι → Set M) (hV : ∀ i, IsOpen (V i)) (hcover : univ ⊆ ⋃ i, V i)
    (hsub : ∀ i, V i ⊆ (e i).source) :
    ∃ (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (θ : ι → E → ℝ) (ρ : ℝ),
      part.IsSubordinate V ∧ 0 < ρ ∧
      (∀ i, ContDiff ℝ ∞ (θ i) ∧ HasCompactSupport (θ i) ∧ tsupport (θ i) ⊆ (e i).target ∧
        (∀ w, θ i w ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ tsupport (part i),
          EqOn (θ i) (fun _ => 1) (Metric.ball (e i x) ρ)) ∧
      ∀ (μ : Measure E) (K : E → ℝ), LocallyIntegrable K μ → tsupport K ⊆ Metric.ball 0 ρ →
        ∀ D : (x : M) → TangentForm E x,
        (∀ i, ∀ x ∈ tsupport (part i), ∀ w ∈ tsupport K,
          maximalTensorInput (e i) (θ i) D (e i x - w) = maximalTensorCoordinates (e i) D (e i x - w)) ∧
        (ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
            (fun x => TotalSpace.mk' (ChartForm E) x (D x)) →
          ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
            (fun x => TotalSpace.mk' (ChartForm E) x (maximalChartTensorSmoothing μ K part e θ D x))) := by
  obtain ⟨part, θ, ρ, hp, hρ, hall⟩ := exists_finite_chart_buffers e V hV hcover hsub
  refine ⟨part, θ, ρ, hp, hρ, hall, ?_⟩
  intro μ K hK hball D
  constructor
  · intro i x hx w hw
    have hw' : ‖w‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hball hw
    have hh : e i x - w ∈ Metric.ball (e i x) ρ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw'
    have hθw := (hall i).2.2.2.2 x hx hh
    ext v t
    simp only [maximalTensorInput, hθw, smul_apply, smul_eq_mul, one_mul]
  · intro hD
    exact maximalChartTensorSmoothing_contMDiff μ hK part e he (fun i => (hp i).trans (hsub i))
      (fun i => (hall i).1) (fun i => (hall i).2.1) (fun i => (hall i).2.2.1) hD

#print axioms maximalChartTensorSmoothing_observed_activeSum
#print axioms exists_buffered_maximal_tensor_smoothing
#print axioms maximalTensorInput_integrable
#print axioms maximalChartTensorSmoothing_observed
#print axioms maximalChartTensorTerm_observed
#print axioms maximalChartTensorSmoothing_chartAt
#print axioms maximalTensorReconstruct_coordinates_self
#print axioms maximalTensorReconstruct_contMDiffOn
#print axioms maximalTensorInput_contDiff
#print axioms maximalChartTensorSmoothing_contMDiff

end CriticalEmbedding.Convergence.Smoothing
end
