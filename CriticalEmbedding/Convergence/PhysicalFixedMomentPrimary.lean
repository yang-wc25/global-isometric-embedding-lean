import CriticalEmbedding.Endpoint.FixedMomentPrimary
import CriticalEmbedding.Convergence.PhysicalPrimaryVelocityTables

/-! A fixed moment rule uses the original chart placements of the
Gaussian marks. Each mark has a compact cutoff before the spectral
selection. The same placement supplies both chart germs, its physical
support and its registered material phase. -/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing CriticalEmbedding.Phase1
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {n N : ℕ} {M «ι» Θ V : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key «ι» n M
local notation "Pos" => {d : ℝ // 0 < d}
local notation "oneWidth" => (⟨1,one_pos⟩ : Pos)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

@[reducible] private local instance pfmChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance pfmChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance pfmFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

/-- The inputs of one placement are native and precede the quadrature
rule. The real and imaginary profiles are multiplied by the same
compact cutoff. -/
structure FixedGaussianMaterial (site : Site) where
  source : «ι»
  center : X
  width : Pos
  frequency : StrongDual ℝ X
  cutoff : X → ℝ
  regular : ContDiff ℝ ∞ cutoff
  compact : HasCompactSupport cutoff
  cosine : X → Y
  sine : X → Y
  cosine_regular : ContDiff ℝ ∞ cosine
  sine_regular : ContDiff ℝ ∞ sine
  target : primaryCutoffBody cutoff center width ⊆ (site.chart source).target
  window : (site.chart source).symm '' primaryCutoffBody cutoff center width ⊆ site.window source

namespace FixedGaussianMaterial
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} («D» : FixedGaussianMaterial site)
abbrev chart := site.chart «D».source
abbrev body := primaryCutoffBody «D».cutoff «D».center «D».width
def realShape := «D».cutoff • «D».cosine
def imagShape := «D».cutoff • «D».sine
def nativeReal := GaussianPrimary.realPosition «D».frequency «D».realShape «D».imagShape «D».center «D».width
def nativeImag := GaussianPrimary.imagPosition «D».frequency «D».realShape «D».imagShape «D».center «D».width
def localPhase : LocalMaterialPhase n M where
  chart := «D».chart
  smoothChart := nativeChart_mem_maximalAtlas (site.atlas.smoothChart «D».source) _ _
  domain := «D».chart.target
  openDomain := «D».chart.open_target
  inChart := Subset.rfl
  body := «D».body
  compactBody := primaryCutoffBody_compact «D».cutoff «D».compact «D».center «D».width
  bodyIn := «D».target
  phase := GaussianPrimary.phase «D».frequency «D».center
  regular := («D».frequency.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn

abbrev extension := extendMaterialPhase «D».localPhase

theorem smooth_shapes : ContDiff ℝ ∞ «D».realShape ∧ ContDiff ℝ ∞ «D».imagShape :=
  ⟨«D».regular.smul «D».cosine_regular,«D».regular.smul «D».sine_regular⟩

theorem native_regular : ContDiff ℝ ∞ «D».nativeReal ∧ ContDiff ℝ ∞ «D».nativeImag := by
  let angle := fun x ↦ GaussianPrimary.phase «D».frequency «D».center x/(«D».width:ℝ)^2
  have angleReg : ContDiff ℝ ∞ angle := («D».frequency.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _
  have offs : ContDiff ℝ ∞ (GaussianPrimary.offset «D».center («D».width:ℝ)) :=
    (contDiff_id.sub contDiff_const).const_smul _
  let A := GaussianPrimary.positionAmplitude «D».realShape «D».center «D».width
  let B := GaussianPrimary.positionAmplitude «D».imagShape «D».center «D».width
  have smooth (f : X → Y) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (GaussianPrimary.positionAmplitude f «D».center «D».width) :=
    ((GaussianPrimary.envelope_smooth.smul hf).comp offs).const_smul _
  have re : «D».nativeReal = fun x ↦ Real.cos (angle x) • A x-Real.sin (angle x) • B x := by
    funext x; ext i
    change (Complex.exp (((angle x:ℝ):ℂ)*Complex.I)*((A x i:ℂ)+Complex.I*(B x i:ℂ))).re =
      Real.cos (angle x)*A x i-Real.sin (angle x)*B x i
    simp [Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  have im : «D».nativeImag = fun x ↦ Real.sin (angle x) • A x+Real.cos (angle x) • B x := by
    funext x; ext i
    change (Complex.exp (((angle x:ℝ):ℂ)*Complex.I)*((A x i:ℂ)+Complex.I*(B x i:ℂ))).im =
      Real.sin (angle x)*A x i+Real.cos (angle x)*B x i
    simp [Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,add_comm]
  rw [re,im]
  have pa := smooth _ «D».smooth_shapes.1
  have pb := smooth _ «D».smooth_shapes.2
  have cs := Real.contDiff_cos.comp angleReg
  have sn := Real.contDiff_sin.comp angleReg
  exact ⟨(cs.smul pa).sub (sn.smul pb),(sn.smul pa).add (cs.smul pb)⟩

theorem native_support : tsupport «D».nativeReal ⊆ «D».body ∧ tsupport «D».nativeImag ⊆ «D».body := by
  have closed := (primaryCutoffBody_compact «D».cutoff «D».compact «D».center «D».width).isClosed
  have off (x : X) (hx : x ∉ «D».body) : «D».nativeReal x = 0 ∧ «D».nativeImag x = 0 := by
    have cut : «D».cutoff (GaussianPrimary.offset «D».center «D».width x) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx ((primaryCutoffBody_offset «D».cutoff «D».center «D».width x).2 h))
    have a : GaussianPrimary.positionAmplitude «D».realShape «D».center «D».width x = 0 := by
      simp [GaussianPrimary.positionAmplitude,realShape,cut]
    have b : GaussianPrimary.positionAmplitude «D».imagShape «D».center «D».width x = 0 := by
      simp [GaussianPrimary.positionAmplitude,imagShape,cut]
    constructor <;> ext i <;> simp [nativeReal,nativeImag,GaussianPrimary.realPosition,GaussianPrimary.imagPosition,a,b]
  exact ⟨closure_minimal (fun x hx ↦ Classical.byContradiction (fun h ↦ hx (off x h).1)) closed,
    closure_minimal (fun x hx ↦ Classical.byContradiction (fun h ↦ hx (off x h).2)) closed⟩

def onManifold (f : X → Y) : M → Y := «D».chart.source.indicator (f ∘ («D».chart : M → X))

theorem closedBody : IsClosed («D».chart.symm '' «D».body) :=
  ((primaryCutoffBody_compact «D».cutoff «D».compact «D».center «D».width).image_of_continuousOn
    («D».chart.symm.continuousOn.mono «D».target)).isClosed

theorem onManifold_spec (f : X → Y) (regular : ContDiff ℝ ∞ f) (supported : tsupport f ⊆ «D».body) :
    ContMDiff IM IY ∞ («D».onManifold f) ∧ tsupport («D».onManifold f) ⊆ «D».chart.symm '' «D».body ∧
    ∀ x ∈ «D».chart.target, «D».onManifold f ∘ («D».chart.symm : X → M) =ᶠ[𝓝 x] f := by
  have buffer : closure («D».chart.symm '' «D».body) ⊆ «D».chart.source := by
    rw [«D».closedBody.closure_eq]
    rintro _ ⟨y,hy,rfl⟩
    exact «D».chart.map_target («D».target hy)
  have h := NewBatch09.chartSourceIndicator_contMDiff_of_support_buffer «D».chart
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart «D».source) _ _) f regular.contDiffOn supported buffer
  exact ⟨h.1,(by simpa only [onManifold, «D».closedBody.closure_eq] using! h.2.1),fun x hx ↦ (h.2.2.2 x hx).symm⟩

theorem real_spec :
    ContMDiff IM IY ∞ («D».onManifold «D».nativeReal) ∧ tsupport («D».onManifold «D».nativeReal) ⊆ «D».chart.symm '' «D».body ∧
    ∀ x ∈ «D».chart.target, «D».onManifold «D».nativeReal ∘ («D».chart.symm : X → M) =ᶠ[𝓝 x] «D».nativeReal :=
  «D».onManifold_spec «D».nativeReal «D».native_regular.1 «D».native_support.1

theorem imag_spec :
    ContMDiff IM IY ∞ («D».onManifold «D».nativeImag) ∧ tsupport («D».onManifold «D».nativeImag) ⊆ «D».chart.symm '' «D».body ∧
    ∀ x ∈ «D».chart.target, «D».onManifold «D».nativeImag ∘ («D».chart.symm : X → M) =ᶠ[𝓝 x] «D».nativeImag :=
  «D».onManifold_spec «D».nativeImag «D».native_regular.2 «D».native_support.2

/-- The physical mask is sampled at the inverse of the Gaussian offset.
The support inclusion also covers tangency of the two closed supports. -/
private theorem maskedCutoff_support (θ : X → ℝ) :
    tsupport ((fun y : X ↦ θ («D».center + («D».width : ℝ) • y)) * «D».cutoff) ⊆
      tsupport «D».cutoff ∩ (fun y : X ↦ «D».center + («D».width : ℝ) • y) ⁻¹' tsupport θ := by
  have cont : Continuous (fun y : X ↦ «D».center + («D».width : ℝ) • y) :=
    continuous_const.add (continuous_id.const_smul («D».width : ℝ))
  refine closure_minimal ?_ ((isClosed_tsupport _).inter ((isClosed_tsupport θ).preimage cont))
  intro y hy
  change θ («D».center + («D».width : ℝ) • y) * «D».cutoff y ≠ 0 at hy
  constructor
  · apply subset_tsupport
    change «D».cutoff y ≠ 0
    intro h
    exact hy (by rw [h,mul_zero])
  · change «D».center + («D».width : ℝ) • y ∈ tsupport θ
    apply subset_tsupport
    change θ («D».center + («D».width : ℝ) • y) ≠ 0
    intro h
    exact hy (by rw [h,zero_mul])

private theorem maskedCutoff_body (θ : X → ℝ) :
    primaryCutoffBody ((fun y : X ↦ θ («D».center + («D».width : ℝ) • y)) * «D».cutoff)
        «D».center «D».width ⊆ «D».body ∩ tsupport θ := by
  intro z hz
  have h := maskedCutoff_support «D» θ
    ((primaryCutoffBody_offset _ «D».center «D».width z).mp hz)
  refine ⟨(primaryCutoffBody_offset _ «D».center «D».width z).mpr h.1,?_⟩
  have back : «D».center + («D».width : ℝ) • GaussianPrimary.offset «D».center «D».width z = z := by
    rw [GaussianPrimary.offset,smul_smul,mul_inv_cancel₀ «D».width.property.ne',one_smul]
    abel
  have hh := h.2
  change «D».center + («D».width : ℝ) • GaussianPrimary.offset «D».center «D».width z ∈ tsupport θ at hh
  rwa [back] at hh

/-- Multiply both profiles by one chart amplitude. The raw sine and cosine,
spatial site, width and physical frequency stay fixed. -/
def masked (θ : X → ℝ) (hθ : ContDiff ℝ ∞ θ) : FixedGaussianMaterial site where
  source := «D».source
  center := «D».center
  width := «D».width
  frequency := «D».frequency
  cutoff := (fun y : X ↦ θ («D».center + («D».width : ℝ) • y)) * «D».cutoff
  regular := by
    have hc : ContDiff ℝ ∞ (fun y : X ↦ «D».center + («D».width : ℝ) • y) :=
      contDiff_const.add (contDiff_id.const_smul _)
    exact (hθ.comp hc).mul «D».regular
  compact := (show IsCompact (tsupport «D».cutoff) from «D».compact).of_isClosed_subset
    (isClosed_tsupport _) ((maskedCutoff_support «D» θ).trans inter_subset_left)
  cosine := «D».cosine
  sine := «D».sine
  cosine_regular := «D».cosine_regular
  sine_regular := «D».sine_regular
  target := ((maskedCutoff_body «D» θ).trans inter_subset_left).trans «D».target
  window := (Set.image_mono ((maskedCutoff_body «D» θ).trans inter_subset_left)).trans «D».window

theorem masked_body_subset (θ : X → ℝ) (hθ : ContDiff ℝ ∞ θ) :
    («D».masked θ hθ).body ⊆ «D».body ∩ tsupport θ :=
  maskedCutoff_body «D» θ

theorem masked_shapes (θ : X → ℝ) (hθ : ContDiff ℝ ∞ θ) :
    let u := fun y : X ↦ θ («D».center + («D».width : ℝ) • y)
    («D».masked θ hθ).realShape = u • «D».realShape ∧
      («D».masked θ hθ).imagShape = u • «D».imagShape := by
  intro u
  constructor
  · change (u * «D».cutoff) • «D».cosine = u • («D».cutoff • «D».cosine)
    funext y
    simp only [Pi.smul_apply,Pi.mul_apply,mul_smul]
  · change (u * «D».cutoff) • «D».sine = u • («D».cutoff • «D».sine)
    funext y
    simp only [Pi.smul_apply,Pi.mul_apply,mul_smul]

private theorem maskedGaussianPositions (ξ : StrongDual ℝ X) (f g : X → Y)
    (c : X) (d : {s : ℝ // 0<s}) (mask : X → ℝ) (z : X) :
    let m := fun y : X => mask (c+(d:ℝ) • y)
    GaussianPrimary.realPosition ξ (m • f) (m • g) c d z =
      mask z • GaussianPrimary.realPosition ξ f g c d z ∧
    GaussianPrimary.imagPosition ξ (m • f) (m • g) c d z =
      mask z • GaussianPrimary.imagPosition ξ f g c d z := by
  intro m
  have same : c+(d:ℝ) • GaussianPrimary.offset c d z=z := by
    rw [GaussianPrimary.offset,smul_smul,mul_inv_cancel₀ d.property.ne',one_smul]
    abel
  have amp (a : X → Y) : GaussianPrimary.positionAmplitude (m • a) c d z =
      mask z • GaussianPrimary.positionAmplitude a c d z := by
    have evalMask (y : X) : (m • a) y = mask (c+(d:ℝ) • y) • a y := rfl
    simp only [GaussianPrimary.positionAmplitude,evalMask,same,smul_smul]
    congr 1
    ring
  let phase := Complex.exp (((GaussianPrimary.phase ξ c z/(d:ℝ)^2:ℝ):ℂ)*Complex.I)
  have carry (j : Fin (criticalDim n)) :
      phase*((GaussianPrimary.positionAmplitude (m • f) c d z j:ℂ)+
        Complex.I*(GaussianPrimary.positionAmplitude (m • g) c d z j:ℂ)) =
      (mask z:ℂ)*(phase*((GaussianPrimary.positionAmplitude f c d z j:ℂ)+
        Complex.I*(GaussianPrimary.positionAmplitude g c d z j:ℂ))) := by
    rw [amp f,amp g]
    change phase*(((mask z*(GaussianPrimary.positionAmplitude f c d z) j:ℝ):ℂ)+
      Complex.I*((mask z*(GaussianPrimary.positionAmplitude g c d z) j:ℝ):ℂ))=_
    push_cast
    ring
  constructor
  · ext j
    change (phase*_).re=mask z*(phase*_).re
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      using congrArg Complex.re (carry j)
  · ext j
    change (phase*_).im=mask z*(phase*_).im
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      using congrArg Complex.im (carry j)

theorem masked_positions (θ : X → ℝ) (hθ : ContDiff ℝ ∞ θ) (z : X) :
    («D».masked θ hθ).nativeReal z = θ z • «D».nativeReal z ∧
      («D».masked θ hθ).nativeImag z = θ z • «D».nativeImag z := by
  unfold nativeReal nativeImag
  rw [(«D».masked_shapes θ hθ).1,(«D».masked_shapes θ hθ).2]
  exact maskedGaussianPositions «D».frequency «D».realShape «D».imagShape «D».center «D».width θ z

/-- Both actual manifold positions transform by the prescribed mask, even
off the source of the chart. -/
theorem masked_onManifold (θ : X → ℝ) (hθ : ContDiff ℝ ∞ θ) (α : M → ℝ)
    (agree : ∀ y ∈ «D».chart.source, θ («D».chart y) = α y) :
    let B := «D».masked θ hθ
    B.onManifold B.nativeReal = α • «D».onManifold «D».nativeReal ∧
      B.onManifold B.nativeImag = α • «D».onManifold «D».nativeImag := by
  intro B
  have transfer (u v : X → Y) (h : ∀ z, u z = θ z • v z) :
      B.onManifold u = α • «D».onManifold v := by
    change «D».onManifold u = _
    funext y
    change «D».onManifold u y = α y • «D».onManifold v y
    by_cases hy : y ∈ «D».chart.source
    · simp only [onManifold,Pi.smul_apply,Set.indicator_of_mem hy,Function.comp_apply,h,agree y hy]
    · simp only [onManifold,Pi.smul_apply,Set.indicator_of_notMem hy,smul_zero]
  exact ⟨transfer _ _ (fun z ↦ («D».masked_positions θ hθ z).1),
    transfer _ _ (fun z ↦ («D».masked_positions θ hθ z).2)⟩

/-- The fields tested under the material law. Their construction does
not involve spectral nodes or their corrected weights. -/
def family («D» : Θ → FixedGaussianMaterial site) : GlobalSamplingPrimary Θ n M where
  realPosition θ := («D» θ).onManifold («D» θ).nativeReal
  imagPosition θ := («D» θ).onManifold («D» θ).nativeImag
  realSmooth θ := («D» θ).real_spec.1
  imagSmooth θ := («D» θ).imag_spec.1

/-- Identify a pre-existing material family by the original local
values on each compact chart body and its original exterior zero
extension. This permits direct rewriting of its old moments and its
selected positions, while keeping their common input law. -/
theorem family_eq_of_chart_values («D» : Θ → FixedGaussianMaterial site) (G : GlobalSamplingPrimary Θ n M)
    (native : ∀ θ y, y ∈ («D» θ).body →
      G.realPosition θ ((«D» θ).chart.symm y) = («D» θ).nativeReal y ∧
      G.imagPosition θ ((«D» θ).chart.symm y) = («D» θ).nativeImag y)
    (outside : ∀ θ x, x ∉ («D» θ).chart.symm '' («D» θ).body → G.realPosition θ x = 0 ∧ G.imagPosition θ x = 0) :
    G = family «D» := by
  have values (θ : Θ) (x : M) :
      G.realPosition θ x = (family «D»).realPosition θ x ∧ G.imagPosition θ x = (family «D»).imagPosition θ x := by
    let B := «D» θ
    by_cases hit : x ∈ B.chart.symm '' B.body
    · obtain ⟨y,hy,rfl⟩ := hit
      have yy := native θ y hy
      exact ⟨yy.1.trans (B.real_spec.2.2 y (B.target hy)).eq_of_nhds.symm,
        yy.2.trans (B.imag_spec.2.2 y (B.target hy)).eq_of_nhds.symm⟩
    · have zero := outside θ x hit
      exact ⟨zero.1.trans (image_eq_zero_of_notMem_tsupport (fun seen ↦ hit (B.real_spec.2.1 seen))).symm,
        zero.2.trans (image_eq_zero_of_notMem_tsupport (fun seen ↦ hit (B.imag_spec.2.1 seen))).symm⟩
  have eq₁ := funext (fun θ ↦ funext (fun x ↦ (values θ x).1))
  have eq₂ := funext (fun θ ↦ funext (fun x ↦ (values θ x).2))
  cases G
  cases eq₁
  cases eq₂
  rfl

end FixedGaussianMaterial

section Rule
variable [MeasurableSpace Θ] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {μ : Measure Θ} {φ : Θ → V}
variable (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) («D» : Θ → FixedGaussianMaterial site) (R : PositiveMomentRule μ φ N)
local notation "G₀" => FixedGaussianMaterial.family «D»
local notation "D₀" => (fun i : Fin N ↦ «D» (R.node i))

/-- Keep all unused letters of an existing phase register. For the
old primary letters install the phase of the *same selected mark*.
No choice or nonemptiness of the unselected label types is needed. -/
def fixedGaussianMaterial_phases (other : Key → M → ℝ) : Key → M → ℝ
  | .inl i => if h : i < N then (D₀ ⟨i,h⟩).extension.phase else other (.inl i)
  | .inr i => other (.inr i)

def fixedGaussianMaterial_waves (other : Key → ℝ) : Key → ℝ
  | .inl i => if h : i < N then ((D₀ ⟨i,h⟩).width:ℝ)^2 else other (.inl i)
  | .inr i => other (.inr i)

variable (other : (ℕ ⊕ ℕ) → M → ℝ) (wOther : (ℕ ⊕ ℕ) → ℝ)
local notation "Φ₀" => fixedGaussianMaterial_phases site «D» R other
local notation "waveReg₀" => fixedGaussianMaterial_waves site «D» R wOther
local notation "L₀" => site.withMaterialPhases Φ₀ waveReg₀
local notation "w₀" => (fun i : Fin N ↦ ((D₀ i).width:ℝ)^2)

@[simp] theorem fixedGaussianMaterial_phase_node (i : Fin N) : Φ₀ (.inl i.val) = (D₀ i).extension.phase := by
  simp [fixedGaussianMaterial_phases,i.isLt]
@[simp] theorem fixedGaussianMaterial_wave_node (i : Fin N) : waveReg₀ (.inl i.val) = w₀ i := by
  simp [fixedGaussianMaterial_waves,i.isLt]

local notation "cells" => (fixedLabelCells N)
local notation "Gᵣ" => ((G₀).select R.node)
variable {m l : ℕ} {K fee : ℝ}
variable (cost : SampledPrimaryCosts (fixedLabelCells N) R.indexMass id
  ((FixedGaussianMaterial.family «D»).select R.node)
  (fun i : Fin N ↦ ((«D» (R.node i)).width:ℝ)^2)
  (site.withMaterialPhases (fixedGaussianMaterial_phases site «D» R other)
    (fixedGaussianMaterial_waves site «D» R wOther)) m l K fee)

/-- Use the original fixed-rule primary cover. Both support premises
follow from the compact native cutoff on the very fields in the
quadrature. Its overlap count is N, with height loss zero. -/
def fixedGaussianMaterial_primaryCover : MixedPrimaryCover L₀ (cost.components cells R.indexMass id Gᵣ w₀).selected :=
  R.primaryCover G₀ w₀ L₀ m l cost (fun i ↦ (D₀ i).source) (fun i ↦ (D₀ i).body)
    (fun i ↦ (D₀ i).closedBody) (fun i x outside ↦
      ⟨image_eq_zero_of_notMem_tsupport (fun hit ↦ outside ((D₀ i).real_spec.2.1 hit)),
       image_eq_zero_of_notMem_tsupport (fun hit ↦ outside ((D₀ i).imag_spec.2.1 hit))⟩)

theorem fixedGaussianMaterial_cover_rates :
    let C := fixedGaussianMaterial_primaryCover site «D» R other wOther cost
    C.countRate = N ∧ C.loss = 0 := ⟨rfl,rfl⟩

/-- The original corrected masses already form the probability rule on
the fixed label set. Reweighting its base family by one is a literal
identity for both physical positions. -/
private theorem primary_reweight_one {P : Type*} (G : GlobalSamplingPrimary P n M) :
    G.reweight (fun _ ↦ 1) = G := by
  cases G
  simp [GlobalSamplingPrimary.reweight,Real.sqrt_one,one_smul]

/-- A native germ of the literal fixed-rule Fourier register. Both
corrected quadratures share the same affine cutoff and wavelength. -/
theorem fixedGaussianMaterial_slow_read (i : Fin N) (x : X) (hx : x ∈ (D₀ i).extension.buffer) :
    let B := D₀ i
    let e := B.chart
    let U : MixedPhysicalWeight Key n M := ⟨R.weightField G₀ w₀,sampledPrimaryLabel⟩
    let tab := WeightCarrierTable.integer U.weight U.label ((L₀).phase B.source) ((L₀).wavelength B.source)
    let y := GaussianPrimary.offset B.center B.width x
    let slow := gaussianSlowPair B.frequency B.realShape B.imagShape B.width y
    fullIntegerVelocityOperators tab e x (some i) =
      (Real.sqrt (R.weight i) • slow.1,Real.sqrt (R.weight i) • slow.2) := by
  classical
  intro B e U tab y slow
  have target := B.extension.domainIn hx
  have same : B.center+(B.width:ℝ) • y = x := by
    dsimp only [y,GaussianPrimary.offset]
    rw [smul_smul,mul_inv_cancel₀ B.width.property.ne',one_smul]; abel
  have phase : tab.phase i x =
      Complex.exp (((GaussianPrimary.phase B.frequency B.center x/(B.width:ℝ)^2:ℝ):ℂ)*Complex.I) := by
    let k : Key := .inl i.val
    let l : Key →₀ ℤ := Finsupp.single k 1
    have support : l.support = {k} := by simp [l]
    have letter : ((L₀).phase B.source k x) = GaussianPrimary.phase B.frequency B.center x := by
      change Φ₀ (.inl i.val) (B.chart.symm x) = _
      rw [fixedGaussianMaterial_phase_node]
      exact B.extension.agrees hx
    change (∏ t ∈ l.support,Complex.exp (Complex.I*(((L₀).phase B.source t x/waveReg₀ t:ℝ):ℂ))^(l t)) = _
    simp only [support,Finset.prod_singleton,l,Finsupp.single_eq_same,zpow_one,letter,k,fixedGaussianMaterial_wave_node,
      mul_comm Complex.I, B]
  have native := R.gaussian_full_velocities G₀ w₀ e (nativeChart_mem_maximalAtlas (site.atlas.smoothChart B.source) _ _)
    tab i B.frequency B.realShape B.imagShape B.width B.width.property.ne' B.center y
    (by rw [same]; exact target) (by rw [same]; exact B.real_spec.2.2 x target)
    (by rw [same]; exact B.imag_spec.2.2 x target) (B.smooth_shapes.1.differentiable (by simp) y)
    (B.smooth_shapes.2.differentiable (by simp) y) (by rw [same]; exact phase)
  simpa only [same,slow] using native

/-- The native chart is fixed for one angular rule at a lattice
center. All its marked angular envelopes retain their original phases
on the intersection of their open buffers. -/
def fixedGaussianMaterial_placements (s : «ι») (same : ∀ i : Fin N, (D₀ i).source = s)
    (Ω : Set X) (buffer : ∀ i : Fin N, Ω ⊆ (D₀ i).extension.buffer) :
    let U : MixedPhysicalWeight Key n M := ⟨R.weightField G₀ w₀,sampledPrimaryLabel⟩
    let tab := WeightCarrierTable.integer U.weight U.label ((L₀).phase s) ((L₀).wavelength s)
    GaussianPrimaryPlacements R G₀ w₀ (site.chart s) tab Ω := by
  classical
  intro U tab
  have chartEq (i : Fin N) : (D₀ i).chart = site.chart s := congrArg site.chart (same i)
  refine ⟨fun i ↦ (D₀ i).width,fun i ↦ (D₀ i).center,fun i ↦ (D₀ i).frequency,fun i ↦ (D₀ i).realShape,
    fun i ↦ (D₀ i).imagShape,fun i ↦ (D₀ i).smooth_shapes.1,fun i ↦ (D₀ i).smooth_shapes.2,?_,?_,?_⟩
  · intro i x hx
    rw [← chartEq i]
    exact (D₀ i).real_spec.2.2 x ((D₀ i).extension.domainIn (buffer i hx))
  · intro i x hx
    rw [← chartEq i]
    exact (D₀ i).imag_spec.2.2 x ((D₀ i).extension.domainIn (buffer i hx))
  · intro i x hx
    let B := D₀ i
    let k : Key := .inl i.val
    let l : Key →₀ ℤ := Finsupp.single k 1
    have support : l.support = {k} := by simp [l]
    have letter : (L₀).phase s k x = GaussianPrimary.phase B.frequency B.center x := by
      change Φ₀ (.inl i.val) ((site.chart s).symm x) = _
      rw [← chartEq i,fixedGaussianMaterial_phase_node]
      exact B.extension.agrees (buffer i hx)
    change (∏ t ∈ l.support,Complex.exp (Complex.I*(((L₀).phase s t x/waveReg₀ t:ℝ):ℂ))^(l t)) = _
    simp only [support,Finset.prod_singleton,l,Finsupp.single_eq_same,zpow_one,letter,k,fixedGaussianMaterial_wave_node,
      mul_comm Complex.I, B]

/-- For a co-chart angular rule the Cauchy--Schwarz estimate for the
actual positive weights pays sqrt(N), even when some marks coincide.
This uses the rule's own full-table constructor. A collection of
different spatial centers still has its separate spatial count. -/
theorem fixedGaussianMaterial_angular_table (s : «ι») (same : ∀ i : Fin N, (D₀ i).source = s)
    (Ω Z : Set X) (buffer : ∀ i : Fin N, Ω ⊆ (D₀ i).extension.buffer)
    (openΩ : IsOpen Ω) (inside : Z ⊆ Ω) (target : Ω ⊆ (site.chart s).target)
    (k : ℕ) (ell : Pos) (C H : ℝ) (c0 : 0 ≤ C) (h1 : 1 ≤ H) (widths : ∀ i, (ell:ℝ)/(D₀ i).width ≤ H)
    (rows : ∀ i : Fin N, ∀ j ≤ k, ∀ x ∈ Z, let B := D₀ i
      let t := GaussianPrimary.offset B.center B.width x
      let slow := gaussianSlowPair B.frequency B.realShape B.imagShape B.width
      ‖iteratedFDeriv ℝ j (fun u ↦ (slow u).1) t‖ ≤ C ∧ ‖iteratedFDeriv ℝ j (fun u ↦ (slow u).2) t‖ ≤ C) :
    let U : MixedPhysicalWeight Key n M := ⟨R.weightField G₀ w₀,sampledPrimaryLabel⟩
    let tab := WeightCarrierTable.integer U.weight U.label ((L₀).phase s) ((L₀).wavelength s)
    let fees := Option.elim' 0 (fun i : Fin N ↦ Real.sqrt (R.weight i)*((max 1 ((ell:ℝ)/(D₀ i).width))^k*C))
    FullVelocityJetTable tab (site.chart s) k ell Ω Z fees ∧ (∑ i,fees i) ≤ Real.sqrt N*(H^k*C) := by
  intro U tab fees
  let placements := fixedGaussianMaterial_placements site «D» R other wOther s same Ω buffer
  exact ⟨placements.full_table (nativeChart_mem_maximalAtlas (site.atlas.smoothChart s) _ _) target
    k ell Z openΩ inside C c0 rows,placements.full_table_mass k ell C H c0 h1 widths⟩

/-- Price a compact-cutoff amplitude by first grouping the polynomial
transport coefficient with its Gaussian. Its derivatives can be
uniformly bounded on all of normalized space even when the cutoff
radius of the physical packet changes. -/
theorem fixedGaussianMaterial_profile {L : ℕ} {B : FixedGaussianMaterial site}
    (Z : Set X) (cut shape : ℝ≥0)
    (cutoff : ForcingJet (L+1) oneWidth univ Z B.cutoff cut)
    (cosine : ForcingJet (L+1) oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.cosine y) shape)
    (sine : ForcingJet (L+1) oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.sine y) shape) :
    let rate := (2:ℝ≥0)^(L+1)*cut*shape
    ForcingJet (L+1) oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.realShape y) rate ∧
    ForcingJet (L+1) oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.imagShape y) rate := by
  intro rate
  have each (g : X → Y) (hg : ForcingJet (L+1) oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • g y) shape) :
      ForcingJet (L+1) oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • (B.cutoff y • g y)) rate := by
    have h := ForcingJet.product isOpen_univ (subset_univ _) cutoff hg
    apply ForcingJet.congr isOpen_univ (subset_univ _) (by simpa [rate] using h)
    intro y _
    exact smul_comm _ _ _
  exact ⟨each _ cosine,each _ sine⟩

/-- Compile the law-indexed profiles into the data for the reached
receiver. Positions and phase are obtained by evaluation of the
actual global extension, without supplying either germ. -/
def fixedGaussianMaterial_sampled_source (i : Fin N) (order : ℕ) (cut shape : ℝ≥0) :
    let B := D₀ i
    let Z := GaussianPrimary.offset B.center B.width '' B.body
    ForcingJet (order+1) oneWidth univ Z B.cutoff cut →
    ForcingJet (order+1) oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.cosine y) shape →
    ForcingJet (order+1) oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.sine y) shape →
    SampledGaussianMaterial ((L₀).chart B.source) B.body
      ((Gᵣ).realPosition i) ((Gᵣ).imagPosition i) ((L₀).phase B.source (.inl i.val)) (waveReg₀ (.inl i.val)) order := by
  intro B Z cutJet reJet imJet
  have jets := fixedGaussianMaterial_profile (site := site) (B := B) Z cut shape cutJet reJet imJet
  refine ⟨B.center,B.frequency,B.width,fixedGaussianMaterial_wave_node site «D» R wOther i,
    B.realShape,B.imagShape,B.extension.buffer,univ,B.extension.openBuffer,isOpen_univ,B.extension.bodyIn,
    B.extension.domainIn,(fun _ _ ↦ mem_univ _),?_,?_,?_,(2:ℝ≥0)^(order+1)*cut*shape,jets.1,jets.2⟩
  · intro x hx
    change Φ₀ (.inl i.val) (B.chart.symm x) = _
    rw [fixedGaussianMaterial_phase_node]
    exact B.extension.agrees hx
  · intro x hx
    exact (B.real_spec.2.2 x (B.extension.domainIn hx)).eq_of_nhds
  · intro x hx
    exact (B.imag_spec.2.2 x (B.extension.domainIn hx)).eq_of_nhds

/-- The completed primary velocity window for this one fixed moment
rule. The original positive weights sum to one. The compact original
positions alone give the two support fields of the cover. Its total
number of labelled nodes was already chosen, so the count costs zero
height loss. -/
theorem fixedGaussianMaterial_primary_window (order k : ℕ) (grade : k ≤ order)
    (a β η : ℝ) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (x : Fin N → ℝ) (radii : ∀ i, ((D₀ i).width:ℝ) = Real.sqrt (site.amplitude^(x i)))
    (kinds : ∀ i, x i = a ∨ x i = a+2*β) (y : ℝ) (kind : y = a ∨ y = a+2*β)
    (cut shape frequency chart : ℝ≥0)
    (profile : ∀ i : Fin N, let B := D₀ i
      let Z := GaussianPrimary.offset B.center B.width '' B.body
      ForcingJet (order+1) oneWidth univ Z B.cutoff cut ∧
      ForcingJet (order+1) oneWidth univ Z (fun t ↦ GaussianPrimary.envelope t • B.cosine t) shape ∧
      ForcingJet (order+1) oneWidth univ Z (fun t ↦ GaussianPrimary.envelope t • B.sine t) shape)
    (frequencies : ∀ i, ‖(D₀ i).frequency‖ ≤ frequency)
    (charts : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k ≤ chart)
    (b : «ι») (z : X) (hz : z ∈ (L₀).obs b) :
    let cover := fixedGaussianMaterial_primaryCover site «D» R other wOther cost
    let U := (cost.components cells R.indexMass id Gᵣ w₀).selected
    let ell : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let price := sampledPrimarySeedRate (ForcingSeedRate.fixed N) 1 ((2:ℝ≥0)^(order+1)*cut*shape) frequency chart order
    cover.countRate = N ∧ cover.loss = 0 ∧ (L₀).observedVelocityWindow U b k ell price (β+η) 0 z := by
  intro cover U ell price
  refine ⟨rfl,rfl,?_⟩
  let raw (i : Fin N) := fixedGaussianMaterial_sampled_source site «D» R other wOther i order cut shape
    (profile i).1 (profile i).2.1 (profile i).2.2
  have run := sampledPrimary_observed_velocity_window cells R.indexMass id Gᵣ (fun _ ↦ 1) w₀
    site Φ₀ waveReg₀ (m := m) (d := l) (K := K) (fee := fee)
  rw [primary_reweight_one] at run
  apply run cost cover order k grade raw (fun i ↦ (D₀ i).window) a β η ha hβ hη x radii kinds y kind
    (ForcingSeedRate.fixed N) 1 ((2:ℝ≥0)^(order+1)*cut*shape) frequency chart le_rfl
    (by change (0:ℝ) ≤ 0*(β+η); simp) _ (fun _ ↦ le_rfl) frequencies charts b z hz
  intro i
  change Real.sqrt ((cells).weight R.indexMass i)*Real.sqrt (1:ℝ) ≤ 1
  rw [R.index_weight,Real.sqrt_one,mul_one]
  exact (Real.sqrt_le_sqrt (R.weight_le_one i)).trans_eq Real.sqrt_one

end Rule

/-- Choose the cutoff order before the height, the material width and the
buffer. Its tail pays the requested derivative order at either width. -/
theorem exists_fixedGaussian_cutoff_order (e β ν : ℝ) (hν : 0 < ν) (s : ℕ) :
    ∃ L : ℕ, ∀ {h x b : ℝ}, 0 < h → h ≤ 1 → x ≤ e + 2 * β → 0 < b → b ≤ 1 →
      (h ^ ν) ^ (L + 1) ≤ (Real.sqrt (h ^ x) / b) ^ s := by
  obtain ⟨L, large⟩ := exists_nat_gt (((e + 2 * β) / 2 * (s : ℝ)) / ν)
  refine ⟨L, ?_⟩
  intro h x b hh small hx hb hb₁
  have band := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  have exponent : x * (1 / 2) * (s : ℝ) ≤ ν * ((L + 1 : ℕ) : ℝ) := by
    push_cast
    nlinarith only [band, (div_lt_iff₀ hν).mp large, hν]
  have width : Real.sqrt (h ^ x) ≤ Real.sqrt (h ^ x) / b :=
    (le_div_iff₀ hb).mpr (mul_le_of_le_one_right (Real.sqrt_nonneg _) hb₁)
  calc
    (h ^ ν) ^ (L + 1) = h ^ (ν * ((L + 1 : ℕ) : ℝ)) :=
      (Real.rpow_mul_natCast hh.le ν (L + 1)).symm
    _ ≤ h ^ (x * (1 / 2) * (s : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hh small exponent
    _ = (Real.sqrt (h ^ x)) ^ s := by
      rw [Real.rpow_mul_natCast hh.le, Real.rpow_mul hh.le, ← Real.sqrt_eq_rpow]
    _ ≤ (Real.sqrt (h ^ x) / b) ^ s := pow_le_pow_left₀ (Real.sqrt_nonneg _) width s

/-- Buy the four component prices at the fixed moment count. The site,
selected nodes and phases may be chosen after this purchase. Each later
stage uses the output of its predecessor on that same Gaussian cover. -/
theorem exists_fixedGaussian_feedback_history
    {H F J Cut : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J] [DecidableEq Cut]
    [MeasurableSpace Θ] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {μ : Measure Θ} {φ : Θ → V} (q N m d : ℕ)
    (j : H ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (A : BufferedScalarAtlas «ι» n M) (geometry : MixedPriceGeometry A)
    (inverse : Fin 3 → MixedInverseRates) (rates : Fin 3 → MixedStageRates)
    (primaryK primaryFee : ℝ≥0) :
    ∃ K fee : Fin 4 → ℝ≥0, K 0 = primaryK ∧ fee 0 = primaryFee ∧
      ∀ (site : Site) («D» : Θ → FixedGaussianMaterial site) (R : PositiveMomentRule μ φ N)
        (other : Key → M → ℝ) (wOther : Key → ℝ),
      site.atlas = A → site.window = geometry.window →
      let current := site.withMaterialPhases (fixedGaussianMaterial_phases site «D» R other)
        (fixedGaussianMaterial_waves site «D» R wOther)
      let G := (FixedGaussianMaterial.family «D»).select R.node
      let wave := fun i : Fin N ↦ ((«D» (R.node i)).width : ℝ)^2
      ∀ cost : SampledPrimaryCosts (fixedLabelCells N) R.indexMass id G wave current m d (K 0) (fee 0),
      let U := (cost.components (fixedLabelCells N) R.indexMass id G wave).selected
      let cover := fixedGaussianMaterial_primaryCover site «D» R other wOther cost
      let stage := fun (i : Fin 3) (W Z : MixedPhysicalWeight Key n M) ↦
        MixedStageInput (Cut:=Cut) (q:=q) j dual basis current (inverse i) (rates i)
          (quarticFeedbackBase m d i) d U W Z i cover
      ∀ (second : stage 0 U U) (third : stage 1 (second.output j dual basis) U),
      stage 2 (second.output j dual basis) (third.output j dual basis) →
      Nonempty (MixedFeedbackHistory (Cut:=Cut) (q:=q) j dual basis current m d K fee) := by
  let prices := earlyMixedWeightPrices (κ:=Key) (q:=q) j dual basis A geometry m d inverse rates (N : ℝ≥0)
  let K : Fin 4 → ℝ≥0 := Fin.cases primaryK (fun i ↦ (prices i).1.toNNReal)
  let fee : Fin 4 → ℝ≥0 := Fin.cases primaryFee (fun i ↦ (prices i).2.toNNReal)
  refine ⟨K,fee,rfl,rfl,?_⟩
  intro site «D» R other wOther atlas window current G wave cost U cover stage second third fourth
  refine ⟨⟨cost.components (fixedLabelCells N) R.indexMass id G wave,cover,inverse,rates,?_,
    second,third,fourth⟩⟩
  intro i amount
  have count : cover.countRate = (N : ℝ≥0) :=
    (fixedGaussianMaterial_cover_rates site «D» R other wOther cost).1
  have same : amount = prices i := by
    simp only [amount,prices,earlyMixedWeightPrices,count]
    exact mixedChainPrices_eq_early j dual basis A geometry current atlas window _ _ _ _ _ _
  change amount.1 ≤ ((prices i).1.toNNReal : ℝ) ∧ amount.2 ≤ ((prices i).2.toNNReal : ℝ)
  rw [same]
  exact ⟨Real.le_coe_toNNReal _,Real.le_coe_toNNReal _⟩

#print axioms FixedGaussianMaterial.family
#print axioms fixedGaussianMaterial_primaryCover
#print axioms fixedGaussianMaterial_slow_read
#print axioms fixedGaussianMaterial_angular_table
#print axioms fixedGaussianMaterial_primary_window

end CriticalEmbedding.Convergence
end
