import CriticalEmbedding.Endpoint.FixedMomentPrimary
import CriticalEmbedding.Endpoint.AngularTaylorCubature
import CriticalEmbedding.Convergence.PhysicalMaterialPhases

/-!
# Global placement of fixed-window Gaussian primaries

A material mark fixes one actual chart, a positive width, a covector
and the two slow amplitudes. Both translated Gaussian positions have
support in the image of the same compact window. Extension through
that chart preserves the entire native germ. An additional prescribed
compact observation set is used only for extending the material phase.
-/

noncomputable section
open Set Function Filter Metric MeasureTheory Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal Classical
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation
open GaussianPrimary
variable {n : ℕ} {M Θ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,Y)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
@[reducible] private local instance fgpChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance fgpChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance fgpFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

namespace GaussianPrimary

/-- The pair of positions is the real rotation of the two physical
envelopes at the actual carrier angle. -/
theorem position_rotation (ξ : X →L[ℝ] ℝ) (a b : X → Y) (z : X) (d : ℝ) (x : X) :
    let t := phase ξ z x/d^2
    let P := positionAmplitude a z d x
    let Q := positionAmplitude b z d x
    realPosition ξ a b z d x = Real.cos t • P-Real.sin t • Q ∧
      imagPosition ξ a b z d x = Real.sin t • P+Real.cos t • Q := by
  intro t P Q
  constructor
  · ext i
    change (Complex.exp ((t:ℂ)*Complex.I)*((P i:ℂ)+Complex.I*(Q i:ℂ))).re = Real.cos t*P i-Real.sin t*Q i
    simp [Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im] <;> ring
  · ext i
    change (Complex.exp ((t:ℂ)*Complex.I)*((P i:ℂ)+Complex.I*(Q i:ℂ))).im = Real.sin t*P i+Real.cos t*Q i
    simp [Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im] <;> ring

theorem positions_smooth (ξ : X →L[ℝ] ℝ) (a b : X → Y) (z : X) (d : ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (realPosition ξ a b z d) ∧ ContDiff ℝ ∞ (imagPosition ξ a b z d) := by
  let t := fun x ↦ phase ξ z x/d^2
  have ht : ContDiff ℝ ∞ t := (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _
  have A (f : X → Y) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (positionAmplitude f z d) :=
    (((envelope_smooth.smul hf).comp ((contDiff_id.sub contDiff_const).const_smul d⁻¹))).const_smul _
  have c := Real.contDiff_cos.comp ht
  have s := Real.contDiff_sin.comp ht
  constructor
  · have eq := funext fun x ↦ (position_rotation ξ a b z d x).1
    rw [eq]
    exact (c.smul (A a ha)).sub (s.smul (A b hb))
  · have eq := funext fun x ↦ (position_rotation ξ a b z d x).2
    rw [eq]
    exact (s.smul (A a ha)).add (c.smul (A b hb))

theorem position_pair_zero (ξ : X →L[ℝ] ℝ) (a b : X → Y) (z : X) (d : ℝ) (x : X)
    (ha : a (offset z d x) = 0) (hb : b (offset z d x) = 0) :
    realPosition ξ a b z d x = 0 ∧ imagPosition ξ a b z d x = 0 := by
  obtain ⟨re,im⟩ := position_rotation ξ a b z d x
  simp only [positionAmplitude,ha,hb,smul_zero,sub_zero,add_zero] at re im
  exact ⟨re,im⟩

end GaussianPrimary

/-- One actual chart installation for a marked primary. The amplitudes
in this input are uncut. The fixed normalized cutoff is applied only
once and is shared by both quadratures. The observed compact set may
be empty or larger than the support. -/
structure FixedGaussianSite (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M] where
  chart : OpenPartialHomeomorph M (E n)
  maximal : chart ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M
  center : E n
  width : {d : ℝ // 0 < d}
  covector : E n →L[ℝ] ℝ
  cutoff : E n → ℝ
  smoothCutoff : ContDiff ℝ ∞ cutoff
  compactCutoff : HasCompactSupport cutoff
  reAmplitude : E n → E (criticalDim n)
  imAmplitude : E n → E (criticalDim n)
  smoothReal : ContDiff ℝ ∞ reAmplitude
  smoothImag : ContDiff ℝ ∞ imAmplitude
  footprintIn : (fun y ↦ center+(width:ℝ) • y) '' tsupport cutoff ⊆ chart.target
  observation : Set (E n)
  compactObservation : IsCompact observation
  observationIn : observation ⊆ chart.target

namespace FixedGaussianSite
variable (S : FixedGaussianSite n M)

def footprint : Set X := (fun y ↦ S.center+(S.width:ℝ) • y) '' tsupport S.cutoff

theorem compact_footprint : IsCompact S.footprint :=
  S.compactCutoff.image (show Continuous (fun y : X ↦ S.center + (S.width:ℝ) • y) by fun_prop)

def physicalBody : Set M := S.chart.symm '' S.footprint

theorem compact_body : IsCompact S.physicalBody :=
  S.compact_footprint.image_of_continuousOn (S.chart.symm.continuousOn.mono S.footprintIn)

theorem body_in : S.physicalBody ⊆ S.chart.source := by
  rintro x ⟨y,hy,rfl⟩
  exact S.chart.map_target (S.footprintIn hy)

def realProfile (y : X) := S.cutoff y • S.reAmplitude y
def imagProfile (y : X) := S.cutoff y • S.imAmplitude y

theorem offset_mem_iff (x : X) :
    offset S.center S.width x ∈ tsupport S.cutoff ↔ x ∈ S.footprint := by
  constructor
  · intro h
    refine ⟨offset S.center S.width x,h,?_⟩
    simp only [offset,smul_smul,mul_inv_cancel₀ S.width.property.ne',one_smul]
    abel
  · rintro ⟨y,hy,rfl⟩
    rwa [offset_centered S.width.property.ne']

def localReal := GaussianPrimary.realPosition S.covector S.realProfile S.imagProfile S.center S.width
def localImag := GaussianPrimary.imagPosition S.covector S.realProfile S.imagProfile S.center S.width

theorem local_smooth : ContDiff ℝ ∞ S.localReal ∧ ContDiff ℝ ∞ S.localImag :=
  positions_smooth _ _ _ _ _ (S.smoothCutoff.smul S.smoothReal) (S.smoothCutoff.smul S.smoothImag)

theorem local_off {x : X} (off : x ∉ S.footprint) : S.localReal x=0 ∧ S.localImag x=0 := by
  have no := (S.offset_mem_iff x).not.mpr off
  exact position_pair_zero _ _ _ _ _ x (by simp [realProfile,image_eq_zero_of_notMem_tsupport no])
    (by simp [imagProfile,image_eq_zero_of_notMem_tsupport no])

theorem local_support : tsupport S.localReal ⊆ S.footprint ∧ tsupport S.localImag ⊆ S.footprint := by
  constructor
  · apply closure_minimal _ S.compact_footprint.isClosed
    intro x nonzero
    exact not_not.mp fun off ↦ nonzero (S.local_off off).1
  · apply closure_minimal _ S.compact_footprint.isClosed
    intro x nonzero
    exact not_not.mp fun off ↦ nonzero (S.local_off off).2

/-- The source-chart indicator gives actual global functions on M. -/
def realPosition : M → Y := S.chart.source.indicator (S.localReal ∘ (S.chart : M → X))
def imagPosition : M → Y := S.chart.source.indicator (S.localImag ∘ (S.chart : M → X))

theorem real_placement :
    ContMDiff IM IY ∞ S.realPosition ∧ tsupport S.realPosition ⊆ S.physicalBody ∧
    ∀ z ∈ S.chart.target, (S.realPosition ∘ (S.chart.symm : X → M)) =ᶠ[𝓝 z] S.localReal := by
  have buffer : closure S.physicalBody ⊆ S.chart.source := by rw [S.compact_body.isClosed.closure_eq]; exact S.body_in
  obtain ⟨smooth,carried,_,native⟩ := CriticalEmbedding.NewBatch09.chartSourceIndicator_contMDiff_of_support_buffer
    S.chart S.maximal S.localReal S.local_smooth.1.contDiffOn S.local_support.1 buffer
  change tsupport S.realPosition ⊆ closure S.physicalBody at carried
  rw [S.compact_body.isClosed.closure_eq] at carried
  exact ⟨smooth,carried,fun z hz ↦ (native z hz).symm⟩

theorem imag_placement :
    ContMDiff IM IY ∞ S.imagPosition ∧ tsupport S.imagPosition ⊆ S.physicalBody ∧
    ∀ z ∈ S.chart.target, (S.imagPosition ∘ (S.chart.symm : X → M)) =ᶠ[𝓝 z] S.localImag := by
  have buffer : closure S.physicalBody ⊆ S.chart.source := by rw [S.compact_body.isClosed.closure_eq]; exact S.body_in
  obtain ⟨smooth,carried,_,native⟩ := CriticalEmbedding.NewBatch09.chartSourceIndicator_contMDiff_of_support_buffer
    S.chart S.maximal S.localImag S.local_smooth.2.contDiffOn S.local_support.2 buffer
  change tsupport S.imagPosition ⊆ closure S.physicalBody at carried
  rw [S.compact_body.isClosed.closure_eq] at carried
  exact ⟨smooth,carried,fun z hz ↦ (native z hz).symm⟩

theorem compact_positions : HasCompactSupport S.realPosition ∧ HasCompactSupport S.imagPosition :=
  ⟨S.compact_body.of_isClosed_subset (isClosed_tsupport _) S.real_placement.2.1,
   S.compact_body.of_isClosed_subset (isClosed_tsupport _) S.imag_placement.2.1⟩

theorem source_off {x : M} (off : x ∉ S.physicalBody) : S.realPosition x=0 ∧ S.imagPosition x=0 :=
  ⟨image_eq_zero_of_notMem_tsupport (fun h ↦ off (S.real_placement.2.1 h)),
   image_eq_zero_of_notMem_tsupport (fun h ↦ off (S.imag_placement.2.1 h))⟩

theorem source_off_germ {x : M} (off : x ∉ S.physicalBody) :
    S.realPosition =ᶠ[𝓝 x] (fun _ ↦ 0) ∧ S.imagPosition =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  have outside : ∀ᶠ y in 𝓝 x, y ∉ S.physicalBody :=
    S.compact_body.isClosed.isOpen_compl.mem_nhds off
  exact ⟨outside.mono (fun _ hy ↦ (S.source_off hy).1),outside.mono (fun _ hy ↦ (S.source_off hy).2)⟩

/-- The same scalar is globalized before the native carrier table is
read. Its agreement set contains the full physical footprint, including
all boundary samples, and the separately indicated observation compact. -/
def localPhase : LocalMaterialPhase n M where
  chart := S.chart
  smoothChart := S.maximal
  domain := S.chart.target
  openDomain := S.chart.open_target
  inChart := Subset.rfl
  body := S.footprint ∪ S.observation
  compactBody := S.compact_footprint.union S.compactObservation
  bodyIn := union_subset S.footprintIn S.observationIn
  phase := GaussianPrimary.phase S.covector S.center
  regular := (S.covector.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn

def materialPhase := (extendMaterialPhase S.localPhase).phase

theorem material_phase_germ {z : X} (inside : z ∈ S.footprint ∪ S.observation) :
    (S.materialPhase ∘ (S.chart.symm : X → M)) =ᶠ[𝓝 z] GaussianPrimary.phase S.covector S.center :=
  ((extendMaterialPhase S.localPhase).body_germ inside).symm

/-- Foreign observers differentiate the real transition in both
quadratures. At points outside the source chart both global fields
are already zero on an open neighborhood. -/
theorem transported_positions (ob : OpenPartialHomeomorph M X) {z : X} (hz : z ∈ ob.target)
    (source : ob.symm z ∈ S.chart.source) :
    let transition := (S.chart : M → X) ∘ (ob.symm : X → M)
    (S.realPosition ∘ (ob.symm : X → M)) =ᶠ[𝓝 z] S.localReal ∘ transition ∧
    (S.imagPosition ∘ (ob.symm : X → M)) =ᶠ[𝓝 z] S.localImag ∘ transition := by
  intro transition
  have inChartNhd := (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).eventually
    (S.chart.open_source.mem_nhds source)
  exact ⟨inChartNhd.mono (fun x hx ↦ indicator_of_mem hx _),inChartNhd.mono (fun x hx ↦ indicator_of_mem hx _)⟩

theorem transported_jets (ob : OpenPartialHomeomorph M X) {z : X} (hz : z ∈ ob.target) (k : ℕ) :
    (ob.symm z ∈ S.physicalBody →
      iteratedFDeriv ℝ k (S.realPosition ∘ (ob.symm : X → M)) z =
        iteratedFDeriv ℝ k (S.localReal ∘ ((S.chart : M → X) ∘ (ob.symm : X → M))) z ∧
      iteratedFDeriv ℝ k (S.imagPosition ∘ (ob.symm : X → M)) z =
        iteratedFDeriv ℝ k (S.localImag ∘ ((S.chart : M → X) ∘ (ob.symm : X → M))) z) ∧
    (ob.symm z ∉ S.physicalBody →
      iteratedFDeriv ℝ k (S.realPosition ∘ (ob.symm : X → M)) z = 0 ∧
      iteratedFDeriv ℝ k (S.imagPosition ∘ (ob.symm : X → M)) z = 0) := by
  constructor
  · intro hit
    obtain ⟨re,im⟩ := S.transported_positions ob hz (S.body_in hit)
    exact ⟨(re.iteratedFDeriv ℝ k).eq_of_nhds,(im.iteratedFDeriv ℝ k).eq_of_nhds⟩
  · intro outside
    have inChartNhd := (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).tendsto
    obtain ⟨re,im⟩ := S.source_off_germ outside
    have killed (f : M → Y) (h : f =ᶠ[𝓝 (ob.symm z)] (fun _ ↦ 0)) :
        iteratedFDeriv ℝ k (f ∘ (ob.symm : X → M)) z = 0 := by
      have g : (f ∘ (ob.symm : X → M)) =ᶠ[𝓝 z] (fun _ ↦ (0:Y)) := h.comp_tendsto inChartNhd
      rw [(g.iteratedFDeriv ℝ k).eq_of_nhds]
      simp only [iteratedFDeriv_fun_zero,Pi.zero_apply]
    exact ⟨killed _ re,killed _ im⟩

end FixedGaussianSite

def fixedGaussianPrimary (material : Θ → FixedGaussianSite n M) : GlobalSamplingPrimary Θ n M where
  realPosition θ := (material θ).realPosition
  imagPosition θ := (material θ).imagPosition
  realSmooth θ := (material θ).real_placement.1
  imagSmooth θ := (material θ).imag_placement.1

section Sample
variable {F : Type*} [MeasurableSpace Θ] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {μ : Measure Θ} {φ : Θ → F} {N : ℕ}
variable (R : PositiveMomentRule μ φ N) (material : Θ → FixedGaussianSite n M)

def primaryRegisterData (other : (ℕ ⊕ ℕ) → Option (LocalMaterialPhase n M)) :
    (ℕ ⊕ ℕ) → Option (LocalMaterialPhase n M)
  | .inl k => if h : k<N then some (material (R.node ⟨k,h⟩)).localPhase else other (.inl k)
  | .inr k => other (.inr k)

def primaryRegisterPhase (other : (ℕ ⊕ ℕ) → Option (LocalMaterialPhase n M)) (l : ℕ ⊕ ℕ) : M → ℝ :=
  optionalMaterialPhase (primaryRegisterData R material other l)

def primaryRegisterWave (later : (ℕ ⊕ ℕ) → ℝ) : (ℕ ⊕ ℕ) → ℝ
  | .inl k => if h : k<N then ((material (R.node ⟨k,h⟩)).width:ℝ)^2 else later (.inl k)
  | .inr k => later (.inr k)

def sampledGaussianWave (i : Fin N) := ((material (R.node i)).width:ℝ)^2

theorem primaryRegisterPhase_properties (other : (ℕ ⊕ ℕ) → Option (LocalMaterialPhase n M)) (l : ℕ ⊕ ℕ) :
    ContMDiff IM 𝓘(ℝ,ℝ) ∞ (primaryRegisterPhase R material other l) ∧ HasCompactSupport (primaryRegisterPhase R material other l) :=
  ⟨optionalMaterialPhase_smooth _,optionalMaterialPhase_compact _⟩

theorem primaryRegisterPhase_at (other : (ℕ ⊕ ℕ) → Option (LocalMaterialPhase n M)) (i : Fin N) :
    primaryRegisterPhase R material other (.inl i.val) = (material (R.node i)).materialPhase := by
  simp [primaryRegisterPhase,primaryRegisterData,i.isLt,optionalMaterialPhase,FixedGaussianSite.materialPhase]

theorem primaryRegisterWave_at (later : (ℕ ⊕ ℕ) → ℝ) (i : Fin N) :
    primaryRegisterWave R material later (.inl i.val) = sampledGaussianWave R material i := by
  simp [primaryRegisterWave,sampledGaussianWave,i.isLt]

def sampledGaussianCarrier (other : (ℕ ⊕ ℕ) → Option (LocalMaterialPhase n M)) (later : (ℕ ⊕ ℕ) → ℝ)
    (e : OpenPartialHomeomorph M X) :
    WeightCarrierTable (R.weightField (fixedGaussianPrimary material) (sampledGaussianWave R material)) :=
  WeightCarrierTable.integer _ sampledPrimaryLabel
    (fun l y ↦ primaryRegisterPhase R material other l (e.symm y)) (primaryRegisterWave R material later)

/-- On the entire open extension buffer, the integer singleton is
exactly the physical carrier with the original wavelength d². -/
theorem sampledGaussianCarrier_source (other : (ℕ ⊕ ℕ) → Option (LocalMaterialPhase n M)) (later : (ℕ ⊕ ℕ) → ℝ)
    (i : Fin N) :
    let S := material (R.node i)
    let B := extendMaterialPhase S.localPhase
    ∀ y ∈ B.buffer, (sampledGaussianCarrier R material other later S.chart).phase i y =
      Complex.exp (((GaussianPrimary.phase S.covector S.center y/(S.width:ℝ)^2:ℝ):ℂ)*Complex.I) := by
  intro S B y hy
  have same : S.materialPhase (S.chart.symm y) = GaussianPrimary.phase S.covector S.center y := B.agrees hy
  change materialIntegerPhase (Finsupp.single (.inl i.val) (1:ℤ))
    (fun l t ↦ primaryRegisterPhase R material other l (S.chart.symm t)) (primaryRegisterWave R material later) y = _
  simp [materialIntegerPhase,primaryRegisterPhase_at,primaryRegisterWave_at,sampledGaussianWave,same,S,
    mul_comm Complex.I]

/-- The extended global family satisfies the two unreweighted support
conditions consumed by PositiveMomentRule.primaryCover. The placement
of a zero-dimension or empty chart requires no distinguished point. -/
theorem fixedGaussian_supports (i : Fin N) :
    let S := material (R.node i)
    IsClosed S.physicalBody ∧
      ∀ x ∉ S.physicalBody, (fixedGaussianPrimary material).realPosition (R.node i) x=0 ∧
        (fixedGaussianPrimary material).imagPosition (R.node i) x=0 :=
  ⟨(material _).compact_body.isClosed,fun _ hx ↦ (material _).source_off hx⟩

theorem correctedGaussian_support (i : Fin N) :
    let W := R.weightField (fixedGaussianPrimary material) (sampledGaussianWave R material)
    let S := material (R.node i)
    tsupport (W.realField i) ⊆ S.physicalBody ∧ tsupport (W.imagField i) ⊆ S.physicalBody := by
  intro W S
  constructor
  · rw [show W.realField i = Real.sqrt (R.weight i) • S.realPosition from R.realField _ _ i]
    exact (tsupport_smul_subset_right (fun _ : M ↦ Real.sqrt (R.weight i)) S.realPosition).trans S.real_placement.2.1
  · rw [show W.imagField i = Real.sqrt (R.weight i) • S.imagPosition from R.imagField _ _ i]
    exact (tsupport_smul_subset_right (fun _ : M ↦ Real.sqrt (R.weight i)) S.imagPosition).trans S.imag_placement.2.1

/-- C's primary support cover is supplied directly by the constructed
positions and their native source charts. Its amplitude loss is zero
and the cardinal bound is the old count fixed before election. -/
def fixedGaussian_primary_cover {«ι» : Type*} [Fintype «ι»] (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (source : Θ → «ι») (chart : ∀ θ, (material θ).chart = site.chart (source θ))
    (m d : ℕ) (K fee : ℝ)
    (cost : SampledPrimaryCosts (fixedLabelCells N) R.indexMass id ((fixedGaussianPrimary material).select R.node)
      (sampledGaussianWave R material) site m d K fee) :
    MixedPrimaryCover site (cost.components (fixedLabelCells N) R.indexMass id ((fixedGaussianPrimary material).select R.node)
      (sampledGaussianWave R material)).selected := by
  refine R.primaryCover (fixedGaussianPrimary material) (sampledGaussianWave R material) site m d cost
    (fun i ↦ source (R.node i)) (fun i ↦ (material (R.node i)).footprint) ?_ ?_
  · intro i
    rw [←chart (R.node i)]
    exact (material _).compact_body.isClosed
  · intro i x off
    rw [←chart (R.node i)] at off
    exact (material _).source_off off

/-- On a common source chart all three placement germs are produced,
including the sign and wavelength of the B integer carrier. No
smooth global positions are supplied as an input. -/
def fixedGaussianPlacements (other : (ℕ ⊕ ℕ) → Option (LocalMaterialPhase n M)) (later : (ℕ ⊕ ℕ) → ℝ)
    (e : OpenPartialHomeomorph M X) (Ω : Set X) (same : ∀ i, (material (R.node i)).chart=e)
    (placed : ∀ i, Ω ⊆ (extendMaterialPhase (material (R.node i)).localPhase).buffer) :
    GaussianPrimaryPlacements R (fixedGaussianPrimary material) (sampledGaussianWave R material)
      e (sampledGaussianCarrier R material other later e) Ω where
  width i := (material (R.node i)).width
  center i := (material (R.node i)).center
  phaseCovector i := (material (R.node i)).covector
  reAmplitude i := (material (R.node i)).realProfile
  imAmplitude i := (material (R.node i)).imagProfile
  reSmooth i := (material _).smoothCutoff.smul (material _).smoothReal
  imSmooth i := (material _).smoothCutoff.smul (material _).smoothImag
  realGerm := by
    intro i x hx
    rw [←same i]
    exact (material _).real_placement.2.2 x ((extendMaterialPhase (material (R.node i)).localPhase).domainIn (placed i hx))
  imagGerm := by
    intro i x hx
    rw [←same i]
    exact (material _).imag_placement.2.2 x ((extendMaterialPhase (material (R.node i)).localPhase).domainIn (placed i hx))
  carrier := by
    intro i x hx
    rw [←same i]
    exact sampledGaussianCarrier_source R material other later i x (placed i hx)

/-- Intersect the finite, late phase buffers only after their marked
sites are elected. This gives an open working region around the full
prescribed compact observation, with no site-wise choice of radii. -/
def fixedGaussianObservation (e : OpenPartialHomeomorph M X) : Set X :=
  e.target ∩ ⋂ i : Fin N, (extendMaterialPhase (material (R.node i)).localPhase).buffer

theorem fixedGaussianObservation_open (e : OpenPartialHomeomorph M X) :
    IsOpen (fixedGaussianObservation R material e) :=
  e.open_target.inter (isOpen_iInter_of_finite fun i ↦ (extendMaterialPhase (material (R.node i)).localPhase).openBuffer)

theorem fixedGaussianObservation_contains (e : OpenPartialHomeomorph M X) (K : Set X) (target : K ⊆ e.target)
    (marked : ∀ i, K ⊆ (material (R.node i)).observation) :
    K ⊆ fixedGaussianObservation R material e := by
  intro x hx
  refine ⟨target hx,mem_iInter.mpr (fun i ↦ ?_)⟩
  apply (extendMaterialPhase (material (R.node i)).localPhase).bodyIn
  exact Or.inr (marked i hx)

/-- A native incoming velocity table for the global marked positions
on the fixed observation. Its slow jets are tested in normalized
offset variables at the actual selected sites. -/
theorem fixedGaussian_native_table (other : (ℕ ⊕ ℕ) → Option (LocalMaterialPhase n M)) (later : (ℕ ⊕ ℕ) → ℝ)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) (same : ∀ i, (material (R.node i)).chart=e)
    (K : Set X) (target : K ⊆ e.target) (marked : ∀ i, K ⊆ (material (R.node i)).observation)
    (k : ℕ) (ell : {t : ℝ // 0 < t}) (C : ℝ) (hc : 0 ≤ C) :
    let slot := fun i ↦ material (R.node i)
    let slow := fun i ↦ gaussianSlowPair (slot i).covector (slot i).realProfile (slot i).imagProfile (slot i).width
    let charge := fun i ↦ Real.sqrt (R.weight i)*((max 1 ((ell:ℝ)/(slot i).width))^k*C)
    (∀ i j, j ≤ k → ∀ x ∈ K, let y := offset (slot i).center (slot i).width x
      ‖iteratedFDeriv ℝ j (fun t ↦ (slow i t).1) y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ j (fun t ↦ (slow i t).2) y‖ ≤ C) →
    FullVelocityJetTable (sampledGaussianCarrier R material other later e) e k ell
      (fixedGaussianObservation R material e) K (Option.elim' 0 charge) := by
  intro slot slow charge paid
  let placement := fixedGaussianPlacements R material other later e (fixedGaussianObservation R material e) same
    (fun i x hx ↦ mem_iInter.mp hx.2 i)
  exact placement.full_table he inter_subset_left k ell K (fixedGaussianObservation_open R material e)
    (fixedGaussianObservation_contains R material e K target marked) C hc paid

/-- Direct Hermitian row of the installed source, evaluated at the actual
spatial observation in its own chart. This connects the very same fields
that entered the velocity table to the Gaussian mean calculation. The
scalar is the corrected mass, while each of its two positions carries
the square root. -/
theorem correctedGaussian_hermitian (i : Fin N) (y u v : X) :
    let S := material (R.node i)
    let x := S.center+(S.width:ℝ) • y
    x ∈ S.chart.target →
      (R.positions (fixedGaussianPrimary material)).chartMean S.chart i x u v =
        R.weight i*GaussianPrimary.kernel S.covector S.realProfile S.imagProfile S.width y u v := by
  intro S x target
  let G := fixedGaussianPrimary material
  have mass := (G.select R.node).chartMean_reweight R.weight (fun i ↦ (R.positive i).le) S.chart i x
  change ((G.select R.node).reweight R.weight).chartMean S.chart i x u v = _
  rw [mass]
  change R.weight i*((1/2:ℝ)*(inner ℝ (weightChartVelocity S.chart S.realPosition x u)
    (weightChartVelocity S.chart S.realPosition x v) + inner ℝ (weightChartVelocity S.chart S.imagPosition x u)
    (weightChartVelocity S.chart S.imagPosition x v))) = _
  have re (p : X) : weightChartVelocity S.chart S.realPosition x p = fderiv ℝ S.localReal x p := by
    unfold weightChartVelocity
    erw [←fderiv_chart_repr_apply S.realPosition S.chart S.maximal target
      (S.real_placement.1.contMDiffAt.mdifferentiableAt (by simp)) p,(S.real_placement.2.2 x target).fderiv_eq (𝕜:=ℝ)]
  have im (p : X) : weightChartVelocity S.chart S.imagPosition x p = fderiv ℝ S.localImag x p := by
    unfold weightChartVelocity
    erw [←fderiv_chart_repr_apply S.imagPosition S.chart S.maximal target
      (S.imag_placement.1.contMDiffAt.mdifferentiableAt (by simp)) p,(S.imag_placement.2.2 x target).fderiv_eq (𝕜:=ℝ)]
  rw [re u,re v,im u,im v]
  exact congrArg (fun h : ℝ ↦ R.weight i*h) (GaussianPrimary.actual_hermitian S.covector S.realProfile S.imagProfile
    S.width.property.ne' S.center y u v ((S.smoothCutoff.smul S.smoothReal).differentiable (by simp) y)
    ((S.smoothCutoff.smul S.smoothImag).differentiable (by simp) y))

end Sample

section UniformProfile
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "T" => (ℝ × P) × X
local notation "Op" => X →L[ℝ] Y

/-- One jointly smooth pair of slow vector operators, on both sides
of width zero. Its fixed offset cutoff is independent of all later
marks and widths. -/
def fixedWindowOperator (χ : X → ℝ) (ξ : P → X →L[ℝ] ℝ) (a b : T → Y) (t : T) : Op × Op :=
  gaussianSlowPair (ξ t.1.2) (fun y ↦ χ y • a (t.1,y)) (fun y ↦ χ y • b (t.1,y)) t.1.1 t.2

set_option synthInstance.maxHeartbeats 350000 in
theorem fixedWindowOperator_smooth (χ : X → ℝ) (ξ : P → X →L[ℝ] ℝ) (a b : T → Y)
    (hχ : ContDiff ℝ ∞ χ) (hξ : ContDiff ℝ ∞ ξ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fixedWindowOperator χ ξ a b) := by
  let amp := fun (f : T → Y) (t : T) ↦ χ t.2 • f t
  have smoothAmp (f : T → Y) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (amp f) := (hχ.comp contDiff_snd).smul hf
  let smulOp : StrongDual ℝ X →L[ℝ] Y →L[ℝ] (X →L[ℝ] Y) := ContinuousLinearMap.smulRightL ℝ X Y
  have smulSmooth := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := StrongDual ℝ X) (F := Y →L[ℝ] (X →L[ℝ] Y)) smulOp
  have attach (ξ₀ : T → StrongDual ℝ X) (hξ₀ : ContDiff ℝ ∞ ξ₀)
      (b₀ : T → Y) (hb₀ : ContDiff ℝ ∞ b₀) :
      ContDiff ℝ ∞ (fun t ↦ (ξ₀ t).smulRight (b₀ t)) := by
    have lifted := smulSmooth.comp hξ₀
    exact lifted.clm_apply hb₀
  let grad := fun (f : T → Y) (t : T) ↦ fderiv ℝ (fun y ↦ amp f (t.1,y)) t.2-(innerSL ℝ t.2).smulRight (amp f t)
  have smoothGrad (f : T → Y) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (grad f) := by
    have family : ContDiff ℝ ∞ (Function.uncurry fun (t : T) (y : X) ↦ amp f (t.1,y)) :=
      (smoothAmp f hf).comp (by fun_prop)
    have slope : ContDiff ℝ ∞ (fun t : T ↦ fderiv ℝ (fun y ↦ amp f (t.1,y)) t.2) :=
      family.fderiv contDiff_snd (by simp)
    have part : ContDiff ℝ ∞ (fun t : T ↦ (innerSL ℝ t.2).smulRight (amp f t)) :=
      attach (fun t ↦ innerSL ℝ t.2)
        ((innerSL ℝ (E := X)).contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : T → X)))
        (amp f) (smoothAmp f hf)
    exact slope.sub part
  have coeff : ContDiff ℝ ∞ (fun t : T ↦ ξ t.1.2) := hξ.comp (contDiff_snd.comp contDiff_fst)
  have rank (f : T → Y) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun t : T ↦ (ξ t.1.2).smulRight (amp f t)) :=
    attach (fun t ↦ ξ t.1.2) coeff (amp f) (smoothAmp f hf)
  have width : ContDiff ℝ ∞ (fun t : T ↦ t.1.1) := contDiff_fst.comp contDiff_fst
  have env := envelope_smooth.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : T → X))
  exact (env.smul ((width.smul (smoothGrad a ha)).sub (rank b hb))).prodMk
    (env.smul ((width.smul (smoothGrad b hb)).add (rank a ha))).neg

private theorem local_profile_off (χ : X → ℝ) (ξ : P → X →L[ℝ] ℝ) (a b : T → Y)
    (s : ℝ × P) {y : X} (outside : y ∉ tsupport χ) :
    (fun z ↦ fixedWindowOperator χ ξ a b (s,z)) =ᶠ[𝓝 y] (fun _ ↦ 0) := by
  have inChartNhd := (isClosed_tsupport χ).isOpen_compl.mem_nhds outside
  filter_upwards [inChartNhd] with z hz
  have killed (f : T → Y) : (fun t ↦ χ t • f (s,t)) =ᶠ[𝓝 z] fun _ ↦ (0:Y) := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with t ht
    change χ t • f (s,t) = (0:Y)
    rw [image_eq_zero_of_notMem_tsupport ht,zero_smul]
  have re := (killed a).fderiv_eq (𝕜:=ℝ)
  have im := (killed b).fderiv_eq (𝕜:=ℝ)
  simp only [fderiv_fun_const,Pi.zero_apply] at re im
  simp [fixedWindowOperator,gaussianSlowPair,re,im,image_eq_zero_of_notMem_tsupport hz]

/-- Prepay all normalized operator rows, in both quadratures, for a
compact set of genuine material shapes and all widths from zero through
the chosen cap. Compactness is used before choosing the later sites.
Outside the fixed offset support all these spatial jets vanish. -/
theorem exists_fixedWindow_native_profile_fee
    (χ : X → ℝ) (ξ : P → X →L[ℝ] ℝ) (a b : T → Y) (hχ : ContDiff ℝ ∞ χ) (support : HasCompactSupport χ)
    (hξ : ContDiff ℝ ∞ ξ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (K : Set P) (compact : IsCompact K) (cap : ℝ) (m : ℕ) :
    ∃ C > 0, ∀ d ∈ Icc (0:ℝ) cap, ∀ p ∈ K, ∀ y : X, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (fun t ↦ (fixedWindowOperator χ ξ a b ((d,p),t)).1) y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ j (fun t ↦ (fixedWindowOperator χ ξ a b ((d,p),t)).2) y‖ ≤ C := by
  let f := fixedWindowOperator χ ξ a b
  let W := (Icc (0:ℝ) cap ×ˢ K) ×ˢ tsupport χ
  have comp : IsCompact W := (isCompact_Icc.prod compact).prod support
  have reg := fixedWindowOperator_smooth χ ξ a b hχ hξ ha hb
  obtain ⟨B,hB,re⟩ := exists_normalized_profile_fee (fun (p : ℝ × P) y ↦ (f (p,y)).1) W comp m
    (fun j _ ↦ (spatial_slice_jet_continuous (fun t ↦ (f t).1) (contDiff_fst.comp reg) j).continuousOn)
  obtain ⟨C,hC,im⟩ := exists_normalized_profile_fee (fun (p : ℝ × P) y ↦ (f (p,y)).2) W comp m
    (fun j _ ↦ (spatial_slice_jet_continuous (fun t ↦ (f t).2) (contDiff_snd.comp reg) j).continuousOn)
  refine ⟨max B C,lt_of_lt_of_le hB (le_max_left _ _),?_⟩
  intro d hd p hp y j hj
  by_cases inside : y ∈ tsupport χ
  · have seen : ((d,p),y) ∈ W := ⟨⟨hd,hp⟩,inside⟩
    exact ⟨(re (d,p) y seen j hj).trans (le_max_left _ _),(im (d,p) y seen j hj).trans (le_max_right _ _)⟩
  · have van := local_profile_off χ ξ a b (d,p) inside
    have zero (L : (Op × Op) →L[ℝ] Op) :
        iteratedFDeriv ℝ j (fun t ↦ L (f ((d,p),t))) y = 0 := by
      have eq : (fun t ↦ L (f ((d,p),t))) =ᶠ[𝓝 y] fun _ ↦ (0:Op) :=
        van.mono fun t ht ↦ by
          change L (f ((d,p),t)) = 0
          rw [show f ((d,p),t)=0 from ht,map_zero]
      rw [(eq.iteratedFDeriv ℝ j).eq_of_nhds]
      simp only [iteratedFDeriv_fun_zero,Pi.zero_apply]
    have rv := zero (ContinuousLinearMap.fst ℝ Op Op)
    have iv := zero (ContinuousLinearMap.snd ℝ Op Op)
    change iteratedFDeriv ℝ j (fun t ↦ (f ((d,p),t)).1) y = 0 at rv
    change iteratedFDeriv ℝ j (fun t ↦ (f ((d,p),t)).2) y = 0 at iv
    change ‖iteratedFDeriv ℝ j (fun t ↦ (f ((d,p),t)).1) y‖ ≤ _ ∧ ‖iteratedFDeriv ℝ j (fun t ↦ (f ((d,p),t)).2) y‖ ≤ _
    rw [rv,iv,norm_zero]
    exact ⟨hB.le.trans (le_max_left _ _),hC.le.trans (le_max_right _ _)⟩

end UniformProfile

section ActualMenu
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "T" => (ℝ × P) × X

/-- Install one point of a fixed jointly smooth family on a prescribed
native chart. Its source support and its observation compact are the
only geometric inclusions required for the extension. -/
def fixedWindowGaussianSite (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (z : X) (d : {t : ℝ // 0 < t}) (p : P) (χ : X → ℝ) (ξ : P → X →L[ℝ] ℝ)
    (a b : T → Y) (hχ : ContDiff ℝ ∞ χ) (support : HasCompactSupport χ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (placement : (fun y ↦ z+(d:ℝ) • y) '' tsupport χ ⊆ e.target)
    (K : Set X) (hK : IsCompact K) (inside : K ⊆ e.target) : FixedGaussianSite n M where
  chart := e
  maximal := he
  center := z
  width := d
  covector := ξ p
  cutoff := χ
  smoothCutoff := hχ
  compactCutoff := support
  reAmplitude := fun y ↦ a (((d:ℝ),p),y)
  imAmplitude := fun y ↦ b (((d:ℝ),p),y)
  smoothReal := ha.comp (contDiff_const.prodMk contDiff_id)
  smoothImag := hb.comp (contDiff_const.prodMk contDiff_id)
  footprintIn := placement
  observation := K
  compactObservation := hK
  observationIn := inside

variable {σ Θ : Type*} [Fintype σ] [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
  [CompactSpace Θ] [Nonempty Θ]

/-- The closed fixed-window construction. The normalized source fee,
node count, and open strata precede all spectral tests. After a good
tuple is chosen, the chart, individual centers, positive widths and
observation scale may be specified. Both global positions are built
from the prescribed chart. The actual slow table and polynomial
identities use exactly that same corrected tuple. -/
theorem exists_fixed_window_polynomial_gaussian_table
    (χ : X → ℝ) (ξ : P → X →L[ℝ] ℝ) (a b : T → Y)
    (hχ : ContDiff ℝ ∞ χ) (support : HasCompactSupport χ) (hξ : ContDiff ℝ ∞ ξ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (shapes : Set P) (compactShapes : IsCompact shapes) (cap : ℝ) (m : ℕ)
    (μ : Measure Θ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] (coords : Θ → σ → ℝ) (coord : Continuous coords)
    (lo hi : σ → ℝ) (width : ∀ j, lo j < hi j)
    (box : Set.pi univ (fun j ↦ Ioo (lo j) (hi j)) ⊆ range coords) (order : ℕ) :
    ∃ C > 0, ∃ (N : ℕ) (stratum : Fin N → Set Θ), 0 < N ∧ (∀ i, IsOpen (stratum i) ∧ (stratum i).Nonempty) ∧
    ∀ (I : Type*) [Fintype I] (test : I → Θ → ℝ) (price : I → ℝ), (∀ i, 0 ≤ price i) →
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ i, μ (spectralFailure (test i) ε) ≤ ENNReal.ofReal (price i*ε)) →
    ∃ ε > 0, ε ≤ 1 ∧ ∃ R : PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent (σ:=σ) order) coords) N,
      (∀ i, R.node i ∈ stratum i) ∧ (∀ i l, SpectralSeparated (test l (R.node i)) ε) ∧
      (∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ order →
        ∑ i, R.weight i*MvPolynomial.eval (coords (R.node i)) p = ∫ θ, MvPolynomial.eval (coords θ) p ∂μ) ∧
      ∀ (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) (z : Θ → X)
        (d : Θ → {t : ℝ // 0 < t}) (p : Θ → P), (∀ θ, (d θ:ℝ) ≤ cap) → (∀ θ, p θ ∈ shapes) →
      ∀ (fit : ∀ θ, (fun y ↦ z θ+(d θ:ℝ) • y) '' tsupport χ ⊆ e.target)
        (K : Set X) (compactK : IsCompact K) (inside : K ⊆ e.target),
      let S := fun θ ↦ fixedWindowGaussianSite e he (z θ) (d θ) (p θ) χ ξ a b hχ support ha hb (fit θ) K compactK inside
      let G := fixedGaussianPrimary S
      let W := R.weightField G (sampledGaussianWave R S)
      (∀ i : Fin N, tsupport (W.realField i) ⊆ (S (R.node i)).physicalBody ∧
        tsupport (W.imagField i) ⊆ (S (R.node i)).physicalBody) ∧
      ∀ (other : (ℕ ⊕ ℕ) → Option (LocalMaterialPhase n M)) (later : (ℕ ⊕ ℕ) → ℝ) (ell : {t : ℝ // 0 < t}),
      let charge := fun i ↦ Real.sqrt (R.weight i)*((max 1 ((ell:ℝ)/(d (R.node i))))^m*C)
      FullVelocityJetTable (sampledGaussianCarrier R S other later e) e m ell (fixedGaussianObservation R S e) K
        (Option.elim' 0 charge) := by
  obtain ⟨C,positive,paid⟩ := exists_fixedWindow_native_profile_fee χ ξ a b hχ support hξ ha hb shapes compactShapes cap m
  obtain ⟨N,hN,stratum,openS,chooseRule⟩ := exists_fixed_polynomial_spectral_rule μ coords coord lo hi width box order
  refine ⟨C,positive,N,stratum,hN,openS,?_⟩
  intro I inst test price hprice bound
  obtain ⟨ε,he,he1,R,node,good,exactRow⟩ := chooseRule I test price hprice bound
  refine ⟨ε,he,he1,R,node,good,fun p hp ↦ exactRow p (polynomialPrecision_of_totalDegree order p hp),?_⟩
  intro e he z d p small held fit K compactK inside S G W
  refine ⟨correctedGaussian_support R S,?_⟩
  intro other later ell charge
  apply fixedGaussian_native_table R S other later e he (fun _ ↦ rfl) K inside (fun _ ↦ Subset.rfl) m ell C positive.le
  intro i k hk x hx
  exact paid (d (R.node i)) ⟨(d _).property.le,small _⟩ (p (R.node i)) (held _) _ k hk

end ActualMenu

section Foreign
variable {F : Type*} [MeasurableSpace Θ] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {μ : Measure Θ} {φ : Θ → F} {N : ℕ}
variable (R : PositiveMomentRule μ φ N) (material : Θ → FixedGaussianSite n M)
  (other : (ℕ ⊕ ℕ) → Option (LocalMaterialPhase n M)) (later : (ℕ ⊕ ℕ) → ℝ)
local notation "tab" => sampledGaussianCarrier R material other later
local notation "Gₚ" => fixedGaussianPrimary material
local notation "waveₚ" => sampledGaussianWave R material

private theorem fixed_carrier_transition (i : Fin N) (e ob : OpenPartialHomeomorph M X) (z : X) (source : ob.symm z ∈ e.source) :
    (tab ob).phase i z = (tab e).phase i (e (ob.symm z)) := by
  change materialIntegerPhase (sampledPrimaryLabel i) (fun l y ↦ primaryRegisterPhase R material other l (ob.symm y))
    (primaryRegisterWave R material later) z = materialIntegerPhase (sampledPrimaryLabel i)
    (fun l y ↦ primaryRegisterPhase R material other l (e.symm y)) (primaryRegisterWave R material later) (e (ob.symm z))
  unfold materialIntegerPhase
  simp only [e.left_inv source]

/-- The old velocity is a one-form in the chart argument. Both returned
operators compose with the actual chart Jacobian. The phasor is the
same global integer character on the two charts. -/
theorem fixedGaussian_velocity_transition (i : Fin N) (e ob : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (hob : ob ∈ maximalAtlas IM ∞ M) (z : X)
    (seen : z ∈ ob.target) (source : ob.symm z ∈ e.source) :
    let T := (e : M → X) ∘ (ob.symm : X → M)
    let atSource := fullIntegerVelocityOperators (tab e) e (T z) (some i)
    fullIntegerVelocityOperators (tab ob) ob z (some i) =
      (atSource.1.comp (fderiv ℝ T z),atSource.2.comp (fderiv ℝ T z)) := by
  intro T atSource
  let W := R.weightField Gₚ waveₚ
  let carrier := ((tab e).phase i (T z))⁻¹
  have ph : (tab ob).phase i z = (tab e).phase i (T z) := fixed_carrier_transition R material other later i e ob z source
  have re := weightChartVelocity_chart_transition e ob he hob (W.realField i) z
  have im := weightChartVelocity_chart_transition e ob he hob (W.imagField i) z
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro u
    change (((tab ob).phase i z)⁻¹).re • weightChartVelocity ob (W.realField i) z u-
      (((tab ob).phase i z)⁻¹).im • weightChartVelocity ob (W.imagField i) z u =
      carrier.re • weightChartVelocity e (W.realField i) (T z) (fderiv ℝ T z u)-
      carrier.im • weightChartVelocity e (W.imagField i) (T z) (fderiv ℝ T z u)
    rw [ph,re u seen source,im u seen source]
  · apply ContinuousLinearMap.ext
    intro u
    change (-(((tab ob).phase i z)⁻¹).im) • weightChartVelocity ob (W.realField i) z u-
      (((tab ob).phase i z)⁻¹).re • weightChartVelocity ob (W.imagField i) z u =
      (-carrier.im) • weightChartVelocity e (W.realField i) (T z) (fderiv ℝ T z u)-
      carrier.re • weightChartVelocity e (W.imagField i) (T z) (fderiv ℝ T z u)
    rw [ph,re u seen source,im u seen source]

/-- A germ of the full slow table in an arbitrary maximal observing
chart. This statement allows every old mode to have a different source
chart. A boundary point of the compact physical support remains on the
open phase buffer where all derivatives agree. -/
theorem fixedGaussian_observed_velocity_germ (i : Fin N) (ob : OpenPartialHomeomorph M X)
    (hob : ob ∈ maximalAtlas IM ∞ M) (z : X) (seen : z ∈ ob.target) :
    let S := material (R.node i)
    let T := (S.chart : M → X) ∘ (ob.symm : X → M)
    let native := gaussianSlowPair S.covector S.realProfile S.imagProfile S.width
    let A := fun y ↦ fullIntegerVelocityOperators (tab ob) ob y (some i)
    (ob.symm z ∈ S.physicalBody →
      A =ᶠ[𝓝 z] fun x ↦ let atPoint := native (offset S.center S.width (T x))
        ((Real.sqrt (R.weight i) • atPoint.1).comp (fderiv ℝ T x),(Real.sqrt (R.weight i) • atPoint.2).comp (fderiv ℝ T x))) ∧
    (ob.symm z ∉ S.physicalBody → A =ᶠ[𝓝 z] fun _ ↦ 0) := by
  intro S T native A
  have obs := ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds seen)
  constructor
  · intro active
    have source := S.body_in active
    have center : T z ∈ S.footprint := by
      obtain ⟨x,hx,back⟩ := active
      change S.chart (ob.symm z) ∈ S.footprint
      rw [←back,S.chart.right_inv (S.footprintIn hx)]
      exact hx
    let extension := extendMaterialPhase S.localPhase
    have cont : ContinuousAt T z := (S.chart.continuousOn.continuousAt (S.chart.open_source.mem_nhds source)).comp obs
    have buffer := cont.eventually (extension.openBuffer.mem_nhds (extension.bodyIn (Or.inl center)))
    filter_upwards [ob.open_target.mem_nhds seen,obs.eventually (S.chart.open_source.mem_nhds source),buffer] with x hx hs hbuf
    have changeChart := fixedGaussian_velocity_transition R material other later i S.chart ob S.maximal hob x hx hs
    dsimp only [A]
    rw [changeChart]
    let y := offset S.center S.width (T x)
    have same : S.center+(S.width:ℝ) • y = T x := by
      dsimp only [y,offset]; rw [smul_smul,mul_inv_cancel₀ S.width.property.ne',one_smul] <;> abel
    have hit := S.chart.map_source hs
    have original := R.gaussian_full_velocities Gₚ waveₚ S.chart S.maximal (tab S.chart) i S.covector S.realProfile
      S.imagProfile S.width S.width.property.ne' S.center y (by rw [same]; exact hit)
      (by rw [same]; exact S.real_placement.2.2 _ hit) (by rw [same]; exact S.imag_placement.2.2 _ hit)
      ((S.smoothCutoff.smul S.smoothReal).differentiable (by simp) y) ((S.smoothCutoff.smul S.smoothImag).differentiable (by simp) y)
      (by rw [same]; exact sampledGaussianCarrier_source R material other later i _ hbuf)
    rw [same] at original
    erw [original]
  · intro outside
    let W := R.weightField Gₚ waveₚ
    have gone := correctedGaussian_support R material i
    have reg (U : M → Y) (smooth : ContMDiff IM IY ∞ U) (carried : tsupport U ⊆ S.physicalBody)
        (x : X) (hx : x ∈ ob.target) (off : ob.symm x ∉ S.physicalBody) :
        ∀ u, weightChartVelocity ob U x u = 0 := by
      have nx := (isClosed_tsupport U).isOpen_compl.mem_nhds (fun h ↦ off (carried h))
      have killed : (U ∘ (ob.symm : X → M)) =ᶠ[𝓝 x] (fun _ ↦ (0:Y)) :=
        ((ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hx)).eventually nx).mono
          fun y hy ↦ (show U (ob.symm y) = 0 from image_eq_zero_of_notMem_tsupport hy)
      intro u
      have zero := killed.fderiv_eq (𝕜:=ℝ)
      simp only [fderiv_fun_const] at zero
      exact (fderiv_chart_repr_apply U ob hob hx (smooth.contMDiffAt.mdifferentiableAt (by simp)) u).symm.trans
        (congrArg (fun L : X →L[ℝ] Y ↦ L u) zero)
    filter_upwards [ob.open_target.mem_nhds seen,obs.eventually (S.compact_body.isClosed.isOpen_compl.mem_nhds outside)] with x hx off
    have vr := reg (W.realField i) (W.realSmooth i) gone.1 x hx off
    have vi := reg (W.imagField i) (by
      change ContMDiff IM IY ∞ ((R.weightField Gₚ waveₚ).imagField i)
      rw [R.imagField]
      exact (show ContDiff ℝ ∞ (fun v : Y ↦ Real.sqrt (R.weight i) • v) from contDiff_id.const_smul _).contMDiff.comp
        ((fixedGaussianPrimary material).imagSmooth (R.node i))) gone.2 x hx off
    let η := ((tab ob).phase i x)⁻¹
    apply Prod.ext
    · apply ContinuousLinearMap.ext
      intro u
      change η.re • weightChartVelocity ob (W.realField i) x u-η.im • weightChartVelocity ob (W.imagField i) x u=0
      rw [vr,vi,smul_zero,smul_zero,sub_zero]
    · apply ContinuousLinearMap.ext
      intro u
      change (-η.im) • weightChartVelocity ob (W.realField i) x u-η.re • weightChartVelocity ob (W.imagField i) x u=0
      rw [vr,vi,smul_zero,smul_zero,sub_zero]

end Foreign
end CriticalEmbedding.Endpoint
end
