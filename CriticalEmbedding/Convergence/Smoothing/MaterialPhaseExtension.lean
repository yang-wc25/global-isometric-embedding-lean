import CriticalEmbedding.Convergence.ManifoldScalarSmoothing
import CriticalEmbedding.NewBatch09.Normal.PhysicalChartExtension

/-! Compact scalar extensions retain the original phase on an open buffer,
including all native and transported derivatives. Empty bodies are allowed. -/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence
open Smoothing

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Extend a local scalar with a genuine compact buffer. The original
phase is retained on an open set containing the specified compact body. -/
theorem exists_material_scalar_extension (e : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (O K : Set X) (openO : IsOpen O)
    (inChart : O ⊆ e.target) (compactK : IsCompact K) (inside : K ⊆ O)
    (φ : X → ℝ) (regular : ContDiffOn ℝ ∞ φ O) :
    ∃ (Φ : M → ℝ) (V : Set X), ContMDiff IM IR ∞ Φ ∧ HasCompactSupport Φ ∧
      IsOpen V ∧ K ⊆ V ∧ V ⊆ O ∧ EqOn (Φ ∘ (e.symm : X → M)) φ V := by
  classical
  obtain ⟨θ,W,smoothθ,compactθ,supportθ,_,openW,bodyW,oneW⟩ :=
    exists_buffer_cutoff compactK openO inside
  let f : X → ℝ := fun z ↦ θ z • φ z
  have supportF : tsupport f ⊆ tsupport θ := tsupport_smul_subset_left θ φ
  have smoothF : ContDiff ℝ ∞ f := by
    apply contMDiff_iff_contDiff.mp
    apply contMDiff_of_tsupport
    intro z hz
    have hzO := supportθ (supportF hz)
    exact smoothθ.contMDiff.contMDiffAt.smul
      (regular.contDiffAt (openO.mem_nhds hzO)).contMDiffAt
  have compactImage : IsCompact (e.symm '' tsupport θ) :=
    compactθ.image_of_continuousOn (e.symm.continuousOn.mono (supportθ.trans inChart))
  have imageIn : e.symm '' tsupport θ ⊆ e.source := by
    rintro x ⟨z,hz,rfl⟩
    exact e.map_target (inChart (supportθ hz))
  have buffer : closure (e.symm '' tsupport θ) ⊆ e.source := by
    rw [compactImage.isClosed.closure_eq]
    exact imageIn
  let Φ : M → ℝ := e.source.indicator (f ∘ (e : M → X))
  obtain ⟨smoothΦ,supportΦ,_,same⟩ :=
    NewBatch09.chartSourceIndicator_contMDiff_of_support_buffer e he f
      smoothF.contDiffOn supportF buffer
  have compactΦ : HasCompactSupport Φ := by
    apply compactImage.of_isClosed_subset (isClosed_tsupport Φ)
    simpa only [compactImage.isClosed.closure_eq] using supportΦ
  refine ⟨Φ,W ∩ O,smoothΦ,compactΦ,openW.inter openO,
    fun z hz ↦ ⟨bodyW hz,inside hz⟩,inter_subset_right,?_⟩
  intro z hz
  change Φ (e.symm z) = φ z
  have native := (same z (inChart hz.2)).eq_of_nhds
  change f z = Φ (e.symm z) at native
  rw [← native]
  simp only [f,oneW hz.1,one_smul]

/-- The data of one original scalar phase. Its body is the actual region
whose values and derivatives must survive globalization. -/
structure LocalMaterialPhase (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (E n) M] where
  chart : OpenPartialHomeomorph M (E n)
  smoothChart : chart ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M
  domain : Set (E n)
  openDomain : IsOpen domain
  inChart : domain ⊆ chart.target
  body : Set (E n)
  compactBody : IsCompact body
  bodyIn : body ⊆ domain
  phase : E n → ℝ
  regular : ContDiffOn ℝ ∞ phase domain

/-- This records the scalar produced by the extension, together with
the actual open set on which it is the original phase. -/
structure MaterialPhaseExtension («D» : LocalMaterialPhase n M) where
  phase : M → ℝ
  smooth : ContMDiff IM IR ∞ phase
  compact : HasCompactSupport phase
  buffer : Set X
  openBuffer : IsOpen buffer
  bodyIn : «D».body ⊆ buffer
  domainIn : buffer ⊆ «D».domain
  agrees : EqOn (phase ∘ («D».chart.symm : X → M)) «D».phase buffer

theorem nonempty_materialPhaseExtension («D» : LocalMaterialPhase n M) :
    Nonempty (MaterialPhaseExtension «D») := by
  obtain ⟨Φ,V,smooth,compact,openV,body,inside,same⟩ :=
    exists_material_scalar_extension «D».chart «D».smoothChart «D».domain «D».body
      «D».openDomain «D».inChart «D».compactBody «D».bodyIn «D».phase «D».regular
  exact ⟨⟨Φ,smooth,compact,V,openV,body,inside,same⟩⟩

def extendMaterialPhase («D» : LocalMaterialPhase n M) : MaterialPhaseExtension «D» :=
  Classical.choice (nonempty_materialPhaseExtension «D»)

namespace MaterialPhaseExtension
variable {«D» : LocalMaterialPhase n M} (P : MaterialPhaseExtension «D»)

theorem native_germ {z : X} (hz : z ∈ P.buffer) :
    «D».phase =ᶠ[𝓝 z] P.phase ∘ («D».chart.symm : X → M) :=
  (P.agrees.eventuallyEq_of_mem (P.openBuffer.mem_nhds hz)).symm

theorem body_germ {z : X} (hz : z ∈ «D».body) :
    «D».phase =ᶠ[𝓝 z] P.phase ∘ («D».chart.symm : X → M) :=
  P.native_germ (P.bodyIn hz)

theorem native_value {z : X} (hz : z ∈ «D».body) :
    P.phase («D».chart.symm z) = «D».phase z := (P.body_germ hz).eq_of_nhds.symm

theorem physical_value {x : M} (hx : x ∈ «D».chart.source) (body : «D».chart x ∈ «D».body) :
    P.phase x = «D».phase («D».chart x) := by
  simpa only [«D».chart.left_inv hx] using P.native_value body

/-- Every derivative, including the value, is the derivative of the
original local function. There is no change of width or derivative price. -/
theorem native_jets {z : X} (hz : z ∈ «D».body) (k : ℕ) :
    iteratedFDeriv ℝ k (P.phase ∘ («D».chart.symm : X → M)) z =
      iteratedFDeriv ℝ k «D».phase z :=
  ((P.body_germ hz).iteratedFDeriv ℝ k).eq_of_nhds.symm

theorem native_derivative {z : X} (hz : z ∈ «D».body) :
    fderiv ℝ (P.phase ∘ («D».chart.symm : X → M)) z = fderiv ℝ «D».phase z :=
  (P.body_germ hz).fderiv_eq.symm

/-- An observer reads the original phase through the true source-chart
transition. Its pullback agrees as a germ with the global scalar. -/
theorem observed_germ (e : OpenPartialHomeomorph M X) {z : X} (hz : z ∈ e.target)
    (hit : e.symm z ∈ «D».chart.source) (body : «D».chart (e.symm z) ∈ «D».body) :
    (fun y ↦ «D».phase («D».chart (e.symm y))) =ᶠ[𝓝 z]
      P.phase ∘ (e.symm : X → M) := by
  have obs : ContinuousAt (e.symm : X → M) z :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hz)
  have source : ContinuousAt («D».chart : M → X) (e.symm z) :=
    «D».chart.continuousOn.continuousAt («D».chart.open_source.mem_nhds hit)
  have same := (P.body_germ body).comp_tendsto (source.comp obs).tendsto
  filter_upwards [same,obs.eventually («D».chart.open_source.mem_nhds hit)] with y hy hySource
  simpa only [Function.comp_apply,«D».chart.left_inv hySource] using hy

theorem observed_jets (e : OpenPartialHomeomorph M X) {z : X} (hz : z ∈ e.target)
    (hit : e.symm z ∈ «D».chart.source) (body : «D».chart (e.symm z) ∈ «D».body) (k : ℕ) :
    iteratedFDeriv ℝ k (P.phase ∘ (e.symm : X → M)) z =
      iteratedFDeriv ℝ k (fun y ↦ «D».phase («D».chart (e.symm y))) z :=
  ((P.observed_germ e hz hit body).iteratedFDeriv ℝ k).eq_of_nhds.symm


end MaterialPhaseExtension

#print axioms exists_material_scalar_extension
#print axioms MaterialPhaseExtension.observed_jets

end CriticalEmbedding.Convergence
end
