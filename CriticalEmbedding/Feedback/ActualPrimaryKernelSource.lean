import CriticalEmbedding.Feedback.ActualPrimaryProjection
import CriticalEmbedding.Feedback.JoinedSlots

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Convergence Convergence.Smoothing
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils.P04
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Letter" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Letter n M
local notation "Site" => MixedPhysicalSite Letter L n M
local notation "Pos" => {t : ℝ // 0 < t}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

/-- The seed is the actual doubled source on the fixed kernel at the
lattice center. The moving metric projection and the factor one half
are retained. Its support and every source plateau are transported by
the same affine map. -/
abbrev RegisteredActualDoubleKernelSource (site : Site) (o : L)
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)}
    {N₁ : NormalMeanChart S h site.reference (site.chart o) site.σ} {yc : X}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin W.weight.count) (mask : M → ℝ) (c : X) (d : Pos) : Prop :=
    let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let chart := site.chart o
    let source := chart.target.indicator (mask ∘ (chart.symm : X → M))
    let ka := W.carriers (actual.phase o) (actual.wavelength o)
    let label := Finsupp.single (Sum.inl slot.val : Letter) (2:ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart label 0 source
    let K := (N₁.row c).ker
    let re := (ContinuousLinearMap.compL ℝ K ℝ ℂ) Complex.ofRealCLM
    let im := (ContinuousLinearMap.compL ℝ K ℝ ℂ) (Complex.I • Complex.ofRealCLM)
    let x := fun y : X => c+(d:ℝ) • y
    ∃ r s : SchwartzMap X (StrongDual ℝ K),
      (∀ y (q : K),
        let v := metricKernelProjection (N₁.metric (x y)) (N₁.row (x y)) q.val
        r y q = rows.1 (x y) v/2 ∧ s y q = rows.2 (x y) v/2) ∧
      let seed := SchwartzMap.postcompCLM re r + SchwartzMap.postcompCLM im s
      (∀ y (q : K),
        let v := metricKernelProjection (N₁.metric (x y)) (N₁.row (x y)) q.val
        seed y q = ((rows.1 (x y) v : ℂ)+Complex.I*(rows.2 (x y) v : ℂ))/2) ∧
      tsupport seed ⊆ x ⁻¹' tsupport source ∧
      ∀ θ : X → ℝ, (∀ z ∈ tsupport source, θ z = 1) →
        ∀ y, θ (x y) • seed y = seed y

/-- The actual sampled primary supplies smooth phases on the owner's
packet. The existing full-kernel source construction then applies to
the transported mask, with no zero-source premise. -/
theorem registered_actual_primary_kernel_source (site : Site) (o : L)
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)}
    {N₁ : NormalMeanChart S h site.reference (site.chart o) site.σ} {yc : X}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (named : W.label = sampledPrimaryLabel)
    (imag : ∀ a, ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ (W.weight.imagField a))
    (slot : Fin W.weight.count) (mask : M → ℝ) (c : X) (d : Pos) :
    let source := (site.chart o).target.indicator (mask ∘ ((site.chart o).symm : X → M))
    ContDiff ℝ ∞ source → HasCompactSupport source →
    tsupport source ⊆ P.window ∩ (site.chart o).target →
    RegisteredActualDoubleKernelSource site o P W src other wave slot mask c d := by
  classical
  intro source smooth compact sub
  unfold RegisteredActualDoubleKernelSource
  intro actual chart source₀ ka label rows K re im x
  let φ := actual.phase o
  let ω := actual.wavelength o
  let tab := WeightCarrierTable.integer W.weight W.label φ ω
  let Ω := P.window ∩ chart.target
  have he : chart ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have phaseSmooth (a : Fin W.weight.count) : ContDiffOn ℝ ∞ (φ (.inl a.val)) Ω := by
    intro z hz
    change ContDiffWithinAt ℝ ∞ (chargedPhaseRegister src other (.inl a.val) ∘
      (chart.symm : X → M)) Ω z
    simp only [chargedPhaseRegister,dif_pos a.isLt]
    exact ((((src a).extension.smooth _).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas he hz.2)).contDiffAt).contDiffWithinAt
  have regular (a : Fin W.weight.count) : ContDiffOn ℝ ∞ (tab.phase a) Ω := by
    have one : tab.phase a = fun z =>
        Complex.exp (Complex.I*((φ (.inl a.val) z/ω (.inl a.val):ℝ):ℂ)) := by
      funext z
      change materialIntegerPhase (W.label a) φ ω z = _
      rw [named]
      simp [sampledPrimaryLabel,materialIntegerPhase]
    rw [one]
    exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((phaseSmooth a).div_const _))).cexp
  obtain ⟨r,s,readRows⟩ := P.quartic_full_kernel_source c he ka ka ka
    imag imag imag regular regular regular source smooth compact sub
    (Sum.inl slot.val : Letter) 2 0 (d:ℝ) d.property
  refine ⟨r,s,readRows,?_⟩
  intro seed
  have readSeed (y : X) (q : K) :
      let v := metricKernelProjection (N₁.metric (x y)) (N₁.row (x y)) q.val
      seed y q = ((rows.1 (x y) v : ℂ)+Complex.I*(rows.2 (x y) v : ℂ))/2 := by
    intro v
    change (r y q : ℂ)+Complex.I*(s y q : ℂ) = _
    rw [(readRows y q).1,(readRows y q).2]
    push_cast
    ring
  have zero (y : X) (outside : x y ∉ tsupport source₀) : seed y = 0 := by
    have vanished : source₀ (x y) = 0 := image_eq_zero_of_notMem_tsupport outside
    apply ContinuousLinearMap.ext
    intro q
    rw [readSeed]
    simp [rows,quarticFoldedSourceRows,vanished]
  have supported : tsupport seed ⊆ x ⁻¹' tsupport source₀ := by
    have affine : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul (d:ℝ))
    apply closure_minimal _ ((isClosed_tsupport source₀).preimage affine.continuous)
    intro y hy
    by_contra outside
    exact hy (zero y outside)
  refine ⟨readSeed,supported,?_⟩
  intro θ flat y
  by_cases inside : x y ∈ tsupport source₀
  · rw [flat _ inside,one_smul]
  · rw [zero y inside,smul_zero]

#print axioms registered_actual_primary_kernel_source

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
