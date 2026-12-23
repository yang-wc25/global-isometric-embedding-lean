import CriticalEmbedding.Feedback.Neon2TwoPartitionWidePhase

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric Matrix Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Stress CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SprayComparison
open CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint.UniformEndpoint
open CriticalEmbedding.Coefficients.AngularPolynomial
open CriticalEmbedding.Coefficients.FlagStarRows.HeldHomotopy
open CriticalEmbedding.Coefficients.FlagStarRows.KernelTransport
open CriticalEmbedding.Coefficients.FlagStarRows.FrozenNormal
open CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction
open CriticalEmbedding.Coefficients.FlagStarRows.EnlargedEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.PolynomialEndpoint
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.PhysicalRegister
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.BaselineBlocks
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Incidence.ActualCopies
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.FundedInertia CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.PulseStageMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open scoped AtlasParameterInstances

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

universe u v

/-! ## Section 1: Wide-Body Phase Extension & Two-Register Maps -/

/-! ## Section 2: Two-Partition Closed-Ball Phase Jets & Union-Palette `MaterialGridCarrierSource` -/

section FullDomainRescaling

open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation.FirstJetClass
open CriticalEmbedding.Installation.PolarGap
variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [CompactSpace M] [Fintype L]
  {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {idx : L}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

-- The normalized derivative and second derivative on the full chart.
private theorem transport_chart_divided_jets :
    let e := site.chart idx
    let F := site.reference ∘ (e.symm:Model→M)
    let B := site.G ∘ (e.symm:Model→M)
    ∀ z∈e.target, firstJetNormal (fderiv ℝ B z)=firstJetNormal (fderiv ℝ F z) ∧
      ∀ u v,fderiv ℝ (fderiv ℝ B) z u v=(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z u v := by
  intro e F B
  have atlas : e∈IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart idx) (site.center idx) site.scale
  have smooth : ContDiffOn ℝ ∞ F e.target := fun y hy =>
    (((site.smooth (e.symm y)).comp y
      (contMDiffAt_symm_of_mem_maximalAtlas atlas hy)).contDiffAt).contDiffWithinAt
  have diff := smooth.fderiv_of_isOpen e.open_target (m:=∞) (by simp)
  have first : EqOn (fderiv ℝ B) (fun y=>(site.scale:ℝ)⁻¹ • fderiv ℝ F y) e.target := by
    intro y hy
    have hd := ((smooth.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.const_smul ((site.scale:ℝ)⁻¹)).fderiv
  intro z hz
  have hd := ((diff.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have second : fderiv ℝ (fderiv ℝ B) z=(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z :=
    ((first.eventuallyEq_of_mem (e.open_target.mem_nhds hz)).fderiv_eq).trans
      (hd.const_smul ((site.scale:ℝ)⁻¹)).fderiv
  refine ⟨?_, fun u v => by
    rw [second, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply]⟩
  unfold firstJetNormal
  congr 1
  rw [first hz]
  ext w
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(site.scale:ℝ)⁻¹ • v,map_smul _ _ _⟩
  · rintro ⟨v,rfl⟩
    refine ⟨(site.scale:ℝ) • v,?_⟩
    change (site.scale:ℝ)⁻¹ • (fderiv ℝ F z) ((site.scale:ℝ) • v)=_
    rw [map_smul,smul_smul,inv_mul_cancel₀ site.scale.property.ne',one_smul]; rfl

/-- Change to the divided reference map without restricting to the active
partition collar. This keeps the original packet's full domain, row, frame,
metric and stress, including on a wide second-band window. -/
def wholePacketChart {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀]
    [FiniteDimensional ℝ S₀] {h : ℕ}
    (N : NormalMeanChart S₀ h site.reference (site.chart idx) site.σ) : NormalMeanChart S₀ h site.G (site.chart idx) site.slope where
  domain:=N.domain
  openDomain:=N.openDomain
  inside:=N.inside
  support:=N.support
  compact:=N.compact
  buffered:=N.buffered
  stress:=N.stress
  metric:=N.metric
  row:=N.row
  frame:=N.frame
  forcing:=N.forcing
  metricSmooth:=N.metricSmooth
  rowSmooth:=N.rowSmooth
  frameSmooth:=N.frameSmooth
  forcingSmooth:=N.forcingSmooth
  positive:=N.positive
  onto:=N.onto
  vanishes:=N.vanishes
  normal:=by
    intro z hz b
    change N.frame z b∈firstJetNormal (fderiv ℝ (site.G ∘ ((site.chart idx).symm:Model→M)) z)
    rw [(transport_chart_divided_jets (site:=site) (idx:=idx) z (N.inside hz)).1]
    exact N.normal z hz b
  shape:=by
    intro z hz u v
    let e := site.chart idx
    let B := site.G ∘ (e.symm:Model→M)
    let F := site.reference ∘ (e.symm:Model→M)
    have jets := transport_chart_divided_jets (site:=site) (idx:=idx) z (N.inside hz)
    have hproj : ∀ (K₁ K₂ : Submodule ℝ Target) [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection],
        K₁ = K₂ → ∀ w : Target, K₁.starProjection w = K₂.starProjection w := by
      rintro K _ _ _ rfl w; rfl
    change N.row z (N.stress.symm (symmetricSquareProduct Model u v))=
      site.slope⁻¹ • (N.frame z).adjoint
        ((firstJetNormal (fderiv ℝ B z)).starProjection (fderiv ℝ (fderiv ℝ B) z u v))
    rw [N.shape z hz u v,hproj _ _ jets.1,jets.2 u v]
    change ((site.scale:ℝ)*site.slope)⁻¹ • _=_
    simp only [map_smul,smul_smul,_root_.mul_inv_rev]

end FullDomainRescaling

section TwoPartitionCarrierSource

/-- **Two-Partition Closed-Ball Phase Jets**:
For ANY word `m` supported in the union palette `pal₀ ∪ pal₁` (Band 0 on `Sum.inl` ⊕ Band 1 on `Sum.inr`),
every letter `l ∈ m.support` is smooth on `obs.target`, has exact `fderiv` equal to
`twoPartitionObservedFrequency`, and satisfies `‖iteratedFDeriv ℝ k (installed.phase o l) z‖ ≤ value * T ^ k`
across the ENTIRE solving ball `closedBall c (materialGridRadius n b)`! -/
theorem twoPartition_closed_ball_phase_jets
    {n h₀ h₁ : ℕ} {L M : Type*} {H₀ H₁ : L → Type*} {S : Type}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner₀ owner₁ : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws₀ : ∀ i, H₀ i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies₀ : ∀ i, H₀ i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
    {laws₁ : ∀ i, H₁ i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies₁ : ∀ i, H₁ i → ∀ k, Set (NativeMarkSource 96 k)} {r₁ : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₀) site (owner₀ xm) tensor metric
      (laws₀ (owner₀ xm)) (bodies₀ (owner₀ xm)) r₀ xm)
    (E₀ : ReachedGaussianPartition R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₁) site (owner₁ xm) tensor metric
      (laws₁ (owner₁ xm)) (bodies₁ (owner₁ xm)) r₁ xm)
    (E₁ : ReachedGaussianPartition R₁)
    {U₀ P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
    (geom₀ : Fin U₀.weight.count → L × E n × StrongDual ℝ (E n))
    (room₀ : Fin U₀.weight.count → ↥E₀.labels)
    (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
    (geom₁ : Fin P₀.weight.count → L × E n × StrongDual ℝ (E n))
    (room₁ : Fin P₀.weight.count → ↥E₁.labels)
    (w₀ w₁ : {t : ℝ // 0 < t}) (hwLe : (w₁ : ℝ) ≤ (w₀ : ℝ))
    (bumps₀ : E₀.PhysicalBumps R₀ w₀) (wide₀ : ∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val)
    (bumps₁ : E₁.PhysicalBumps R₁ w₁)
    (coarseWin₁ : ∀ j : ↥E₁.labels,
      Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
      (site.chart (owner₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
        site.window (owner₁ j.val))
    (hSrc₁ : ∀ k, (src₁ k).source = owner₁ (room₁ k).val)
    (other : (ℕ ⊕ ℕ) → M → ℝ) (waves : (ℕ ⊕ ℕ) → ℝ) :
    let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
    let installed := site.withMaterialPhases (twoPartitionPhaseRegister src₀ phase₁ other) waves
    ∀ (cover₀ : MixedPrimaryCover installed U₀)
      (layout₀ : E₀.ChargedBufferedLayout R₀ cover₀ src₀ geom₀ room₀)
      (named₀ : ∀ a, U₀.label a = Finsupp.single (Sum.inl a.val) 1)
      (cover₁ : MixedPrimaryCover installed P₀)
      (layout₁ : E₁.ChargedBufferedLayout R₁ cover₁ src₁ geom₁ room₁)
      (named₁ : ∀ k, P₀.label k = Finsupp.single (Sum.inr k.val) 1)
      (δ A : ℝ), 1 ≤ A →
      ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ A →
      (∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o) →
      ∀ (origins : L → E n) (b : {t : ℝ // 0 < t}) (o : L) (idx : Fin n → ℤ) (R_hit : ℝ),
        (site.scale : ℝ) * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ δ →
        A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ 4 * (w₀ : ℝ) →
        (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
        2 * materialGridRadius n b ≤ site.atlas.radius →
      ∀ (N : ℕ) (value : ℝ),
        (∀ a, ‖(geom₀ a).2.2‖ ≤ value) → (∀ k, ‖(geom₁ k).2.2‖ ≤ value) →
      let obs := site.chart o
      let O := twoPartitionEnlargedWindow site origins b o idx R_hit
      let pal₀ := fourierCellPrimaryPalette installed U₀ cover₀ o O
      let pal₁ := fourierCellPrimaryPalette installed P₀ cover₁ o O
      let c := nativeGridCenter (origins o) b idx
      let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
      let ξ := fun z => twoPartitionObservedFrequency site.chart geom₀ geom₁ other obs z
      ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → ∀ l ∈ m.support,
        ContDiffOn ℝ ∞ (installed.phase o l) obs.target ∧
        ∀ z ∈ Metric.closedBall c (materialGridRadius n b),
          fderiv ℝ (installed.phase o l) z = ξ z l ∧
          ∀ k, 1 ≤ k → k ≤ N + 1 → ‖iteratedFDeriv ℝ k (installed.phase o l) z‖ ≤ value * T ^ k := by
  classical
  intro phase₁ installed cover₀ layout₀ named₀ cover₁ layout₁ named₁ δ A hA compare carried
    origins b o idx R_hit collar mesh liveCell observation N value bounded₀ bounded₁ obs O pal₀ pal₁ c T ξ m hSupp l hl
  have hTnn : 0 ≤ T := zero_le_one.trans (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N).1
  have maximal (i : L) : site.chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  rcases Finset.mem_union.mp (hSupp hl) with hl₀ | hl₁
  · change l ∈ ((Finset.univ : Finset (Fin U₀.weight.count)).filter (fun a =>
      ∃ y ∈ O, obs.symm y ∈ (installed.chart (cover₀.source a)).symm '' cover₀.body a)).image cover₀.primary at hl₀
    obtain ⟨a, ha, eqn⟩ := Finset.mem_image.mp hl₀
    rw [cover_primary_eq_inl cover₀ named₀ a] at eqn
    subst l
    have phaseSmooth : ContDiffOn ℝ ∞ (installed.phase o (.inl a.val)) obs.target := by
      intro z hz
      change ContDiffWithinAt ℝ ∞ (twoPartitionPhaseRegister src₀ phase₁ other (.inl a.val) ∘ (obs.symm : E n → M)) obs.target z
      simp only [twoPartitionPhaseRegister, dif_pos a.isLt]
      exact ((((src₀ a).extension.smooth _).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas (maximal o) hz)).contDiffAt).contDiffWithinAt
    refine ⟨phaseSmooth, ?_⟩
    intro z hz
    have seen : z ∈ site.obs o := physicalGrid_closedBall_observed site origins b o idx liveCell observation hz
    have visible : z ∈ obs.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
    obtain ⟨inSource, inBody, _, germ, _⟩ := twoPartition_left_enlarged_support_anchor R₀ E₀
      (twoPartitionPhaseRegister src₀ phase₁ other) waves cover₀ src₀ geom₀ room₀ layout₀
      w₀ bumps₀ wide₀ δ A hA compare carried origins b o idx R_hit collar mesh a (Finset.mem_filter.mp ha).2
      liveCell observation z hz
    let own := site.chart (geom₀ a).1
    let g : E n → E n := (own : M → E n) ∘ (obs.symm : E n → M)
    have good : obs.symm z ∈ own.source := by
      simpa only [FixedGaussianMaterial.chart, (layout₀.1 a).2.1, (layout₀.1 a).1, own] using inSource
    have opened := obs.isOpen_inter_preimage_symm own.open_source
    have smooth : ContDiffOn ℝ ∞ g (obs.target ∩ (obs.symm : E n → M) ⁻¹' own.source) :=
      maximalTransition_contDiffOn (maximal _) (maximal _)
    have diff := (smooth.contDiffAt (opened.mem_nhds ⟨visible, good⟩)).differentiableAt (by simp)
    have char : installed.phase o (.inl a.val) =ᶠ[𝓝 z]
        fun y => (geom₀ a).2.2 (own (obs.symm y) - (geom₀ a).2.1) := by
      change twoPartitionPhaseRegister src₀ phase₁ other (.inl a.val) ∘ (obs.symm : E n → M) =ᶠ[𝓝 z] _
      simpa only [twoPartitionPhaseRegister, dif_pos a.isLt, own] using germ
    have grad := char.fderiv_eq.trans (((geom₀ a).2.2).hasFDerivAt.comp z
      (diff.hasFDerivAt.sub_const (geom₀ a).2.1)).fderiv
    refine ⟨by simpa only [ξ, twoPartitionObservedFrequency, dif_pos a.isLt, g, own] using grad, ?_⟩
    have active : obs.symm z ∈ (src₀ a).chart.symm '' (src₀ a).body :=
      ⟨(src₀ a).chart (obs.symm z), inBody, (src₀ a).chart.left_inv inSource⟩
    have price := ((src₀ a).live_phase_jet o z seen active N).2
    rw [(layout₀.1 a).2.2.2.1] at price
    intro k positive allowed
    have hEqPhase : installed.phase o (.inl a.val) = (src₀ a).extension.phase ∘ (obs.symm : E n → M) := by
      change twoPartitionPhaseRegister src₀ phase₁ other (.inl a.val) ∘ (obs.symm : E n → M) = _
      simp only [twoPartitionPhaseRegister, dif_pos a.isLt]
    rw [hEqPhase]
    exact (price k positive allowed).trans (mul_le_mul_of_nonneg_right (bounded₀ a) (pow_nonneg hTnn _))
  · change l ∈ ((Finset.univ : Finset (Fin P₀.weight.count)).filter (fun k =>
      ∃ y ∈ O, obs.symm y ∈ (installed.chart (cover₁.source k)).symm '' cover₁.body k)).image cover₁.primary at hl₁
    obtain ⟨k, hk, eqn⟩ := Finset.mem_image.mp hl₁
    rw [cover_primary_eq_inr cover₁ named₁ k] at eqn
    subst l
    let j := room₁ k
    let wideBody := Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ))
    have wideTarget : wideBody ⊆ (src₁ k).chart.target := by
      have hsub := ((coarseWin₁ j).1.trans (R₁ j.val).packet.inDomain).trans (R₁ j.val).normal.inside
      simpa only [FixedGaussianMaterial.chart, hSrc₁ k] using hsub
    let ext := extendMaterialPhase (wideGaussianLocalPhase (src₁ k) wideBody (isCompact_closedBall _ _) wideTarget)
    have hEqPhase : installed.phase o (.inr k.val) = ext.phase ∘ (obs.symm : E n → M) := by
      change twoPartitionPhaseRegister src₀ phase₁ other (.inr k.val) ∘ (obs.symm : E n → M) = _
      simp only [twoPartitionPhaseRegister, dif_pos k.isLt, phase₁, twoPartitionWideBand1Phase, ext, wideBody, j]
    have phaseSmooth : ContDiffOn ℝ ∞ (installed.phase o (.inr k.val)) obs.target := by
      rw [hEqPhase]
      intro z hz
      exact (((ext.smooth _).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas (maximal o) hz)).contDiffAt).contDiffWithinAt
    refine ⟨phaseSmooth, ?_⟩
    intro z hz
    have seen : z ∈ site.obs o := physicalGrid_closedBall_observed site origins b o idx liveCell observation hz
    have visible : z ∈ obs.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
    obtain ⟨inSource, inWide, inWin, germ, _⟩ := twoPartition_right_letter_support_anchor R₁ E₁
      (twoPartitionPhaseRegister src₀ phase₁ other) waves cover₁ src₁ geom₁ room₁ layout₁
      w₀ w₁ hwLe bumps₁ coarseWin₁ δ A hA compare carried origins b o idx R_hit collar mesh k
      (Finset.mem_filter.mp hk).2 liveCell observation z hz
    let own := site.chart (geom₁ k).1
    let g : E n → E n := (own : M → E n) ∘ (obs.symm : E n → M)
    have good : obs.symm z ∈ own.source := by
      simpa only [FixedGaussianMaterial.chart, (layout₁.1 k).2.1, (layout₁.1 k).1, own] using inSource
    have opened := obs.isOpen_inter_preimage_symm own.open_source
    have smooth : ContDiffOn ℝ ∞ g (obs.target ∩ (obs.symm : E n → M) ⁻¹' own.source) :=
      maximalTransition_contDiffOn (maximal _) (maximal _)
    have diff := (smooth.contDiffAt (opened.mem_nhds ⟨visible, good⟩)).differentiableAt (by simp)
    have char : installed.phase o (.inr k.val) =ᶠ[𝓝 z]
        fun y => (geom₁ k).2.2 (own (obs.symm y) - (geom₁ k).2.1) := by
      rw [hEqPhase]
      simpa only [ext, wideBody, j, own] using germ
    have grad := char.fderiv_eq.trans (((geom₁ k).2.2).hasFDerivAt.comp z
      (diff.hasFDerivAt.sub_const (geom₁ k).2.1)).fderiv
    refine ⟨by simpa only [ξ, twoPartitionObservedFrequency, dif_pos k.isLt, g, own] using grad, ?_⟩
    have inWinSrc : obs.symm z ∈ site.window (src₁ k).source := by
      rw [hSrc₁ k]; exact inWin
    have price := (wideGaussianLocalPhase_live_phase_jet (src₁ k) wideBody (isCompact_closedBall _ _)
      wideTarget o z seen inSource inWide inWinSrc N).2
    rw [(layout₁.1 k).2.2.2.1] at price
    intro mOrd positive allowed
    rw [hEqPhase]
    exact (price mOrd positive allowed).trans (mul_le_mul_of_nonneg_right (bounded₁ k) (pow_nonneg hTnn _))

/-- Band classification & coefficient floor for ANY word `m` supported in `pal₀ ∪ pal₁` under
`twoPartitionWaveRegister` with `d₀ = √(h^e)` (Band 0 on `Sum.inl`) and `d₁ = √(h^(e + 2*par.β))`
(Band 1 on `Sum.inr`):
1. At the **common fine exponent `x = exp₀ + 2 * par.β`**, EVERY letter `l ∈ m.support` (left OR right!)
   satisfies `h ^ (exp₀ + 2 * par.β) ≤ waves l` and `h ^ (2 * par.β) ≤ |(m l : ℝ) * (h ^ (exp₀ + 2 * par.β) / waves l)|`.
2. At the **Band-0 coarse exponent `x = exp₀`**, if `m` is purely left (`∀ l ∈ m.support, ∃ j < k₀, l = .inl j`),
   every letter satisfies `h ^ exp₀ ≤ waves l` and `1 ≤ |(m l : ℝ) * (h ^ exp₀ / waves l)|`. -/
theorem twoPartition_word_band_and_coeff {n stage k₀ k₁ : ℕ}
    (par : PhysicalFeedbackParameters n stage) {h : ℝ} (hp : 0 < h) (h1 : h ≤ 1)
    (later : (ℕ ⊕ ℕ) → ℝ) (m : (ℕ ⊕ ℕ) →₀ ℤ)
    (hSupp : ∀ l ∈ m.support, match l with | .inl j => j < k₀ | .inr k => k < k₁) :
    let exp₀ := blockExponent stage
    let d₀ := Real.sqrt (h ^ exp₀)
    let d₁ := Real.sqrt (h ^ (exp₀ + 2 * par.β))
    let waves := twoPartitionWaveRegister k₀ k₁ d₀ d₁ later
    (∀ l ∈ m.support,
      h ^ (exp₀ + 2 * par.β) ≤ waves l ∧
      h ^ (2 * par.β) ≤ |(m l : ℝ) * (h ^ (exp₀ + 2 * par.β) / waves l)|) ∧
    ((∀ l ∈ m.support, l.isLeft) →
      ∀ l ∈ m.support,
        h ^ exp₀ ≤ waves l ∧ (1 : ℝ) ≤ |(m l : ℝ) * (h ^ exp₀ / waves l)|) := by
  classical
  intro exp₀ d₀ d₁ waves
  have hd₀ : d₀ ^ 2 = h ^ exp₀ := Real.sq_sqrt (Real.rpow_nonneg hp.le _)
  have hd₁ : d₁ ^ 2 = h ^ (exp₀ + 2 * par.β) := Real.sq_sqrt (Real.rpow_nonneg hp.le _)
  have hmlOf (l : ℕ ⊕ ℕ) (hl : l ∈ m.support) : (1 : ℝ) ≤ |(m l : ℝ)| := by
    have hne : m l ≠ 0 := Finsupp.mem_support_iff.mp hl
    have habs : (1 : ℤ) ≤ |m l| := Int.one_le_abs hne
    exact_mod_cast habs
  have hSmall : h ^ (exp₀ + 2 * par.β) ≤ h ^ exp₀ :=
    Real.rpow_le_rpow_of_exponent_ge hp h1 (by linarith only [par.beta_pos])
  have hβ1 : h ^ (2 * par.β) ≤ 1 :=
    Real.rpow_le_one hp.le h1 (by linarith only [par.beta_pos])
  refine ⟨fun l hl => ?_, fun hLeft l hl => ?_⟩
  · cases l with
    | inl j =>
      have hj : j < k₀ := hSupp (.inl j) hl
      have hw : waves (.inl j) = h ^ exp₀ := by
        simp only [waves, twoPartitionWaveRegister, if_pos hj, hd₀]
      rw [hw]
      have hdiv : h ^ (exp₀ + 2 * par.β) / h ^ exp₀ = h ^ (2 * par.β) := by
        rw [← Real.rpow_sub hp]; congr 1; ring
      refine ⟨hSmall, ?_⟩
      rw [hdiv, abs_mul, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) (hmlOf (.inl j) hl)
    | inr k =>
      have hk : k < k₁ := hSupp (.inr k) hl
      have hw : waves (.inr k) = h ^ (exp₀ + 2 * par.β) := by
        simp only [waves, twoPartitionWaveRegister, if_pos hk, hd₁]
      rw [hw]
      refine ⟨le_rfl, ?_⟩
      rw [div_self (Real.rpow_pos_of_pos hp _).ne', mul_one]
      exact hβ1.trans (hmlOf (.inr k) hl)
  · cases l with
    | inl j =>
      have hj : j < k₀ := hSupp (.inl j) hl
      have hw : waves (.inl j) = h ^ exp₀ := by
        simp only [waves, twoPartitionWaveRegister, if_pos hj, hd₀]
      rw [hw]
      refine ⟨le_rfl, ?_⟩
      rw [div_self (Real.rpow_pos_of_pos hp _).ne', mul_one]
      exact hmlOf (.inl j) hl
    | inr k =>
      have hfalse := hLeft (.inr k) hl
      simp at hfalse

/-- **Two-Partition Union-Palette `MaterialGridCarrierSource`**:
Generalizes `ReachedGaussianPartition.charged_material_grid_source_with_wavelengths` to ANY word
`m` with `m.support ⊆ pal₀ ∪ pal₁` and `(∑ l ∈ m.support, |(m l : ℝ)|) ≤ degree`. -/
theorem twoPartition_material_grid_source
    {n h₀ h₁ q₁ : ℕ} {L M : Type*} {H₀ H₁ : L → Type*} {S : Type} {F₁ BIdx : Type*}
    [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner₀ owner₁ : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws₀ : ∀ i, H₀ i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies₀ : ∀ i, H₀ i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
    {laws₁ : ∀ i, H₁ i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies₁ : ∀ i, H₁ i → ∀ k, Set (NativeMarkSource 96 k)} {r₁ : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₀) site (owner₀ xm) tensor metric
      (laws₀ (owner₀ xm)) (bodies₀ (owner₀ xm)) r₀ xm)
    (E₀ : ReachedGaussianPartition R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h₁) site (owner₁ xm) tensor metric
      (laws₁ (owner₁ xm)) (bodies₁ (owner₁ xm)) r₁ xm)
    (E₁ : ReachedGaussianPartition R₁)
    {U₀ P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
    (geom₀ : Fin U₀.weight.count → L × E n × StrongDual ℝ (E n))
    (room₀ : Fin U₀.weight.count → ↥E₀.labels)
    (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
    (geom₁ : Fin P₀.weight.count → L × E n × StrongDual ℝ (E n))
    (room₁ : Fin P₀.weight.count → ↥E₁.labels)
    (w₀ w₁ : {t : ℝ // 0 < t}) (hwLe : (w₁ : ℝ) ≤ (w₀ : ℝ))
    (bumps₀ : E₀.PhysicalBumps R₀ w₀) (wide₀ : ∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val)
    (bumps₁ : E₁.PhysicalBumps R₁ w₁)
    (coarseWin₁ : ∀ j : ↥E₁.labels,
      Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
      (site.chart (owner₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
        site.window (owner₁ j.val))
    (hSrc₁ : ∀ k, (src₁ k).source = owner₁ (room₁ k).val)
    (other : (ℕ ⊕ ℕ) → M → ℝ) (waves : (ℕ ⊕ ℕ) → ℝ) :
    let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
    let installed := site.withMaterialPhases (twoPartitionPhaseRegister src₀ phase₁ other) waves
    ∀ (cover₀ : MixedPrimaryCover installed U₀)
      (layout₀ : E₀.ChargedBufferedLayout R₀ cover₀ src₀ geom₀ room₀)
      (named₀ : ∀ a, U₀.label a = Finsupp.single (Sum.inl a.val) 1)
      (cover₁ : MixedPrimaryCover installed P₀)
      (layout₁ : E₁.ChargedBufferedLayout R₁ cover₁ src₁ geom₁ room₁)
      (named₁ : ∀ k, P₀.label k = Finsupp.single (Sum.inr k.val) 1)
      (δ A : ℝ), 1 ≤ A →
      ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ A →
      (∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o) →
      ∀ (origins : L → E n) (b : {t : ℝ // 0 < t}) (o : L) (idx : Fin n → ℤ) (R_hit : ℝ),
        (site.scale : ℝ) * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ δ →
        A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ 4 * (w₀ : ℝ) →
        (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
        2 * materialGridRadius n b ≤ site.atlas.radius →
      ∀ (degree N : ℕ) (m : (ℕ ⊕ ℕ) →₀ ℤ) (value : ℝ), 0 ≤ value →
        (∀ a, ‖(geom₀ a).2.2‖ ≤ value) → (∀ k, ‖(geom₁ k).2.2‖ ≤ value) →
        ∀ (dual : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis BIdx ℝ F₁)
          (rates : MixedInverseRates) (cost : MaterialGridKernelCosts), 1 ≤ N →
        ∀ (exponent Δ : ℝ) (domain : Set (E n))
          (frame : E n → CriticalEmbedding.E q₁ →L[ℝ] E (criticalDim n))
          (strength : E n → CriticalEmbedding.E q₁ →L[ℝ] CriticalEmbedding.E q₁),
        let obs := site.chart o
        let pal₀ := fourierCellPrimaryPalette installed U₀ cover₀ o (twoPartitionEnlargedWindow site origins b o idx R_hit)
        let pal₁ := fourierCellPrimaryPalette installed P₀ cover₁ o (twoPartitionEnlargedWindow site origins b o idx R_hit)
        let c := nativeGridCenter (origins o) b idx
        let rad := materialGridRadius n b
        let ball := Metric.closedBall c rad
        let T : ℝ := site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
        let weight := site.amplitude ^ exponent
        let ell := Real.sqrt weight
        let map₀ := site.G ∘ (obs.symm : E n → M)
        let row := physicalMaterialShapeRow tensor site.slope map₀ frame strength c
        let ξ := twoPartitionObservedFrequency site.chart geom₀ geom₁ other obs c
        let nominal := ∑ l ∈ m.support, ((m l : ℝ) * (weight / waves l)) • ξ l
        m.support ⊆ pal₀ ∪ pal₁ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ (degree : ℝ) →
        IsOpen domain → ball ⊆ domain → domain ⊆ obs.target →
        ell ≤ 1 → ell ≤ Δ → (∀ l ∈ m.support, weight ≤ waves l) →
        value * T ≤ rates.phase → value * T ^ 2 ≤ cost.hessian → value * T ^ (N + 1) ≤ rates.phaseJet →
        (degree : ℝ) * (value * T) + 1 ≤ cost.angles →
        ‖nominal‖ ≤ (degree : ℝ) * (value * T) ∧
        ∀ (reference : StrongDual ℝ (E n)), ‖reference‖ ≤ (degree : ℝ) * (value * T) →
          ‖nominal - reference‖ ≤ (cost.spectralFraction tensor dual basis rates : ℝ) * Δ →
          ∀ e : row.ker ≃ₗᵢ[ℝ] F₁, 2 * Δ ≤ |(materialGridCenterMatrix tensor dual basis row e reference).det| →
          (∀ z ∈ ball, (∑ l : Fin q₁, ‖iteratedFDeriv ℝ 1
            (normalizedNormalShapeRow site.slope map₀ (physicalShapeColumns frame strength l)) z‖) ≤ cost.rowSlope) →
          PhysicalSourceRowGeometry tensor site.slope map₀ frame strength domain ball ell (Δ / 2) N rates.immersion
            rates.position (2 * (rates.shapeJet : ℝ)) rates.rightInverse rates.frame rates.strength →
          (materialGridCenterCarrier installed o m exponent c = Complex.ofRealCLM.comp nominal) ∧
            ∃ source : MaterialGridCarrierSource installed tensor dual basis rates cost N o m c rad exponent Δ,
              source.nominal = reference ∧ source.frame = frame ∧ source.strength = strength ∧
                source.domain = domain ∧ HEq source.referenceBasis e := by
  classical
  intro phase₁ installed cover₀ layout₀ named₀ cover₁ layout₁ named₁ δ A hA compare carried
    origins b o idx R_hit collar mesh liveCell observation degree N m value valueNonnegative bounded₀ bounded₁
    dual basis rates cost orderPositive exponent Δ domain frame strength
    obs pal₀ pal₁ c rad ball T weight ell map₀ row ξ nominal hSupp hMass opened inside target
    small fits fastest first second higher angles
  have jets := twoPartition_closed_ball_phase_jets R₀ E₀ R₁ E₁ src₀ geom₀ room₀ src₁ geom₁ room₁
    w₀ w₁ hwLe bumps₀ wide₀ bumps₁ coarseWin₁ hSrc₁ other waves cover₀ layout₀ named₀ cover₁ layout₁ named₁
    δ A hA compare carried origins b o idx R_hit collar mesh liveCell observation N value bounded₀ bounded₁ m hSupp
  have center : c ∈ ball := Metric.mem_closedBall_self (materialGridRadius_pos n b).le
  have one : 1 ≤ T := (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N).1
  have nonnegativeT : 0 ≤ T := zero_le_one.trans one
  have posWeight : 0 < weight := Real.rpow_pos_of_pos site.positive _
  have firstJet (l : ℕ ⊕ ℕ) (hl : l ∈ m.support) (z : E n) (hz : z ∈ ball) :
      ‖fderiv ℝ (installed.phase o l) z‖ ≤ value * T := by
    have bound := ((jets l hl).2 z hz).2 1 le_rfl (by omega)
    simpa only [norm_iteratedFDeriv_one, pow_one] using bound
  have carrier := materialGridCenterCarrier_eq installed o m exponent c fastest (fun l hl =>
    (((jets l hl).1.contDiffAt (obs.open_target.mem_nhds (target (inside center)))).of_le (by simp)))
  have identity : materialGridCenterCarrier installed o m exponent c = Complex.ofRealCLM.comp nominal := by
    rw [carrier]
    apply congrArg (fun a : StrongDual ℝ (E n) => Complex.ofRealCLM.comp a)
    apply Finset.sum_congr rfl
    intro l hl
    exact congrArg (fun v : StrongDual ℝ (E n) => ((m l : ℝ) * (weight / waves l)) • v) ((jets l hl).2 c center).1
  have normNominal : ‖nominal‖ ≤ (degree : ℝ) * (value * T) := by
    apply (norm_sum_le _ _).trans
    calc
      ∑ l ∈ m.support, ‖((m l : ℝ) * (weight / waves l)) • ξ l‖
          ≤ ∑ l ∈ m.support, |(m l : ℝ)| * (value * T) := by
        apply Finset.sum_le_sum
        intro l hl
        have positive := posWeight.trans_le (fastest l hl)
        have ratio := (div_le_one positive).mpr (fastest l hl)
        have cov : ‖ξ l‖ ≤ value * T := by
          have lineEq : fderiv ℝ (installed.phase o l) c = ξ l := ((jets l hl).2 c center).1
          rw [← lineEq]
          exact firstJet l hl c center
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg posWeight.le positive.le)]
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) ratio) cov (norm_nonneg _) (abs_nonneg _)
      _ = (∑ l ∈ m.support, |(m l : ℝ)|) * (value * T) := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hMass (mul_nonneg valueNonnegative nonnegativeT)
  refine ⟨normNominal, ?_⟩
  intro reference refNorm paidMove e gap rowFee sourceGeometry
  have complexBound (v : StrongDual ℝ (E n)) : ‖Complex.ofRealCLM.comp v‖ ≤ ‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    simpa only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real] using v.le_opNorm z
  refine ⟨identity, ⟨{
    domain := domain, openDomain := opened, readingDomain := inside,
    frame := frame, strength := strength, referenceBasis := e, nominal := reference,
    angleBound := (add_le_add ((complexBound _).trans refNorm) le_rfl).trans angles,
    centerCost := ?_, spectrum := gap, fastest := fastest,
    phaseSmooth := fun l hl => (jets l hl).1.mono target,
    phaseFirst := fun z hz l hl => (firstJet l hl z hz).trans first,
    hessian := ?_, phaseJets := ?_, rowSlope := rowFee, material := sourceGeometry }, rfl, rfl, rfl, rfl, HEq.rfl⟩⟩
  · rw [identity, dist_eq_norm]
    have eqn : Complex.ofRealCLM.comp nominal - Complex.ofRealCLM.comp reference =
        Complex.ofRealCLM.comp (nominal - reference) := by
      ext z
      exact (map_sub Complex.ofRealCLM (nominal z) (reference z)).symm
    rw [eqn]
    exact (complexBound _).trans paidMove
  · intro z hz l hl
    exact (((jets l hl).2 z hz).2 2 (by omega) (by omega)).trans second
  · intro k pos leN z hz l hl
    have cap : ‖iteratedFDeriv ℝ (k + 1) (installed.phase o l) z‖ ≤ value * T ^ (N + 1) :=
      (((jets l hl).2 z hz).2 (k + 1) (by omega) (by omega)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by omega)) valueNonnegative)
    have width : ell ^ k ≤ Δ :=
      (by simpa only [pow_one] using pow_le_pow_of_le_one (Real.sqrt_nonneg _) small pos : ell ^ k ≤ ell).trans fits
    exact (mul_le_mul width (cap.trans higher) (norm_nonneg _) ((Real.sqrt_nonneg _).trans fits)).trans_eq
      (mul_comm Δ _)

private theorem firstArray_carrier_map_prices
    {n : ℕ} {M : Type u} {«ι» : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    {A : BufferedScalarAtlas «ι» n M} {c : «ι» → E n}
    {s : {r : ℝ // 0 < r}} (hs : (s : ℝ) ≤ 1) {B : ℕ → TransferBlock}
    {g : Reference.Draft.Metric n M} {F : M → E (criticalDim n)}
    {μ L α ρ : ℝ} {r N : ℕ} {p : PhysicalIterationState (n := n) (M := M)}
    (hα : 0 < α)
    (source : PhysicalAnalyticState A c s B g F μ L α ρ r p ∧
      ∀ i z, z ∈ A.observationSet c s i →
        ∀ j : ℕ, 2 ≤ j → j ≤ N →
          (p.width * p.amplitude ^ (B r).ε) ^ (j - 1) *
            ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray A c s (B r).grade
              (p.width * p.amplitude ^ (B r).ε) μ F p.position
              (originalTransferDemand g (installedPosition F p.position ((s : ℝ) * μ))
                ((s : ℝ) * μ) p.amplitude) i) z‖ ≤ 1)
    (i : «ι») (Ω Z : Set (E n)) (hZ : Z ⊆ Ω) (hΩ : Ω ⊆ A.observationSet c s i)
    (ell : ℝ) (hell : 0 ≤ ell) (window : ell ≤ p.width * p.amplitude ^ (B r).ε) :
    let b := p.width * p.amplitude ^ (B r).ε
    let σ := (s : ℝ) * μ
    let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let Q := smoothedCorrectionPair (B r).grade b G.part G.chart G.cutoff p.position «D»
    let Fbar := installedPosition F Q.1 σ
    let globalG := (s : ℝ)⁻¹ • Fbar
    let localG := globalG ∘ ((G.chart i).symm : E n → M)
    ContDiffOn ℝ ∞ localG Ω ∧ (∀ z ∈ Ω, Function.Injective (fderiv ℝ localG z)) ∧
      (∀ z ∈ Z, ∀ v : E n, α ^ 2 * ‖v‖ ^ 2 ≤ ‖fderiv ℝ localG z v‖ ^ 2) ∧
      ∀ j ≤ N, ∀ z ∈ Z, ell ^ j * ‖iteratedFDeriv ℝ (j + 1) localG z‖ ≤ max L 1 := by
  intro b σ «D» G Q Fbar globalG localG
  let physical := smoothedCorrectionPair (B r).grade ((s : ℝ) * b) A.part A.chart A.cutoff p.position «D»
  have hbPos : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have pair : Q = physical := smoothedCorrectionPair_eq_physical A c s (B r).grade hbPos p.position «D»
  have placement : Fbar = installedPosition F physical.1 σ := by
    change installedPosition F Q.1 σ = _
    rw [pair]
  have geo := source.1.2.1
  have hFbarSmooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fbar := by
    rw [placement]
    exact geo.comparisonSmooth
  let centered := nativePosition (Fbar ∘ ((A.chart i).symm : E n → M)) (c i) s
  have smooth (z : E n) (hz : z ∈ Ω) : ContDiffAt ℝ ∞ localG z :=
    nativeReferenceMap_smooth A c s Fbar hFbarSmooth i z (hΩ hz)
  have equal (z : E n) (hz : z ∈ Ω) : fderiv ℝ centered z = fderiv ℝ localG z := by
    let k := (s : ℝ)⁻¹ • Fbar ((A.chart i).symm (c i))
    have sub : centered = localG - fun _ => k := by
      funext y
      change (s : ℝ)⁻¹ • (Fbar ((A.chart i).symm (c i + (s : ℝ) • y)) - Fbar ((A.chart i).symm (c i))) =
        (s : ℝ)⁻¹ • Fbar ((A.chart i).symm (c i + (s : ℝ) • y)) - (s : ℝ)⁻¹ • Fbar ((A.chart i).symm (c i))
      rw [smul_sub]
    rw [sub]
    exact (((smooth z hz).differentiableAt (by simp)).hasFDerivAt.sub_const k).fderiv
  have hCentEq : centered = nativePosition (installedPosition F physical.1 σ ∘ ((A.chart i).symm : E n → M)) (c i) s := by
    dsimp only [centered]
    rw [placement]
  have floor (z : E n) (hz : z ∈ Ω) (v : E n) : α * ‖v‖ ≤ ‖fderiv ℝ localG z v‖ := by
    rw [← equal z hz, hCentEq]
    exact (geo.comparisonFirst i z (hΩ hz)).2 v
  have hb1 : b ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) p.width_le_one).trans
    (Real.rpow_le_one p.positive.le p.small.le (B r).ε_pos.le)
  have he1 : ell ≤ 1 := window.trans hb1
  refine ⟨fun z hz => (smooth z hz).contDiffWithinAt, ?_, ?_, ?_⟩
  · intro z hz v w eq
    have vzero := floor z hz (v - w)
    rw [map_sub, eq, sub_self, norm_zero] at vzero
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    by_contra hne
    exact (not_lt_of_ge vzero) (mul_pos hα (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)))
  · intro z hz v
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hα.le (norm_nonneg _)) (floor z (hZ hz) v) 2
  · intro j hj z hz
    have hObs : z ∈ A.observationSet c s i := hΩ (hZ hz)
    have hSame : iteratedFDeriv ℝ (j + 1) localG z = iteratedFDeriv ℝ (j + 1) centered z :=
      nativeReferenceMap_eq_centered_jet A c s Fbar hFbarSmooth i z hObs (j + 1) (Nat.succ_ne_zero j)
    by_cases hlow : j ≤ 1
    · have hArr : ‖iteratedFDeriv ℝ j (fderiv ℝ centered) z‖ ≤ L := by
        rw [hCentEq]
        exact geo.array i z hObs j (by omega)
      rw [norm_iteratedFDeriv_fderiv] at hArr
      rw [hSame]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hell he1)).trans hArr).trans (le_max_left _ _)
    · have hHigh : b ^ (j - 1) * ‖iteratedFDeriv ℝ j (fderiv ℝ centered) z‖ ≤ 1 := by
        rw [hCentEq]
        exact source.2 i z hObs j (by omega) hj
      rw [norm_iteratedFDeriv_fderiv] at hHigh
      rw [hSame]
      have factor : ell ^ j ≤ b ^ (j - 1) := (pow_le_pow_left₀ hell window _).trans
        (pow_le_pow_of_le_one (hell.trans window) hb1 (by omega))
      exact ((mul_le_mul_of_nonneg_right factor (norm_nonneg _)).trans hHigh).trans (le_max_right _ _)

/-- **Two-Partition Band-0 ⊕ Band-1 Grid Carrier from Paid Rows**:
Generalizes `charged_grid_carrier_from_registered_bands` to TWO INDEPENDENT PARTITIONS (`R₀, E₀, w₀` on
`Sum.inl` ⊕ `R₁, E₁, w₁` on `Sum.inr`), taking an active anchor letter `anchor` from EITHER Band 0
(`Sum.inl a`) OR Band 1 (`Sum.inr k`) and building `MaterialGridCarrierSource` on ONE pre-state
`(measuredGridInverseRates, measuredGridKernelCosts)`! -/
theorem twoPartition_grid_carrier_from_paid_rows
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    {BIdx F₁ : Type*} [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare (E n)) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis BIdx ℝ F₁)
    (atlas : BufferedScalarAtlas L₁ n M) (windows : MixedPriceGeometry atlas)
    (J degree h stage : ℕ) (orderPos : 1 ≤ J) (par : PhysicalFeedbackParameters n stage)
    (C : {z : ℝ // 0 < z}) (α₀ : {z : ℝ // 0 < z}) (L₀ Rrow K value : ℝ) (nonneg : 0 ≤ value) :
    let T : ℝ := atlas.integerPacketTransitionCost windows.window windows.closed windows.inside J
    ∃ A : ℝ, 1 ≤ A ∧ ∃ P₀ : ℝ, 0 ≤ P₀ ∧
      let cost := fun j : ℕ => ∑ l : Fin h, materialTensorPullbackPrice j A * (‖physicalNormalColumnRead tensor l‖ * Rrow)
      let rates := measuredGridInverseRates α₀ L₀ (cost J) (1 + P₀ * K) (((J.factorial : ℝ) * A ^ J) * 2) value T J
      let budget := measuredGridKernelCosts (cost 1) value T degree
      ∀ (c : L₁ → E n) (s : {u : ℝ // 0 < u}) (small : (s : ℝ) ≤ 1) (blocks : ℕ → TransferBlock)
        (g₁ : Reference.Draft.Metric n M) (F : M → E (criticalDim n))
        (regular : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F)
        (μ low : ℝ) (hμ : 0 < μ) (one : μ ≤ 1) (state : PhysicalIterationState (n := n) (M := M)),
        (PhysicalAnalyticState atlas c s blocks g₁ F μ L₀ α₀ low stage state ∧
          ∀ i z, z ∈ atlas.observationSet c s i →
            ∀ j : ℕ, 2 ≤ j → j ≤ J →
              (state.width * state.amplitude ^ (blocks stage).ε) ^ (j - 1) *
                ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray atlas c s (blocks stage).grade
                  (state.width * state.amplitude ^ (blocks stage).ε) μ F state.position
                  (originalTransferDemand g₁ (installedPosition F state.position ((s : ℝ) * μ))
                    ((s : ℝ) * μ) state.amplitude) i) z‖ ≤ 1) →
        PhysicalIterationStandard atlas c s small blocks g₁ F ((s : ℝ) * μ) stage state →
        (blocks stage).ε = blockExponent stage / 2048 →
        state.amplitude ≤ originalChargedGridRowCap par C →
      ∀ (ph : L₁ → (ℕ ⊕ ℕ) → E n → ℝ) (wv : L₁ → (ℕ ⊕ ℕ) → ℝ),
        let site := physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
          stage par.β par.beta_pos.le par.fine_width state ph wv
        ∀ (owner₀ owner₁ : M → L₁) (H₀ H₁ : L₁ → Type*)
          (laws₀ : ∀ i, H₀ i → ∀ k, Measure (NativeMarkSource 96 k))
          (bodies₀ : ∀ i, H₀ i → ∀ k, Set (NativeMarkSource 96 k)) (r₀ : ℝ)
          (laws₁ : ∀ i, H₁ i → ∀ k, Measure (NativeMarkSource 96 k))
          (bodies₁ : ∀ i, H₁ i → ∀ k, Set (NativeMarkSource 96 k)) (r₁ : ℝ)
          (R₀ : ∀ x : M, OriginalSpatialSiteRoom (h := h) site (owner₀ x) tensor metric
            (laws₀ (owner₀ x)) (bodies₀ (owner₀ x)) r₀ x)
          (E₀ : ReachedGaussianPartition R₀)
          (R₁ : ∀ x : M, OriginalSpatialSiteRoom (h := h) site (owner₁ x) tensor metric
            (laws₁ (owner₁ x)) (bodies₁ (owner₁ x)) r₁ x)
          (E₁ : ReachedGaussianPartition R₁)
          (U₀ P : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
          (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
          (geom₀ : Fin U₀.weight.count → L₁ × E n × StrongDual ℝ (E n))
          (room₀ : Fin U₀.weight.count → ↥E₀.labels)
          (src₁ : Fin P.weight.count → FixedGaussianMaterial site)
          (geom₁ : Fin P.weight.count → L₁ × E n × StrongDual ℝ (E n))
          (room₁ : Fin P.weight.count → ↥E₁.labels)
          (w₀ w₁ : {u : ℝ // 0 < u}),
          (w₀ : ℝ) = 33 * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 →
          (w₁ : ℝ) ≤ (w₀ : ℝ) →
          E₀.PhysicalBumps R₀ w₀ → (∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val) →
          E₁.PhysicalBumps R₁ w₁ →
          (coarseWin₁ : ∀ j : ↥E₁.labels,
            Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
            (site.chart (owner₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
              site.window (owner₁ j.val)) →
          (hSrc₁ : ∀ k, (src₁ k).source = owner₁ (room₁ k).val) →
          ∀ (other : (ℕ ⊕ ℕ) → M → ℝ) (later : (ℕ ⊕ ℕ) → ℝ),
          let exp₀ := blockExponent stage
          let d₀ := Real.sqrt (state.amplitude ^ exp₀)
          let d₁ := Real.sqrt (state.amplitude ^ (exp₀ + 2 * par.β))
          let waves := twoPartitionWaveRegister U₀.weight.count P.weight.count d₀ d₁ later
          let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
          let installed := site.withMaterialPhases (twoPartitionPhaseRegister src₀ phase₁ other) waves
          ∀ (cover₀ : MixedPrimaryCover installed U₀)
            (layout₀ : E₀.ChargedBufferedLayout R₀ cover₀ src₀ geom₀ room₀)
            (named₀ : ∀ a, U₀.label a = Finsupp.single (Sum.inl a.val) 1)
            (cover₁ : MixedPrimaryCover installed P)
            (layout₁ : E₁.ChargedBufferedLayout R₁ cover₁ src₁ geom₁ room₁)
            (named₁ : ∀ k, P.label k = Finsupp.single (Sum.inr k.val) 1),
            (∀ a, ‖(geom₀ a).2.2‖ ≤ value) → (∀ k, ‖(geom₁ k).2.2‖ ≤ value) →
          ∀ (δ B : ℝ), 1 ≤ B → ChargedAtlasComparisonNear atlas windows δ B →
            (∀ o : L₁, tsupport (atlas.part o) ⊆ windows.window o) →
          ∀ (origins : L₁ → E n) (b : {u : ℝ // 0 < u}) (o : L₁) (idx : Fin n → ℤ) (R_hit : ℝ),
            (s : ℝ) * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ δ →
            B * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ 4 * (w₀ : ℝ) →
            (physicalGridSourceBody atlas c s origins b o idx).Nonempty →
            2 * materialGridRadius n b ≤ atlas.radius →
          ∀ (anchor : Fin U₀.weight.count ⊕ Fin P.weight.count),
            (match anchor with
              | .inl a => ∃ z ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
                  (site.chart o).symm z ∈ (site.chart (cover₀.source a)).symm '' cover₀.body a
              | .inr k => ∃ z ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
                  (site.chart o).symm z ∈ (site.chart (cover₁.source k)).symm '' cover₁.body k) →
          let chosenChart : Σ i : L₁, NormalMeanChart S₁ h site.G (site.chart i) site.slope :=
            Sum.elim
              (fun a : Fin U₀.weight.count => ⟨owner₀ (room₀ a).val, wholePacketChart (site:=site) (R₀ (room₀ a).val).normal⟩)
              (fun k : Fin P.weight.count => ⟨owner₁ (room₁ k).val, wholePacketChart (site:=site) (R₁ (room₁ k).val).normal⟩)
              anchor
          let ownIdx := chosenChart.1
          let N := chosenChart.2
          let winAnchor : Set (E n) := match anchor with
            | .inl a => (R₀ (room₀ a).val).packet.window
            | .inr k => (R₁ (room₁ k).val).packet.window
          let obs := site.chart o
          let back : E n → E n := (site.chart ownIdx : M → E n) ∘ (obs.symm : E n → M)
          let frame := N.frame ∘ back
          let ident := fun _ : E n => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
          let center := nativeGridCenter (origins o) b idx
          let row := physicalMaterialShapeRow tensor site.slope (site.G ∘ (obs.symm : E n → M)) frame ident center
          let pal₀ := fourierCellPrimaryPalette installed U₀ cover₀ o (twoPartitionEnlargedWindow site origins b o idx R_hit)
          let pal₁ := fourierCellPrimaryPalette installed P cover₁ o (twoPartitionEnlargedWindow site origins b o idx R_hit)
          ∀ t, 0 < t → (w₀ : ℝ) ≤ 2 * t → PurchasedNormalRowBounds N metric J winAnchor t Rrow K →
          ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ (degree : ℝ) →
            ∀ (x : ℝ), (x = exp₀ ∨ x = exp₀ + 2 * par.β) →
            (∀ l ∈ m.support, state.amplitude ^ x ≤ waves l) →
            ∀ Δ : ℝ, state.amplitude ^ par.detLoss ≤ (C : ℝ) * Δ →
            let ξ := twoPartitionObservedFrequency site.chart geom₀ geom₁ other obs center
            let nominal := ∑ l ∈ m.support, ((m l : ℝ) * (state.amplitude ^ x / waves l)) • ξ l
            ∀ (reference : StrongDual ℝ (E n)), ‖reference‖ ≤ (degree : ℝ) * (value * T) →
              ‖nominal - reference‖ ≤ (budget.spectralFraction tensor dual basis rates : ℝ) * Δ →
            ∀ e : row.ker ≃ₗᵢ[ℝ] F₁, 2 * Δ ≤ |(materialGridCenterMatrix tensor dual basis row e reference).det| →
              (materialGridCenterCarrier installed o m x center = Complex.ofRealCLM.comp nominal) ∧
                ∃ data : MaterialGridCarrierSource installed tensor dual basis rates budget J o m center
                  (materialGridRadius n b) x Δ,
                  data.nominal = reference ∧ data.frame = frame ∧
                  data.strength = ident ∧ HEq data.referenceBasis e := by
  classical
  intro T
  obtain ⟨A, hA, P₀, hP, paidGeo⟩ := purchased_normal_grid_geometry tensor atlas windows J
  refine ⟨A, hA, P₀, hP, ?_⟩
  intro cost rates budget c s small blocks g₁ F regular μ low hμ one state source std exp cap ph wv site
    owner₀ owner₁ H₀ H₁ laws₀ bodies₀ r₀ laws₁ bodies₁ r₁ R₀ E₀ R₁ E₁ U₀ P src₀ geom₀ room₀ src₁ geom₁ room₁
    w₀ w₁ width₀ hwLe bumps₀ wide₀ bumps₁ coarseWin₁ hSrc₁ other later exp₀ d₀ d₁ waves phase₁ installed
    cover₀ layout₀ named₀ cover₁ layout₁ named₁ bounded₀ bounded₁ δ B hB compare carried
    origins b o idx R_hit collar mesh occupied seen anchor hit chosenChart ownIdx N winAnchor obs back frame ident center
    row pal₀ pal₁ t ht fit prices m hSupp hMass x band widthBand Δ reserve ξ nominal ref refCap close e det
  let ell := Real.sqrt (state.amplitude ^ x)
  have windows₀ := std.feedback_windows exp par C.property reserve band
  have hpΔ := windows₀.1
  have limits : 0 < (w₀ : ℝ) ∧ (w₀ : ℝ) ≤ 1 ∧ ell ≤ w₀ ∧ ell / (w₀ : ℝ) ≤ Δ / 2 := by
    rw [width₀]
    exact (originalChargedGridRowCap_spec par C).2.2 state.amplitude state.positive cap Δ x reserve band
  have leΔ : ell ≤ Δ := by
    have first := (div_le_iff₀ w₀.property).mp limits.2.2.2
    exact first.trans ((mul_le_of_le_one_right (div_nonneg hpΔ.le zero_le_two) limits.2.1).trans
      (half_le_self hpΔ.le))
  let Z := Metric.closedBall center (materialGridRadius n b)
  have hSeenZ : Z ⊆ site.obs o := physicalGrid_closedBall_observed site origins b o idx occupied seen
  have mapPrice := firstArray_carrier_map_prices small α₀.property source o Z Z Subset.rfl hSeenZ ell
    (Real.sqrt_nonneg _) windows₀.2.2.1
  have regG : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun u : E (criticalDim n) => (site.scale : ℝ)⁻¹ • u) from
      contDiff_id.const_smul _).contMDiff.comp site.smooth
  have hDomainData : ∃ V : Set (E n), IsOpen V ∧ Z ⊆ V ∧
      V ⊆ obs.target ∩ (obs.symm : E n → M) ⁻¹' (site.chart ownIdx).source ∧
      MapsTo back V N.domain ∧ MapsTo back Z winAnchor ∧
      (∀ z ∈ Z, N.metric (back z) = metric) ∧ (∀ z ∈ Z, obs.symm z ∈ windows.window ownIdx) ∧
      N.stress = tensor := by
    cases anchor with
    | inl a =>
      let i := room₀ a
      let own := site.chart (owner₀ i.val)
      let V₀ := obs.target ∩ (obs.symm : E n → M) ⁻¹' own.source
      let V := V₀ ∩ back ⁻¹' N.domain
      have hV₀ : IsOpen V₀ := obs.isOpen_inter_preimage_symm own.open_source
      have maximal (l : L₁) : site.chart l ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M :=
        nativeChart_mem_maximalAtlas (site.atlas.smoothChart l) (site.center l) site.scale
      have hSmoothBack : ContDiffOn ℝ ∞ back V₀ := maximalTransition_contDiffOn (maximal _) (maximal _)
      have hZ_sub : ∀ z ∈ Z, z ∈ V ∧ back z ∈ winAnchor ∧ obs.symm z ∈ windows.window ownIdx := by
        intro z hz
        have hVis : z ∈ obs.target :=
          nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ (hSeenZ hz)
        have anc := twoPartition_left_enlarged_support_anchor R₀ E₀
          (twoPartitionPhaseRegister src₀ phase₁ other) waves cover₀ src₀ geom₀ room₀ layout₀
          w₀ bumps₀ wide₀ δ B hB compare carried origins b o idx R_hit collar mesh a hit
          occupied seen z hz
        have hInSrc : obs.symm z ∈ own.source := by
          simpa only [FixedGaussianMaterial.chart, (layout₀.2 a).1, own, i] using anc.1
        have hInWidth : back z ∈ Metric.closedBall (R₀ i.val).center (E₀.width i.val) := by
          have hBdy := anc.2.1
          rw [(layout₀.2 a).2.1] at hBdy
          simpa only [FixedGaussianMaterial.chart, (layout₀.2 a).1, back, ownIdx, chosenChart, Sum.elim_inl, own, i, Function.comp_apply] using hBdy
        have hInWinP : back z ∈ winAnchor := (R₀ i.val).subset ((E₀.buffer i.val).2 hInWidth).1
        have hInDom : back z ∈ N.domain := (R₀ i.val).packet.inDomain hInWinP
        exact ⟨⟨⟨hVis, hInSrc⟩, hInDom⟩, hInWinP, anc.2.2.1⟩
      exact ⟨V, hSmoothBack.continuousOn.isOpen_inter_preimage hV₀ N.openDomain,
        fun z hz => (hZ_sub z hz).1, inter_subset_left, fun _ hz => hz.2,
        fun z hz => (hZ_sub z hz).2.1,
        fun z _ => congrFun (R₀ i.val).metric_eq (back z),
        fun z hz => (hZ_sub z hz).2.2, (R₀ i.val).tensor_eq⟩
    | inr k =>
      let j := room₁ k
      let own := site.chart (owner₁ j.val)
      let V₀ := obs.target ∩ (obs.symm : E n → M) ⁻¹' own.source
      let V := V₀ ∩ back ⁻¹' N.domain
      have hV₀ : IsOpen V₀ := obs.isOpen_inter_preimage_symm own.open_source
      have maximal (i : L₁) : site.chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M :=
        nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
      have hSmoothBack : ContDiffOn ℝ ∞ back V₀ := maximalTransition_contDiffOn (maximal _) (maximal _)
      have hZ_sub : ∀ z ∈ Z, z ∈ V ∧ back z ∈ winAnchor ∧ obs.symm z ∈ windows.window ownIdx := by
        intro z hz
        have hVis : z ∈ obs.target :=
          nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ (hSeenZ hz)
        have anc := twoPartition_right_letter_support_anchor R₁ E₁
          (twoPartitionPhaseRegister src₀ phase₁ other) waves cover₁ src₁ geom₁ room₁ layout₁
          w₀ w₁ hwLe bumps₁ coarseWin₁ δ B hB compare carried origins b o idx R_hit collar mesh k hit
          occupied seen z hz
        have hInSrc : obs.symm z ∈ own.source := by
          simpa only [FixedGaussianMaterial.chart, hSrc₁ k, own, j] using anc.1
        have hInBall8 : back z ∈ Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) := by
          simpa only [FixedGaussianMaterial.chart, hSrc₁ k, back, ownIdx, chosenChart, Sum.elim_inr, own, j, Function.comp_apply] using anc.2.1
        have hInWinP : back z ∈ winAnchor := (coarseWin₁ j).1 hInBall8
        have hInDom : back z ∈ N.domain := (R₁ j.val).packet.inDomain hInWinP
        exact ⟨⟨⟨hVis, hInSrc⟩, hInDom⟩, hInWinP, anc.2.2.1⟩
      exact ⟨V, hSmoothBack.continuousOn.isOpen_inter_preimage hV₀ N.openDomain,
        fun z hz => (hZ_sub z hz).1, inter_subset_left, fun _ hz => hz.2,
        fun z hz => (hZ_sub z hz).2.1,
        fun z _ => congrFun (R₁ j.val).metric_eq (back z),
        fun z hz => (hZ_sub z hz).2.2, (R₁ j.val).tensor_eq⟩
  obtain ⟨V, opV, entV, overlapV, domV, winZ, metZ, visitZ, hStress⟩ := hDomainData
  obtain ⟨O, op, entry, sub, _, slope, full⟩ := paidGeo c s small o ownIdx site.G regG site.slope h N
    metric hStress winAnchor V Z t Rrow K ht prices opV entV overlapV domV winZ metZ hSeenZ visitZ
    w₀ ell (Δ / 2) α₀ (max L₀ 1) limits.2.1 fit (Real.sqrt_nonneg _) limits.2.2.1 limits.2.2.2 α₀.property
    mapPrice.2.2.1 mapPrice.2.2.2
  have hOtarget : O ⊆ obs.target := sub.trans (overlapV.trans inter_subset_left)
  obtain ⟨p₁, p₂, pN, pθ, pr, physical⟩ := measured_grid_carrier_rates tensor site.slope
    (site.G ∘ (obs.symm : E n → M)) frame ident O Z ell Δ hpΔ.le J degree α₀ L₀
    (cost 1) (cost J) (1 + P₀ * K) (((J.factorial : ℝ) * A ^ J) * 2) value T full slope
  have actual := twoPartition_material_grid_source R₀ E₀ R₁ E₁ src₀ geom₀ room₀ src₁ geom₁ room₁
    w₀ w₁ hwLe bumps₀ wide₀ bumps₁ coarseWin₁ hSrc₁ other waves cover₀ layout₀ named₀ cover₁ layout₁ named₁
    δ B hB compare carried origins b o idx R_hit collar mesh occupied seen degree J m value nonneg
    bounded₀ bounded₁ dual basis rates budget orderPos x Δ O frame ident hSupp hMass op entry hOtarget
    (limits.2.2.1.trans limits.2.1) leΔ widthBand p₁ p₂ pN pθ
  obtain ⟨same, data, nom, frm, str, _, basisRead⟩ := actual.2 ref refCap close e det pr physical
  exact ⟨same, data, nom, frm, str, basisRead⟩

end TwoPartitionCarrierSource


end CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
