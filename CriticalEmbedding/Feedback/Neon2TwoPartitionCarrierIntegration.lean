import CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

/-!
# Two-Partition Band-0 ⊕ Band-1 Carrier & Four-Stage Integration Bridge (`Neon2TwoPartitionCarrierIntegration`)

Wires `Neon2TwoPartitionJointLLL.exists_twoPartition_charged_mixed_grid_packets` and
`calibrated_twoPartition_cluster_entry` directly to `MaterialGridCarrierSource` across ALL FOUR
quartic stages (`0`, `1`, Cross-stage `R`, and Stage `2` `U_4`) on ONE shared
`par : PhysicalFeedbackParameters n stage` and ONE pre-state `(rates, budget)` for:
- **Band 0** `(R₀, E₀, w₀)` on `Sum.inl` (`U₀`, `d₀ = √(h^e)`, `step₀ = d₀ * h^par.β`, `w₀ = 33 * h^(e/2 - e/640) / 128`),
- **Band 1** `(R₁, E₁, w₁)` on `Sum.inr` (`P₀`, `d₁ = √(h^(e + 2*par.β))`, `step₁ = d₁ * h^par.β`, `w₁ ≤ w₀`,
  whose coarse parent window satisfies `closedBall (R₁ j).center (8 * w₀) ⊆ (R₁ j).packet.window` and
  maps into `site.window (owner₁ j)` — automatic for `R₁ := originalSpatialSiteRoom_shrinkRadius R₀ (32 * d₀)`!).

Key architectural ingredients:
1. **Section 1 — Wide-Body Phase Extension & Two-Register Maps**:
   - `wideGaussianLocalPhase`: extends each Band-1 mode's affine phase `GaussianPrimary.phase` on
     `closedBall (R₁ j).center (8 * w₀)` (instead of `16 * d₀`), preserving the mode's phase germ
     identically on `cover₁.body k ⊆ (src₁ k).body` while ensuring affine-phase readout across the
     ENTIRE coarse solving ball `closedBall c (materialGridRadius n b)` under `A * (2*(n+1)*b) ≤ 4*w₀`!
   - `twoPartitionPhaseRegister`, `twoPartitionWaveRegister`, `twoPartitionObservedFrequency`:
     combined `Sum.inl ⊕ Sum.inr` phase, wavelength, and observed frequency registers agreeing
     identically on `Sum.inl` with `chargedPhaseRegister` / `chargedWaveRegister`.
   - `twoPartitionEnlargedWindow`, `twoPartition_left_enlarged_support_anchor`, `twoPartition_left_enlarged_lattice_letter_at`,
     `twoPartition_right_letter_support_anchor`, & `twoPartition_right_lattice_letter_at`: proves
     full closed-ball phase germ, `site.window` membership, and `ChargedLatticeLetterAt` at the
     **coarse width `w₀`** for every active Band-0 or Band-1 letter hitting an enlarged 1-hop / 2-hop window!

2. **Section 2 — Two-Partition Closed-Ball Phase Jets & `MaterialGridCarrierSource`**:
   - `twoPartition_closed_ball_phase_jets`: bounds all positive phase derivatives `1 ≤ k ≤ N + 1`
     on the entire solving ball for ANY word `m` supported in the enlarged union palette `pal₀ ∪ pal₁`.
   - `twoPartition_word_band_and_coeff`: proves BOTH uniform fine (`x = e + 2 * par.β`, for Cross-Stage `R`
     and Stage 2 `U_4` including pure-left words!) AND Band-0 coarse (`x = e`, for Stage 0 `Y` and Stage 1 `Z`!).
   - `twoPartition_material_grid_source` & `twoPartition_grid_carrier_from_paid_rows`: constructs
     `MaterialGridCarrierSource` on ONE pre-state `(measuredGridInverseRates, measuredGridKernelCosts)`
     using an active anchor letter from EITHER Band 0 (`Sum.inl`) OR Band 1 (`Sum.inr`)!

3. **Section 3 — Two-Partition Enlarged Cell Words, Reference Jacobians & Determinant Transfer**:
   - `twoPartitionTransitionPrice` & `twoPartition_reference_jacobians`: cross-partition transition
     Jacobian + Hessian comparison `‖C - Z‖ ≤ B^3 * (t₁ + cut₁)` for any pair `(a, k)` across Band 0 ⊕ Band 1.
   - `twoPartition_grid_det_from_first_center`: transfers `materialGridCenterMatrix` determinant from
     either a Band-0 or Band-1 donor lattice center to the observing cell center `z`.
   - `exists_enlarged_lattice_reference_entry_with_span` & `twoPartition_enlarged_palette_inclusions`:
     absorbs arbitrary pre-state 1-hop / 2-hop palette radii `C_cell_0 * d₀ * h^(-par.β)` and `C_cell_1 * d₀`
     with ZERO extra exponent loss!
   - `twoPartition_visible_radial_cell_words_of_covers` & `twoPartition_visible_radial_cell_words`:
     proves every multi-letter word `m` supported in the enlarged union palette `pal₀ ∪ pal₁` with
     `∑ |m l| ≤ 4` lifts to a `Node`-word in `registeredClusterTests zone` of
     `exists_twoPartition_charged_mixed_grid_packets`!
   - `twoPartitionCoordPullback`: builds the exact `StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n)`
     transition pullback with pre-state inverse norm bound `≤ B`.

4. **Section 4 — End-to-End Two-Partition Four-Stage Carrier Oracle**:
   - `materialGridKernelCosts_rates_idempotent`, `materialGridCarrierSource_kernelRates`,
     `materialGridCarrierSource_lower_order`, & `materialGridCarrierSource_congr_support`:
     kernel-rate stabilization, arbitrary order-ladder reduction (`J ≤ J_max`), and `live_both → live_L`
     support-congruence transport.
   - `twoPartition_carrier_from_joint_packets_of_covers` & `twoPartition_carrier_from_joint_packets`:
     turns `(packets₀, packets₁)` from `exists_twoPartition_charged_mixed_grid_packets` directly into
     BOTH uniform-fine (`e + 2 * β`) and Band-0 coarse (`e`) `MaterialGridCarrierSource` for EVERY
     multi-letter word `m` supported in the enlarged union palette `pal₀ ∪ pal₁` with `∑ |m l| ≤ 4`.
   - `twoPartition_all_four_stages_carrier_sources` & `twoPartition_four_stage_driven_oracles`:
     simultaneous corollaries covering Stage `0` (`deg 2, x = e`), Stage `1` (`deg 3, x = e`),
     Cross-stage `R` (`deg 3, x = e + 2 * β`), and Stage `2` `U_4` (`deg 4, x = e + 2 * β`) on ONE shared
     `par`, ONE pre-state `(rawRates, budget)` at `J_max`, and ONE joint Band-0 ⊕ Band-1 packet draw!
-/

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
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
open scoped AtlasParameterInstances

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

universe u v

/-! ## Section 1: Wide-Body Phase Extension & Two-Register Maps -/

section WidePhaseExtension

/-- Extend the affine Gaussian phase of `mat : FixedGaussianMaterial site` on an arbitrary compact
subset `wideBody ⊆ mat.chart.target` (in particular the coarse `8 * w₀` room ball for Band 1!). -/
def wideGaussianLocalPhase {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    (mat : FixedGaussianMaterial site)
    (wideBody : Set (E n)) (compactWide : IsCompact wideBody)
    (wideTarget : wideBody ⊆ mat.chart.target) : LocalMaterialPhase n M where
  chart := mat.chart
  smoothChart := nativeChart_mem_maximalAtlas (site.atlas.smoothChart mat.source) _ _
  domain := mat.chart.target
  openDomain := mat.chart.open_target
  inChart := Subset.rfl
  body := wideBody
  compactBody := compactWide
  bodyIn := wideTarget
  phase := GaussianPrimary.phase mat.frequency mat.center
  regular := (mat.frequency.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn

/-- Exact analogue of `FixedGaussianMaterial.live_phase_jet` for `wideGaussianLocalPhase`:
anywhere in `wideBody` whose manifold point lies in `site.window mat.source`, the extended phase
agrees locally with the affine phase and satisfies the exact `integerPacketTransitionCost` jet bound. -/
theorem wideGaussianLocalPhase_live_phase_jet {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    (mat : FixedGaussianMaterial site)
    (wideBody : Set (E n)) (compactWide : IsCompact wideBody)
    (wideTarget : wideBody ⊆ mat.chart.target)
    (o : L) (x : E n) (obs : x ∈ site.obs o)
    (inSource : (site.chart o).symm x ∈ mat.chart.source)
    (inWide : mat.chart ((site.chart o).symm x) ∈ wideBody)
    (inWindow : (site.chart o).symm x ∈ site.window mat.source)
    (N : ℕ) :
    let ob := site.chart o
    let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let ext := extendMaterialPhase (wideGaussianLocalPhase mat wideBody compactWide wideTarget)
    let φ := ext.phase ∘ (ob.symm : E n → M)
    (φ =ᶠ[𝓝 x] fun y => mat.frequency (mat.chart (ob.symm y) - mat.center)) ∧
    ∀ k, 1 ≤ k → k ≤ N + 1 → ‖iteratedFDeriv ℝ k φ x‖ ≤ ‖mat.frequency‖ * T ^ k := by
  intro ob T ext φ
  have target : x ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ obs
  let g := (mat.chart : M → E n) ∘ (ob.symm : E n → M)
  have maximal (i : L) : site.chart i ∈ maximalAtlas 𝓘(ℝ, E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have smooth : ContDiffAt ℝ ∞ g x :=
    (maximalTransition_contDiffOn (maximal mat.source) (maximal o)).contDiffAt
      ((ob.isOpen_inter_preimage_symm mat.chart.open_source).mem_nhds ⟨target, inSource⟩)
  have localPhase : φ =ᶠ[𝓝 x] fun y => mat.frequency (mat.chart (ob.symm y) - mat.center) :=
    (ext.observed_germ ob target inSource inWide).symm
  let ξ := mat.frequency
  let F := ((ξ : E n → ℝ) ∘ g) - (fun _ : E n => ξ mat.center)
  have germ : φ =ᶠ[𝓝 x] F := by
    filter_upwards [localPhase] with y hy
    change φ y = mat.frequency (mat.chart (ob.symm y)) - mat.frequency mat.center
    rw [hy, map_sub]
  refine ⟨localPhase, ?_⟩
  intro k one enough
  have linear : ContDiffAt ℝ ∞ ((ξ : E n → ℝ) ∘ g) x := ξ.contDiff.contDiffAt.comp x smooth
  have linK : ContDiffAt ℝ k ((ξ : E n → ℝ) ∘ g) x := linear.of_le (by simp)
  have jet : iteratedFDeriv ℝ k F x = ξ.compContinuousMultilinearMap (iteratedFDeriv ℝ k g x) := by
    rw [show F = ((ξ : E n → ℝ) ∘ g) - (fun _ : E n => ξ mat.center) from rfl,
      iteratedFDeriv_sub_apply linK contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : k ≠ 0) (ξ mat.center),
      Pi.zero_apply, sub_zero, ξ.iteratedFDeriv_comp_left smooth (by simp)]
  have chart := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds, jet]
  exact (ξ.norm_compContinuousMultilinearMap_le _).trans (mul_le_mul_of_nonneg_left
    (chart.2 site.center site.scale site.smallScale mat.source o x obs inWindow k one (by omega))
    (norm_nonneg ξ))

/-- Whenever `mat.body ⊆ wideBody`, `wideGaussianLocalPhase` agrees locally (`=ᶠ[𝓝 x]`) with
`mat.extension` at every point of `mat.body`! Thus replacing `(src₁ k).extension` by the wide-body
extension leaves every mode derivative and velocity window on `cover₁.body k ⊆ (src₁ k).body` unchanged. -/
theorem wideGaussianLocalPhase_congr_on_body {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    (mat : FixedGaussianMaterial site)
    (wideBody : Set (E n)) (compactWide : IsCompact wideBody)
    (wideTarget : wideBody ⊆ mat.chart.target) (hSub : mat.body ⊆ wideBody)
    (o : L) (x : E n) (hx : x ∈ (site.chart o).target)
    (inSource : (site.chart o).symm x ∈ mat.chart.source)
    (inBody : mat.chart ((site.chart o).symm x) ∈ mat.body) :
    (extendMaterialPhase (wideGaussianLocalPhase mat wideBody compactWide wideTarget)).phase ∘
      ((site.chart o).symm : E n → M) =ᶠ[𝓝 x]
      mat.extension.phase ∘ ((site.chart o).symm : E n → M) := by
  have h1 := ((extendMaterialPhase (wideGaussianLocalPhase mat wideBody compactWide wideTarget)).observed_germ
    (site.chart o) hx inSource (hSub inBody)).symm
  have h2 := (mat.extension.observed_germ (site.chart o) hx inSource inBody)
  exact h1.trans h2

/-- Wide-body Band-1 phase function: extends each Band-1 mode's affine Gaussian phase across the
coarse `8 * w₀` room ball (`wideGaussianLocalPhase`), so every theorem in this file shares one
definitionally identical Band-1 phase register. -/
def twoPartitionWideBand1Phase
    {n h : ℕ} {L M : Type*} {Hh : L → Type*} {S : Type}
    [Fintype L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner₁ : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner₁ xm) tensor metric
      (laws (owner₁ xm)) (bodies (owner₁ xm)) r xm)
    (E₁ : ReachedGaussianPartition R₁)
    {k₁ : ℕ}
    (src₁ : Fin k₁ → FixedGaussianMaterial site)
    (room₁ : Fin k₁ → ↥E₁.labels)
    (w₀ : {t : ℝ // 0 < t})
    (coarseWin₁ : ∀ j : ↥E₁.labels,
      Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
      (site.chart (owner₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
        site.window (owner₁ j.val))
    (hSrc₁ : ∀ k, (src₁ k).source = owner₁ (room₁ k).val) : Fin k₁ → M → ℝ := fun k =>
  let j := room₁ k
  have wideTarget : Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (src₁ k).chart.target := by
    have hsub := ((coarseWin₁ j).1.trans (R₁ j.val).packet.inDomain).trans (R₁ j.val).normal.inside
    simpa only [FixedGaussianMaterial.chart, hSrc₁ k] using hsub
  (extendMaterialPhase (wideGaussianLocalPhase (src₁ k)
    (Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ))) (isCompact_closedBall _ _) wideTarget)).phase

/-- Combined two-partition phase register: Band-0 (`Sum.inl`) uses `(src₀ j).extension.phase`,
Band-1 (`Sum.inr`) uses `phase₁ k` (instantiated with the wide-body `8 * w₀` extension). -/
def twoPartitionPhaseRegister {n k₀ k₁ : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    (src₀ : Fin k₀ → FixedGaussianMaterial site)
    (phase₁ : Fin k₁ → M → ℝ) (other : (ℕ ⊕ ℕ) → M → ℝ) : (ℕ ⊕ ℕ) → M → ℝ
  | .inl j => if h : j < k₀ then (src₀ ⟨j, h⟩).extension.phase else other (.inl j)
  | .inr k => if h : k < k₁ then phase₁ ⟨k, h⟩ else other (.inr k)

/-- Combined two-partition wavelength register: `d₀^2` on `Sum.inl` (`j < k₀`) and `d₁^2` on `Sum.inr` (`k < k₁`). -/
def twoPartitionWaveRegister (k₀ k₁ : ℕ) (d₀ d₁ : ℝ) (later : (ℕ ⊕ ℕ) → ℝ) : (ℕ ⊕ ℕ) → ℝ
  | .inl j => if j < k₀ then d₀ ^ 2 else later (.inl j)
  | .inr k => if k < k₁ then d₁ ^ 2 else later (.inr k)

/-- Combined two-partition observed frequency map on `Sum.inl ⊕ Sum.inr`. -/
def twoPartitionObservedFrequency {n k₀ k₁ : ℕ} {L M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M]
    (charts : L → OpenPartialHomeomorph M (E n))
    (geom₀ : Fin k₀ → L × E n × StrongDual ℝ (E n))
    (geom₁ : Fin k₁ → L × E n × StrongDual ℝ (E n))
    (other : (ℕ ⊕ ℕ) → M → ℝ) (obs : OpenPartialHomeomorph M (E n)) (z : E n) :
    (ℕ ⊕ ℕ) → StrongDual ℝ (E n)
  | .inl j =>
    if h : j < k₀ then
      (geom₀ ⟨j, h⟩).2.2.comp (fderiv ℝ ((charts (geom₀ ⟨j, h⟩).1 : M → E n) ∘ (obs.symm : E n → M)) z)
    else fderiv ℝ (other (.inl j) ∘ (obs.symm : E n → M)) z
  | .inr k =>
    if h : k < k₁ then
      (geom₁ ⟨k, h⟩).2.2.comp (fderiv ℝ ((charts (geom₁ ⟨k, h⟩).1 : M → E n) ∘ (obs.symm : E n → M)) z)
    else fderiv ℝ (other (.inr k) ∘ (obs.symm : E n → M)) z

theorem twoPartitionPhaseRegister_eq_left {n k₀ k₁ : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    (src₀ : Fin k₀ → FixedGaussianMaterial site) (phase₁ : Fin k₁ → M → ℝ)
    (other otherL : (ℕ ⊕ ℕ) → M → ℝ) (hOther : ∀ j, other (.inl j) = otherL (.inl j)) (j : ℕ) :
    twoPartitionPhaseRegister src₀ phase₁ other (.inl j) =
      chargedPhaseRegister src₀ otherL (.inl j) := by
  simp only [twoPartitionPhaseRegister, chargedPhaseRegister, hOther]

theorem twoPartitionWaveRegister_eq_left (k₀ k₁ : ℕ) (d₀ d₁ : ℝ)
    (later laterL : (ℕ ⊕ ℕ) → ℝ) (hLater : ∀ j, later (.inl j) = laterL (.inl j)) (j : ℕ) :
    twoPartitionWaveRegister k₀ k₁ d₀ d₁ later (.inl j) =
      chargedWaveRegister k₀ d₀ laterL (.inl j) := by
  simp only [twoPartitionWaveRegister, chargedWaveRegister, hLater]

private theorem cover_primary_eq_inl {n : ℕ} {L M : Type*} [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (cover : MixedPrimaryCover site U) (named : ∀ a, U.label a = Finsupp.single (Sum.inl a.val) 1)
    (a : Fin U.weight.count) : cover.primary a = Sum.inl a.val := by
  by_contra different
  rcases cover.label a with pos | neg
  · have eqn := congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℤ => f (Sum.inl a.val)) ((named a).symm.trans pos)
    simp [Finsupp.single_apply, different, Ne.symm different] at eqn
  · have eqn := congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℤ => f (Sum.inl a.val)) ((named a).symm.trans neg)
    simp [Finsupp.single_apply, different, Ne.symm different] at eqn

private theorem cover_primary_eq_inr {n : ℕ} {L M : Type*} [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {P : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (cover : MixedPrimaryCover site P) (named : ∀ b, P.label b = Finsupp.single (Sum.inr b.val) 1)
    (b : Fin P.weight.count) : cover.primary b = Sum.inr b.val := by
  by_contra different
  rcases cover.label b with pos | neg
  · have eqn := congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℤ => f (Sum.inr b.val)) ((named b).symm.trans pos)
    simp [Finsupp.single_apply, different, Ne.symm different] at eqn
  · have eqn := congrArg (fun f : (ℕ ⊕ ℕ) →₀ ℤ => f (Sum.inr b.val)) ((named b).symm.trans neg)
    simp [Finsupp.single_apply, different, Ne.symm different] at eqn

/-- Enlarged chart palette window of radius `R_hit` around `nativeGridCenter (origins o) b idx`,
intersected with `(site.chart o).target`. Subsumes `nativeGridPaletteWindow` (at `R_hit = (n + 1) * b`),
1-hop Band-1 palettes (`C_cell_1 * b`), and 1-hop / 2-hop Band-0 Hermite palettes (`C_cell_0 * b * h^(-β)`). -/
def twoPartitionEnlargedWindow {n : ℕ} {L M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (origins : L → E n) (b : {t : ℝ // 0 < t})
    (o : L) (idx : Fin n → ℤ) (R_hit : ℝ) : Set (E n) :=
  (site.chart o).target ∩ Metric.closedBall (nativeGridCenter (origins o) b idx) R_hit

theorem nativeGridPaletteWindow_subset_enlarged {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (origins : L → E n) (b : {t : ℝ // 0 < t})
    (o : L) (idx : Fin n → ℤ) {R_hit : ℝ} (hR : ((n : ℝ) + 1) * (b : ℝ) ≤ R_hit) :
    nativeGridPaletteWindow site origins b o idx ⊆
      twoPartitionEnlargedWindow site origins b o idx R_hit := fun _ hy =>
  ⟨hy.1, Metric.mem_closedBall.mpr
    ((original_charged_palette_center_radius site origins b o idx hy).trans hR)⟩

theorem mem_twoPartitionEnlargedWindow_of_source_ball {n : ℕ} {L M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (origins : L → E n) (b : {t : ℝ // 0 < t})
    (o : L) (idx : Fin n → ℤ) {R_hit : ℝ} {y : M}
    (hySrc : y ∈ (site.chart o).source)
    (hyBall : dist (site.chart o y) (nativeGridCenter (origins o) b idx) ≤ R_hit) :
    site.chart o y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit ∧
      (site.chart o).symm (site.chart o y) = y :=
  ⟨⟨(site.chart o).map_source hySrc, Metric.mem_closedBall.mpr hyBall⟩, (site.chart o).left_inv hySrc⟩

theorem fourierCellPrimaryPalette_mono {n : ℕ} {L M : Type*} [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (installed : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (cover : MixedPrimaryCover installed W) (o : L) {O₁ O₂ : Set (E n)} (hSub : O₁ ⊆ O₂) :
    fourierCellPrimaryPalette installed W cover o O₁ ⊆
      fourierCellPrimaryPalette installed W cover o O₂ := by
  classical
  intro l hl
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨_, y, hy, hmem⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, y, hSub hy, hmem⟩, rfl⟩

/-- **Band-0 Enlarged-Window Closed-Ball Support Anchor**:
Generalizes `ReachedGaussianPartition.charged_buffered_closed_ball_support_anchor` from
`nativeGridPaletteWindow` to ANY `twoPartitionEnlargedWindow site origins b o idx R_hit`
(including 1-hop and 2-hop Band-0 Hermite rooms of radius `C_cell_0 * d₀ * h^(-par.β)`!). -/
theorem twoPartition_left_enlarged_support_anchor
    {n h : ℕ} {L M : Type*} {Hh : L → Type*} {S : Type}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner₀ : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner₀ xm) tensor metric
      (laws (owner₀ xm)) (bodies (owner₀ xm)) r xm)
    (E₀ : ReachedGaussianPartition R₀)
    {U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (cover₀ : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (src₀ : Fin U.weight.count → FixedGaussianMaterial site)
    (geom₀ : Fin U.weight.count → L × E n × StrongDual ℝ (E n))
    (room₀ : Fin U.weight.count → ↥E₀.labels)
    (layout₀ : E₀.ChargedBufferedLayout R₀ cover₀ src₀ geom₀ room₀)
    (w₀ : {t : ℝ // 0 < t})
    (bumps₀ : E₀.PhysicalBumps R₀ w₀) (wide₀ : ∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val)
    (δ A : ℝ) (hA : 1 ≤ A)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ A)
    (carried : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
    (origins : L → E n) (b : {t : ℝ // 0 < t}) (o : L) (idx : Fin n → ℤ) (R_hit : ℝ)
    (collar : (site.scale : ℝ) * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ δ)
    (mesh : A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ 4 * (w₀ : ℝ))
    (a : Fin U.weight.count)
    (hit : ∃ y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
      (site.chart o).symm y ∈ (site.chart (cover₀.source a)).symm '' cover₀.body a)
    (liveCell : (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation : 2 * materialGridRadius n b ≤ site.atlas.radius)
    (z : E n) (inBall : z ∈ Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)) :
    let obs := site.chart o
    let i := room₀ a
    obs.symm z ∈ (src₀ a).chart.source ∧
      (src₀ a).chart (obs.symm z) ∈ (src₀ a).body ∧
      obs.symm z ∈ site.window (owner₀ i.val) ∧
      ((src₀ a).extension.phase ∘ (obs.symm : E n → M) =ᶠ[𝓝 z]
        fun y => (geom₀ a).2.2 ((site.chart (geom₀ a).1) (obs.symm y) - (geom₀ a).2.1)) ∧
      ∃ v ∈ cover₀.body a, dist ((src₀ a).chart (obs.symm z)) v ≤ A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) := by
  intro obs i
  let own := site.chart (owner₀ i.val)
  obtain ⟨y, seen, active⟩ := hit
  obtain ⟨source, bodyEq, supported⟩ := layout₀.2 a
  obtain ⟨ge, matched, cov, frequency, inMaterial⟩ := layout₀.1 a
  have hitAt : obs.symm y ∈ tsupport (E₀.amplitude R₀ i) := by
    apply supported
    simpa only [FixedGaussianMaterial.chart, matched] using active
  obtain ⟨_, _, inside₀, _, _, supports₀, _⟩ := bumps₀
  have jetHit : obs.symm y ∈ tsupport (materialPhysicalBump own (R₀ i.val).center w₀) := by
    rw [← supports₀ i, ← materialSquareAmplitude_tsupport E₀.amplitudeBase i]
    exact hitAt
  obtain ⟨ownSource, inFour⟩ := materialPhysicalBump_support_read own (R₀ i.val).center w₀
    ((inside₀ i).trans inter_subset_right) jetHit
  have inRoom : own (obs.symm y) ∈ (R₀ i.val).active :=
    (inside₀ i (Metric.mem_closedBall.mpr inFour)).1
  have inOwn : obs.symm y ∈ site.window (owner₀ i.val) := by
    have core : own.symm (own (obs.symm y)) ∈ site.window (owner₀ i.val) :=
      (interior_subset ((R₀ i.val).source (subset_closure inRoom))).2
    rwa [own.left_inv ownSource] at core
  obtain ⟨u, hu⟩ := liveCell
  have marked := (nativeGridPaletteWindow_spec site origins b o idx).2.2 hu
  have insideBall := physicalGrid_closedBall_observed site origins b o idx ⟨u, hu⟩ observation
  have visible : z ∈ obs.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ (insideBall inBall)
  have inObserver : obs.symm u ∈ site.window o := by
    obtain ⟨x, hx, ex⟩ := hu
    have core := physicalGridMask_tsupport site.atlas site.center site.scale origins b o idx hx
    rw [← ex, obs.left_inv (site.atlas.subordinate o core)]
    exact carried o core
  let c₀ := nativeGridCenter (origins o) b idx
  have fromU : dist u c₀ ≤ ((n : ℝ) + 1) * (b : ℝ) :=
    original_charged_palette_center_radius site origins b o idx marked
  have fromY : dist y c₀ ≤ R_hit := Metric.mem_closedBall.mp seen.2
  have anchor : dist u y ≤ ((n : ℝ) + 1) * (b : ℝ) + R_hit := by
    have htri := dist_triangle u c₀ y
    rw [dist_comm c₀ y] at htri
    linarith only [htri, fromU, fromY]
  have lower : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with zero | positive
      · simp [zero]
      · have one : 1 ≤ (n : ℝ) := by exact_mod_cast positive
        nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) (sub_nonneg.mpr one)]
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, sq⟩
  have d : dist z y ≤ ((n : ℝ) + 1) * (b : ℝ) + R_hit := by
    have fromZ : dist z c₀ ≤ ((n : ℝ) + 1) * (b : ℝ) :=
      (Metric.mem_closedBall.mp inBall).trans
        (mul_le_mul_of_nonneg_right (add_le_add_right lower 1) b.property.le)
    have htri := dist_triangle z c₀ y
    rw [dist_comm c₀ y] at htri
    linarith only [htri, fromZ, fromY]
  have stepU : (site.scale : ℝ) * dist u y ≤ δ :=
    (mul_le_mul_of_nonneg_left anchor site.scale.property.le).trans collar
  have stepZ : (site.scale : ℝ) * dist z y ≤ δ :=
    (mul_le_mul_of_nonneg_left d site.scale.property.le).trans collar
  have stepU₀ : (site.scale : ℝ) * dist (obs (obs.symm u)) (obs (obs.symm y)) ≤ δ := by
    simpa only [obs.right_inv marked.1, obs.right_inv seen.1] using stepU
  have stepZ₀ : (site.scale : ℝ) * dist (obs (obs.symm z)) (obs (obs.symm y)) ≤ δ := by
    simpa only [obs.right_inv visible, obs.right_inv seen.1] using stepZ
  obtain ⟨reach, jump⟩ := compare site.center site.scale o (owner₀ i.val)
    (obs.symm y) (obs.symm u) (obs.symm z) inOwn inObserver
    (obs.map_target visible) (obs.map_target seen.1) stepU₀ stepZ₀
  have ownerJump : dist (own (obs.symm z)) (own (obs.symm y)) ≤ A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) := by
    have bound : A * dist z y ≤ A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) :=
      mul_le_mul_of_nonneg_left d (zero_le_one.trans hA)
    exact jump.trans (by simpa only [obs.right_inv visible, obs.right_inv seen.1] using bound)
  have inEight : dist (own (obs.symm z)) (R₀ i.val).center ≤ 8 * (w₀ : ℝ) := by
    have tri := dist_triangle (own (obs.symm z)) (own (obs.symm y)) (R₀ i.val).center
    linarith only [tri, ownerJump, mesh, inFour]
  have inWidth : own (obs.symm z) ∈ Metric.closedBall (R₀ i.val).center (E₀.width i.val) :=
    Metric.closedBall_subset_closedBall (wide₀ i) (Metric.mem_closedBall.mpr inEight)
  have live : obs.symm z ∈ (src₀ a).chart.source := by
    simpa only [FixedGaussianMaterial.chart, source, own] using reach
  have inBody : (src₀ a).chart (obs.symm z) ∈ (src₀ a).body := by
    rw [bodyEq]
    simpa only [FixedGaussianMaterial.chart, source, own] using inWidth
  have inWin : obs.symm z ∈ site.window (owner₀ i.val) := by
    have hmem : own.symm (own (obs.symm z)) ∈ site.window (owner₀ i.val) :=
      (interior_subset ((R₀ i.val).source (subset_closure ((E₀.buffer i.val).2 inWidth).1))).2
    rwa [own.left_inv reach] at hmem
  obtain ⟨v, hv, back⟩ := active
  have chartAt : (src₀ a).chart (obs.symm y) = v := by
    have touch : (src₀ a).chart.symm v = obs.symm y := by
      simpa only [FixedGaussianMaterial.chart, matched] using back
    rw [← touch, (src₀ a).chart.right_inv ((src₀ a).target (inMaterial hv))]
  refine ⟨live, inBody, inWin, ?_, v, hv, ?_⟩
  · have germ := ((src₀ a).extension.observed_germ obs visible live inBody).symm
    change (src₀ a).extension.phase ∘ (obs.symm : E n → M) =ᶠ[𝓝 z]
      fun y => (src₀ a).frequency ((src₀ a).chart (obs.symm y) - (src₀ a).center) at germ
    simpa only [FixedGaussianMaterial.chart, matched, ge, cov, frequency] using germ
  · rw [← chartAt]
    simpa only [FixedGaussianMaterial.chart, source, own] using ownerJump

/-- **Band-0 Enlarged-Window `ChargedLatticeLetterAt`**:
Every Band-0 letter hitting `twoPartitionEnlargedWindow site origins b o idx R_hit` satisfies
`ChargedLatticeLetterAt` at coarse width `w₀` and step `A * (((n : ℝ) + 1) * b + R_hit)`. -/
theorem twoPartition_left_enlarged_lattice_letter_at
    {n h : ℕ} {L M : Type*} {Hh : L → Type*} {S : Type}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner₀ : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner₀ xm) tensor metric
      (laws (owner₀ xm)) (bodies (owner₀ xm)) r xm)
    (E₀ : ReachedGaussianPartition R₀)
    {U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (cover₀ : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (src₀ : Fin U.weight.count → FixedGaussianMaterial site)
    (geom₀ : Fin U.weight.count → L × E n × StrongDual ℝ (E n))
    (room₀ : Fin U.weight.count → ↥E₀.labels)
    (layout₀ : E₀.ChargedBufferedLayout R₀ cover₀ src₀ geom₀ room₀)
    (w₀ : {t : ℝ // 0 < t})
    (bumps₀ : E₀.PhysicalBumps R₀ w₀) (wide₀ : ∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val)
    (δ A : ℝ) (hA : 1 ≤ A)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ A)
    (carried : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
    (origins : L → E n) (b : {t : ℝ // 0 < t}) (o : L) (idx : Fin n → ℤ) (R_hit : ℝ)
    (collar : (site.scale : ℝ) * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ δ)
    (mesh : A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ 4 * (w₀ : ℝ))
    (a : Fin U.weight.count)
    (hit : ∃ y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
      (site.chart o).symm y ∈ (site.chart (cover₀.source a)).symm '' cover₀.body a)
    (liveCell : (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation : 2 * materialGridRadius n b ≤ site.atlas.radius)
    (z : E n) (inBall : z ∈ Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b))
    (cut : ℝ) (smallBody : cover₀.body a ⊆ Metric.closedBall (src₀ a).center cut)
    (atCenter : (src₀ a).center ∈ Metric.closedBall (R₀ (room₀ a).val).center (E₀.width (room₀ a).val)) :
    ChargedLatticeLetterAt site (owner₀ (room₀ a).val) (R₀ (room₀ a).val).center (src₀ a).center
      (w₀ : ℝ) (A * (((n : ℝ) + 1) * (b : ℝ) + R_hit)) cut ((site.chart o).symm z) := by
  let i := room₀ a
  let own := site.chart (owner₀ i.val)
  let p := (site.chart o).symm z
  obtain ⟨srcEq, _, supported⟩ := layout₀.2 a
  have anchor := twoPartition_left_enlarged_support_anchor R₀ E₀ phase wave cover₀ src₀ geom₀ room₀
    layout₀ w₀ bumps₀ wide₀ δ A hA compare carried origins b o idx R_hit collar mesh a hit
    liveCell observation z inBall
  have centerTarget : (src₀ a).center ∈ own.target := ((E₀.buffer i.val).2 atCenter).2
  obtain ⟨v, hv, nearPoint⟩ := anchor.2.2.2.2
  have step : dist (own p) v ≤ A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) := by
    simpa only [own, p, i, FixedGaussianMaterial.chart, srcEq] using nearPoint
  have vTarget : v ∈ own.target := by
    have access := (src₀ a).target ((layout₀.1 a).2.2.2.2 hv)
    simpa only [own, i, FixedGaussianMaterial.chart, srcEq] using access
  have support : own.symm v ∈ tsupport (E₀.amplitude R₀ i) := by
    apply supported
    exact ⟨v, hv, by simp only [own, i, FixedGaussianMaterial.chart, srcEq]⟩
  obtain ⟨_, _, inner, _, _, supports, _⟩ := bumps₀
  have used : own.symm v ∈ tsupport (materialPhysicalBump own (R₀ i.val).center w₀) := by
    rw [← supports i, ← materialSquareAmplitude_tsupport E₀.amplitudeBase i]
    exact support
  have four : dist v (R₀ i.val).center ≤ 4 * (w₀ : ℝ) := by
    have h4 := (materialPhysicalBump_support_read own (R₀ i.val).center w₀
      ((inner i).trans inter_subset_right) used).2
    rwa [own.right_inv vTarget] at h4
  exact ⟨anchor.2.2.1, centerTarget,
    (dist_triangle (own p) v _).trans (add_le_add step four),
    (dist_triangle (own p) v _).trans (add_le_add step (Metric.mem_closedBall.mp (smallBody hv)))⟩

/-- **Band-1 Wide-Room Enlarged-Window Closed-Ball Support Anchor**:
Even when Band 1 has tiny flight width `w₁ ≤ w₀` (e.g. `w₁ = d₀`), as soon as its coarse parent
room contains `closedBall (R₁ j).center (8 * w₀) ⊆ (R₁ j).packet.window` (and maps into
`site.window (owner₁ j)`), ANY Band-1 letter hitting `twoPartitionEnlargedWindow site origins b o idx R_hit`
satisfying `A * (((n : ℝ) + 1) * b + R_hit) ≤ 4 * w₀` stays inside `closedBall (R₁ j).center (8 * w₀)` across
the ENTIRE solving ball `closedBall c (materialGridRadius n b)`, with exact affine phase germ from
`wideGaussianLocalPhase`! -/
theorem twoPartition_right_letter_support_anchor
    {n h : ℕ} {L M : Type*} {Hh : L → Type*} {S : Type}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner₁ : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner₁ xm) tensor metric
      (laws (owner₁ xm)) (bodies (owner₁ xm)) r xm)
    (E₁ : ReachedGaussianPartition R₁)
    {P : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (cover₁ : MixedPrimaryCover (site.withMaterialPhases phase wave) P)
    (src₁ : Fin P.weight.count → FixedGaussianMaterial site)
    (geom₁ : Fin P.weight.count → L × E n × StrongDual ℝ (E n))
    (room₁ : Fin P.weight.count → ↥E₁.labels)
    (layout₁ : E₁.ChargedBufferedLayout R₁ cover₁ src₁ geom₁ room₁)
    (w₀ w₁ : {t : ℝ // 0 < t}) (hwLe : (w₁ : ℝ) ≤ (w₀ : ℝ))
    (bumps₁ : E₁.PhysicalBumps R₁ w₁)
    (coarseWin₁ : ∀ j : ↥E₁.labels,
      Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
      (site.chart (owner₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
        site.window (owner₁ j.val))
    (δ A : ℝ) (hA : 1 ≤ A)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ A)
    (carried : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
    (origins : L → E n) (b : {t : ℝ // 0 < t}) (o : L) (idx : Fin n → ℤ) (R_hit : ℝ)
    (collar : (site.scale : ℝ) * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ δ)
    (mesh : A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ 4 * (w₀ : ℝ))
    (k : Fin P.weight.count)
    (hit : ∃ y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
      (site.chart o).symm y ∈ (site.chart (cover₁.source k)).symm '' cover₁.body k)
    (liveCell : (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation : 2 * materialGridRadius n b ≤ site.atlas.radius)
    (z : E n) (inBall : z ∈ Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)) :
    let obs := site.chart o
    let j := room₁ k
    let own := site.chart (owner₁ j.val)
    let wideBody := Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ))
    have wideTarget : wideBody ⊆ (src₁ k).chart.target := by
      have hsub := ((coarseWin₁ j).1.trans (R₁ j.val).packet.inDomain).trans (R₁ j.val).normal.inside
      simpa only [FixedGaussianMaterial.chart, (layout₁.2 k).1] using hsub
    let ext := extendMaterialPhase (wideGaussianLocalPhase (src₁ k) wideBody (isCompact_closedBall _ _) wideTarget)
    obs.symm z ∈ (src₁ k).chart.source ∧
      (src₁ k).chart (obs.symm z) ∈ wideBody ∧
      obs.symm z ∈ site.window (owner₁ j.val) ∧
      (ext.phase ∘ (obs.symm : E n → M) =ᶠ[𝓝 z]
        fun y => (geom₁ k).2.2 ((site.chart (geom₁ k).1) (obs.symm y) - (geom₁ k).2.1)) ∧
      ∃ v ∈ cover₁.body k, dist ((src₁ k).chart (obs.symm z)) v ≤ A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) := by
  intro obs j own wideBody wideTarget ext
  obtain ⟨y, seen, active⟩ := hit
  obtain ⟨source, _, supported⟩ := layout₁.2 k
  obtain ⟨ge, matched, cov, frequency, inMaterial⟩ := layout₁.1 k
  have hitAt : obs.symm y ∈ tsupport (E₁.amplitude R₁ j) := by
    apply supported
    simpa only [FixedGaussianMaterial.chart, matched] using active
  obtain ⟨_, _, inside₁, _, _, supports₁, _⟩ := bumps₁
  have jetHit : obs.symm y ∈ tsupport (materialPhysicalBump own (R₁ j.val).center w₁) := by
    rw [← supports₁ j, ← materialSquareAmplitude_tsupport E₁.amplitudeBase j]
    exact hitAt
  obtain ⟨ownSource, inFour⟩ := materialPhysicalBump_support_read own (R₁ j.val).center w₁
    ((inside₁ j).trans inter_subset_right) jetHit
  have inRoom : own (obs.symm y) ∈ (R₁ j.val).active :=
    (inside₁ j (Metric.mem_closedBall.mpr inFour)).1
  have inOwn : obs.symm y ∈ site.window (owner₁ j.val) := by
    have core : own.symm (own (obs.symm y)) ∈ site.window (owner₁ j.val) :=
      (interior_subset ((R₁ j.val).source (subset_closure inRoom))).2
    rwa [own.left_inv ownSource] at core
  obtain ⟨u, hu⟩ := liveCell
  have marked := (nativeGridPaletteWindow_spec site origins b o idx).2.2 hu
  have insideBall := physicalGrid_closedBall_observed site origins b o idx ⟨u, hu⟩ observation
  have visible : z ∈ obs.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ (insideBall inBall)
  have inObserver : obs.symm u ∈ site.window o := by
    obtain ⟨x, hx, ex⟩ := hu
    have core := physicalGridMask_tsupport site.atlas site.center site.scale origins b o idx hx
    rw [← ex, obs.left_inv (site.atlas.subordinate o core)]
    exact carried o core
  let c₀ := nativeGridCenter (origins o) b idx
  have fromU : dist u c₀ ≤ ((n : ℝ) + 1) * (b : ℝ) :=
    original_charged_palette_center_radius site origins b o idx marked
  have fromY : dist y c₀ ≤ R_hit := Metric.mem_closedBall.mp seen.2
  have anchor : dist u y ≤ ((n : ℝ) + 1) * (b : ℝ) + R_hit := by
    have htri := dist_triangle u c₀ y
    rw [dist_comm c₀ y] at htri
    linarith only [htri, fromU, fromY]
  have lower : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with zero | positive
      · simp [zero]
      · have one : 1 ≤ (n : ℝ) := by exact_mod_cast positive
        nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) (sub_nonneg.mpr one)]
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, sq⟩
  have d : dist z y ≤ ((n : ℝ) + 1) * (b : ℝ) + R_hit := by
    have fromZ : dist z c₀ ≤ ((n : ℝ) + 1) * (b : ℝ) :=
      (Metric.mem_closedBall.mp inBall).trans
        (mul_le_mul_of_nonneg_right (add_le_add_right lower 1) b.property.le)
    have htri := dist_triangle z c₀ y
    rw [dist_comm c₀ y] at htri
    linarith only [htri, fromZ, fromY]
  have stepU : (site.scale : ℝ) * dist u y ≤ δ :=
    (mul_le_mul_of_nonneg_left anchor site.scale.property.le).trans collar
  have stepZ : (site.scale : ℝ) * dist z y ≤ δ :=
    (mul_le_mul_of_nonneg_left d site.scale.property.le).trans collar
  have stepU₀ : (site.scale : ℝ) * dist (obs (obs.symm u)) (obs (obs.symm y)) ≤ δ := by
    simpa only [obs.right_inv marked.1, obs.right_inv seen.1] using stepU
  have stepZ₀ : (site.scale : ℝ) * dist (obs (obs.symm z)) (obs (obs.symm y)) ≤ δ := by
    simpa only [obs.right_inv visible, obs.right_inv seen.1] using stepZ
  obtain ⟨reach, jump⟩ := compare site.center site.scale o (owner₁ j.val)
    (obs.symm y) (obs.symm u) (obs.symm z) inOwn inObserver
    (obs.map_target visible) (obs.map_target seen.1) stepU₀ stepZ₀
  have ownerJump : dist (own (obs.symm z)) (own (obs.symm y)) ≤ A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) := by
    have bound : A * dist z y ≤ A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) :=
      mul_le_mul_of_nonneg_left d (zero_le_one.trans hA)
    exact jump.trans (by simpa only [obs.right_inv visible, obs.right_inv seen.1] using bound)
  have inEight : dist (own (obs.symm z)) (R₁ j.val).center ≤ 8 * (w₀ : ℝ) := by
    have tri := dist_triangle (own (obs.symm z)) (own (obs.symm y)) (R₁ j.val).center
    linarith only [tri, ownerJump, mesh, inFour, hwLe]
  have live : obs.symm z ∈ (src₁ k).chart.source := by
    simpa only [FixedGaussianMaterial.chart, source, own] using reach
  have inBody : (src₁ k).chart (obs.symm z) ∈ wideBody := by
    apply Metric.mem_closedBall.mpr
    simpa only [FixedGaussianMaterial.chart, source, own] using inEight
  have inWin : obs.symm z ∈ site.window (owner₁ j.val) := by
    have hmem : own.symm (own (obs.symm z)) ∈ site.window (owner₁ j.val) :=
      (coarseWin₁ j).2 ⟨own (obs.symm z), Metric.mem_closedBall.mpr inEight, rfl⟩
    rwa [own.left_inv reach] at hmem
  obtain ⟨v, hv, back⟩ := active
  have chartAt : (src₁ k).chart (obs.symm y) = v := by
    have touch : (src₁ k).chart.symm v = obs.symm y := by
      simpa only [FixedGaussianMaterial.chart, matched] using back
    rw [← touch, (src₁ k).chart.right_inv ((src₁ k).target (inMaterial hv))]
  refine ⟨live, inBody, inWin, ?_, v, hv, ?_⟩
  · have germ := (ext.observed_germ obs visible live inBody).symm
    change ext.phase ∘ (obs.symm : E n → M) =ᶠ[𝓝 z]
      fun y => (src₁ k).frequency ((src₁ k).chart (obs.symm y) - (src₁ k).center) at germ
    simpa only [FixedGaussianMaterial.chart, matched, ge, cov, frequency] using germ
  · rw [← chartAt]
    simpa only [FixedGaussianMaterial.chart, source, own] using ownerJump

/-- **Band-1 Coarse-Width Enlarged-Window `ChargedLatticeLetterAt`**:
Every active Band-1 letter (`w₁ ≤ w₀`) hitting `twoPartitionEnlargedWindow site origins b o idx R_hit`
satisfies `ChargedLatticeLetterAt` at the **COARSE width `w₀`**, so it composes directly with
`ChargedLatticeLetterAt.common_reference` alongside Band-0 letters! -/
theorem twoPartition_right_lattice_letter_at
    {n h : ℕ} {L M : Type*} {Hh : L → Type*} {S : Type}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner₁ : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner₁ xm) tensor metric
      (laws (owner₁ xm)) (bodies (owner₁ xm)) r xm)
    (E₁ : ReachedGaussianPartition R₁)
    {P : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (cover₁ : MixedPrimaryCover (site.withMaterialPhases phase wave) P)
    (src₁ : Fin P.weight.count → FixedGaussianMaterial site)
    (geom₁ : Fin P.weight.count → L × E n × StrongDual ℝ (E n))
    (room₁ : Fin P.weight.count → ↥E₁.labels)
    (layout₁ : E₁.ChargedBufferedLayout R₁ cover₁ src₁ geom₁ room₁)
    (w₀ w₁ : {t : ℝ // 0 < t}) (hwLe : (w₁ : ℝ) ≤ (w₀ : ℝ))
    (bumps₁ : E₁.PhysicalBumps R₁ w₁)
    (coarseWin₁ : ∀ j : ↥E₁.labels,
      Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
      (site.chart (owner₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
        site.window (owner₁ j.val))
    (δ A : ℝ) (hA : 1 ≤ A)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ A)
    (carried : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
    (origins : L → E n) (b : {t : ℝ // 0 < t}) (o : L) (idx : Fin n → ℤ) (R_hit : ℝ)
    (collar : (site.scale : ℝ) * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ δ)
    (mesh : A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) ≤ 4 * (w₀ : ℝ))
    (k : Fin P.weight.count)
    (hit : ∃ y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
      (site.chart o).symm y ∈ (site.chart (cover₁.source k)).symm '' cover₁.body k)
    (liveCell : (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation : 2 * materialGridRadius n b ≤ site.atlas.radius)
    (z : E n) (inBall : z ∈ Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b))
    (cut : ℝ) (smallBody : cover₁.body k ⊆ Metric.closedBall (src₁ k).center cut)
    (atCenter : (src₁ k).center ∈ Metric.closedBall (R₁ (room₁ k).val).center (E₁.width (room₁ k).val)) :
    ChargedLatticeLetterAt site (owner₁ (room₁ k).val) (R₁ (room₁ k).val).center (src₁ k).center
      (w₀ : ℝ) (A * (((n : ℝ) + 1) * (b : ℝ) + R_hit)) cut ((site.chart o).symm z) := by
  let j := room₁ k
  let own := site.chart (owner₁ j.val)
  let p := (site.chart o).symm z
  obtain ⟨srcEq, _, supported⟩ := layout₁.2 k
  have anchor := twoPartition_right_letter_support_anchor R₁ E₁ phase wave cover₁ src₁ geom₁ room₁
    layout₁ w₀ w₁ hwLe bumps₁ coarseWin₁ δ A hA compare carried origins b o idx R_hit collar mesh k hit
    liveCell observation z inBall
  have centerTarget : (src₁ k).center ∈ own.target := ((E₁.buffer j.val).2 atCenter).2
  obtain ⟨v, hv, nearPoint⟩ := anchor.2.2.2.2
  have step : dist (own p) v ≤ A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) := by
    simpa only [own, p, j, FixedGaussianMaterial.chart, srcEq] using nearPoint
  have vTarget : v ∈ own.target := by
    have access := (src₁ k).target ((layout₁.1 k).2.2.2.2 hv)
    simpa only [own, j, FixedGaussianMaterial.chart, srcEq] using access
  have support : own.symm v ∈ tsupport (E₁.amplitude R₁ j) := by
    apply supported
    exact ⟨v, hv, by simp only [own, j, FixedGaussianMaterial.chart, srcEq]⟩
  obtain ⟨_, _, inner, _, _, supports, _⟩ := bumps₁
  have used : own.symm v ∈ tsupport (materialPhysicalBump own (R₁ j.val).center w₁) := by
    rw [← supports j, ← materialSquareAmplitude_tsupport E₁.amplitudeBase j]
    exact support
  have four : dist v (R₁ j.val).center ≤ 4 * (w₁ : ℝ) := by
    have h4 := (materialPhysicalBump_support_read own (R₁ j.val).center w₁
      ((inner j).trans inter_subset_right) used).2
    rwa [own.right_inv vTarget] at h4
  exact ⟨anchor.2.2.1, centerTarget,
    (dist_triangle (own p) v _).trans (add_le_add step (by linarith only [four, hwLe])),
    (dist_triangle (own p) v _).trans (add_le_add step (Metric.mem_closedBall.mp (smallBody hv)))⟩

end WidePhaseExtension

/-! ## Section 2: Two-Partition Closed-Ball Phase Jets & Union-Palette `MaterialGridCarrierSource` -/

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
  have maximal (i : L) : site.chart i ∈ maximalAtlas 𝓘(ℝ, E n) ∞ M :=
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
        have cov : ‖ξ l‖ ≤ value * T := by rw [← ((jets l hl).2 c center).1]; exact firstJet l hl c center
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
    angleBound := (add_le_add_right ((complexBound _).trans refNorm) 1).trans angles,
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
          let ownIdx : L₁ := match anchor with
            | .inl a => owner₀ (room₀ a).val
            | .inr k => owner₁ (room₁ k).val
          let N : NormalMeanChart S₁ h site.G (site.chart ownIdx) site.slope := match anchor with
            | .inl a => (R₀ (room₀ a).val).normal
            | .inr k => (R₁ (room₁ k).val).normal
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
    origins b o idx R_hit collar mesh occupied seen anchor hit ownIdx N winAnchor obs back frame ident center
    row pal₀ pal₁ t ht fit prices m hSupp hMass x band widthBand Δ reserve ξ nominal ref refCap close e det
  let ell := Real.sqrt (state.amplitude ^ x)
  have windows₀ := std.feedback_windows exp par C.property reserve band
  have hpΔ := windows₀.1
  have limits : 0 < (w₀ : ℝ) ∧ (w₀ : ℝ) ≤ 1 ∧ ell ≤ w₀ ∧ ell / (w₀ : ℝ) ≤ Δ / 2 := by
    rw [width₀]
    exact (originalChargedGridRowCap_spec par C).2.2 state.amplitude state.positive cap Δ x reserve band
  have leΔ : ell ≤ Δ := by
    have first := (div_le_iff₀ w₀.property).mp limits.2.2.2
    exact first.trans ((mul_le_of_le_one_right (half_nonneg hpΔ.le) limits.2.1).trans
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
      have maximal (l : L₁) : site.chart l ∈ maximalAtlas 𝓘(ℝ, E n) ∞ M :=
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
          simpa only [FixedGaussianMaterial.chart, (layout₀.2 a).1, back, ownIdx, own, i, Function.comp_apply] using hBdy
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
      have maximal (i : L₁) : site.chart i ∈ maximalAtlas 𝓘(ℝ, E n) ∞ M :=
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
          simpa only [FixedGaussianMaterial.chart, hSrc₁ k, back, ownIdx, own, j, Function.comp_apply] using anc.2.1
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
    w₀ ell (Δ / 2) limits.2.1 fit (Real.sqrt_nonneg _) limits.2.2.1 limits.2.2.2 α₀.property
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

/-! ## Section 3: Two-Partition Visible Cell Words, Reference Jacobians & Determinant Transfer -/

section TwoPartitionVisibilityAndDet

/-- Pre-state two-partition atlas transition price (order `2` on `atlas.observationBody i ∪ windows.window i`),
bounding BOTH 1st derivatives (observer ↔ owner, owner ↔ owner) AND 2nd derivatives (owner ↔ owner). -/
def twoPartitionTransitionPrice {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (atlas : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas) : ℝ :=
  (compact_material_native_transition_price atlas.chart atlas.smoothChart
    (fun i => atlas.observationBody i ∪ windows.window i)
    (fun i => (atlas.compact_observationBody i).union (windows.closed i).isCompact)
    (fun i => union_subset (atlas.observationBody_subset_source i) (windows.inside i)) 2).choose

theorem twoPartitionTransitionPrice_spec {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (atlas : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas) :
    let B := twoPartitionTransitionPrice atlas windows
    1 ≤ B ∧ ∀ i l (ci cl : E n) (scale : {s : ℝ // 0 < s}), (scale : ℝ) ≤ 1 →
      ∀ k, 1 ≤ k → k ≤ 2 → ∀ z : E n,
        z ∈ (atlas.nativeCharts (fun j => if j = l then cl else ci) scale l).target →
        (atlas.nativeCharts (fun j => if j = l then cl else ci) scale l).symm z ∈
          (atlas.observationBody i ∪ windows.window i) ∩ (atlas.observationBody l ∪ windows.window l) →
        ‖iteratedFDeriv ℝ k ((atlas.nativeCharts (fun j => if j = l then cl else ci) scale i) ∘
          (atlas.nativeCharts (fun j => if j = l then cl else ci) scale l).symm) z‖ ≤ B ^ k := by
  classical
  have h := (compact_material_native_transition_price atlas.chart atlas.smoothChart
    (fun i => atlas.observationBody i ∪ windows.window i)
    (fun i => (atlas.compact_observationBody i).union (windows.closed i).isCompact)
    (fun i => union_subset (atlas.observationBody_subset_source i) (windows.inside i)) 2).choose_spec
  refine ⟨h.1, fun i l ci cl scale small k hk1 hk2 z hz hcores => ?_⟩
  by_cases hil : i = l
  · subst hil
    have h1 := h.2 i i cl cl scale small k hk1 hk2 z
      (by simpa [BufferedScalarAtlas.nativeCharts] using hz)
      (by simpa [BufferedScalarAtlas.nativeCharts] using hcores)
    simpa [BufferedScalarAtlas.nativeCharts] using h1
  · have h1 := h.2 i l ci cl scale small k hk1 hk2 z
      (by simpa [BufferedScalarAtlas.nativeCharts] using hz)
      (by simpa [BufferedScalarAtlas.nativeCharts] using hcores)
    simpa [BufferedScalarAtlas.nativeCharts, hil] using h1

private theorem twoPartition_transition_bound {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (i l : L) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (z : E n) (hz : z ∈ (site.chart l).target)
    (hi : (site.chart l).symm z ∈ site.atlas.observationBody i ∪ site.window i)
    (hl : (site.chart l).symm z ∈ site.atlas.observationBody l ∪ site.window l) :
    ‖iteratedFDeriv ℝ k (((site.chart i : M → E n) ∘ ((site.chart l).symm : E n → M))) z‖ ≤
      twoPartitionTransitionPrice site.atlas ⟨site.window, site.closed, site.inside⟩ ^ k := by
  have h := (compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart
    (fun j => site.atlas.observationBody j ∪ site.window j)
    (fun j => (site.atlas.compact_observationBody j).union (site.closed j).isCompact)
    (fun j => union_subset (site.atlas.observationBody_subset_source j) (site.inside j)) 2).choose_spec
  exact h.2 i l (site.center i) (site.center l) site.scale site.smallScale k hk1 hk2 z hz ⟨hi, hl⟩

/-- **Cross-Partition Reference Jacobians**:
Generalizes `ReachedGaussianPartition.charged_reference_jacobians` to ANY pair of charts `(i₁, i₂)`
(Band 0 or Band 1!) sharing coarse width `w₀` and coarse window containment! -/
theorem twoPartition_reference_jacobians {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (o i₁ i₂ : L) (z : E n) (seen : z ∈ site.obs o)
    {y₁ y₂ c₁ c₂ : E n} {w₀ t₁ t₂ cut₁ cut₂ δ A : ℝ}
    (first : ChargedLatticeLetterAt site i₁ y₁ c₁ w₀ t₁ cut₁ ((site.chart o).symm z))
    (second : ChargedLatticeLetterAt site i₂ y₂ c₂ w₀ t₂ cut₂ ((site.chart o).symm z))
    (center₁ : c₁ ∈ Metric.closedBall y₁ (8 * w₀))
    (coarseWin₁ : (site.chart i₁).symm '' Metric.closedBall y₁ (8 * w₀) ⊆ site.window i₁ ∧
      Metric.closedBall y₁ (8 * w₀) ⊆ (site.chart i₁).target)
    (coarseWin₂ : (site.chart i₂).symm '' Metric.closedBall y₂ (8 * w₀) ⊆ site.window i₂ ∧
      Metric.closedBall y₂ (8 * w₀) ⊆ (site.chart i₂).target)
    (step : t₁ ≤ 4 * w₀) (hA : 0 ≤ A)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ A)
    (collar : (site.scale : ℝ) * (t₁ + cut₁) ≤ δ)
    (fit : A * (t₁ + cut₁) + t₂ ≤ 4 * w₀) :
    let B := twoPartitionTransitionPrice site.atlas ⟨site.window, site.closed, site.inside⟩
    let ob := site.chart o
    let e₁ := site.chart i₁
    let e₂ := site.chart i₂
    let firstLeg : E n → E n := (e₁ : M → E n) ∘ (ob.symm : E n → M)
    let cross : E n → E n := (e₂ : M → E n) ∘ (e₁.symm : E n → M)
    let direct : E n → E n := (e₂ : M → E n) ∘ (ob.symm : E n → M)
    let C := fderiv ℝ direct z
    let Z := (fderiv ℝ cross c₁).comp (fderiv ℝ firstLeg z)
    1 ≤ B ∧ ‖C‖ ≤ B ∧ ‖C - Z‖ ≤ B ^ 3 * (t₁ + cut₁) ∧
      ∀ ξ η : StrongDual ℝ (E n), ‖ξ.comp C - η.comp Z‖ ≤
        ‖ξ - η‖ * B + ‖η‖ * (B ^ 3 * (t₁ + cut₁)) := by
  intro B ob e₁ e₂ firstLeg cross direct C Z
  have bpos : 1 ≤ B := (twoPartitionTransitionPrice_spec site.atlas ⟨site.window, site.closed, site.inside⟩).1
  let p := ob.symm z
  let x := e₁ p
  have hz : z ∈ ob.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
  have hObsBody : p ∈ site.atlas.observationBody o := by
    have nativeCut : site.center o + (site.scale : ℝ) • z ∈ tsupport (site.atlas.cutoff o) := by
      change z ∈ tsupport (site.atlas.nativeCutoffs site.center site.scale o) at seen
      rwa [nativeOuterCutoff_tsupport] at seen
    exact ⟨_, nativeCut, rfl⟩
  have ps₁ : p ∈ e₁.source := site.inside i₁ first.ownerWindow
  have maxOb : ob ∈ maximalAtlas 𝓘(ℝ, E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have max₁ : e₁ ∈ maximalAtlas 𝓘(ℝ, E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i₁) (site.center i₁) site.scale
  have max₂ : e₂ ∈ maximalAtlas 𝓘(ℝ, E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i₂) (site.center i₂) site.scale
  have fcost : ‖fderiv ℝ firstLeg z‖ ≤ B := by
    have h1 := twoPartition_transition_bound site i₁ o 1 le_rfl (by decide) z hz
      (Or.inr first.ownerWindow) (Or.inl hObsBody)
    simpa only [norm_iteratedFDeriv_one, pow_one] using h1
  have dcost : ‖C‖ ≤ B := by
    have h1 := twoPartition_transition_bound site i₂ o 1 le_rfl (by decide) z hz
      (Or.inr second.ownerWindow) (Or.inl hObsBody)
    simpa only [norm_iteratedFDeriv_one, pow_one] using h1
  let K := Metric.closedBall y₁ (8 * w₀) ∩ Metric.closedBall x (t₁ + cut₁)
  have nonneg : 0 ≤ t₁ + cut₁ := dist_nonneg.trans first.toLattice
  have startDist : dist x y₁ ≤ 8 * w₀ := first.toRoom.trans (by linarith only [step])
  have hx : x ∈ K := ⟨Metric.mem_closedBall.mpr startDist, Metric.mem_closedBall_self nonneg⟩
  have hc : c₁ ∈ K := ⟨center₁, Metric.mem_closedBall.mpr (by simpa only [dist_comm c₁ x] using first.toLattice)⟩
  have hhδ : 0 ≤ δ := (mul_nonneg site.scale.property.le nonneg).trans collar
  let Ω := e₁.target ∩ (e₁.symm : E n → M) ⁻¹' e₂.source
  have op : IsOpen Ω := e₁.isOpen_inter_preimage_symm e₂.open_source
  have paid (q : E n) (hq : q ∈ K) :
      q ∈ Ω ∧ e₁.symm q ∈ site.window i₂ ∧ e₁.symm q ∈ site.window i₁ := by
    have qTgt : q ∈ e₁.target := coarseWin₁.2 hq.1
    have qWin₁ : e₁.symm q ∈ site.window i₁ := coarseWin₁.1 ⟨q, hq.1, rfl⟩
    have d : dist (e₁ (e₁.symm q)) (e₁ p) ≤ t₁ + cut₁ := by
      rw [e₁.right_inv qTgt]
      exact Metric.mem_closedBall.mp hq.2
    obtain ⟨visible, small⟩ := compare site.center site.scale i₁ i₂ p p (e₁.symm q)
      second.ownerWindow first.ownerWindow (e₁.map_target qTgt) ps₁
      (by simpa only [dist_self, mul_zero] using hhδ)
      ((mul_le_mul_of_nonneg_left d site.scale.property.le).trans collar)
    have move : dist (e₂ (e₁.symm q)) (e₂ p) ≤ A * (t₁ + cut₁) :=
      small.trans (mul_le_mul_of_nonneg_left d hA)
    have room : dist (e₂ (e₁.symm q)) y₂ ≤ 8 * w₀ :=
      (dist_triangle _ (e₂ p) _).trans ((add_le_add move second.toRoom).trans (by linarith only [fit]))
    have qWin₂ : e₁.symm q ∈ site.window i₂ := by
      have hmem : e₂.symm (e₂ (e₁.symm q)) ∈ site.window i₂ :=
        coarseWin₂.1 ⟨e₂ (e₁.symm q), Metric.mem_closedBall.mpr room, rfl⟩
      rwa [e₂.left_inv visible] at hmem
    exact ⟨⟨qTgt, visible⟩, qWin₂, qWin₁⟩
  have sc : ContDiffOn ℝ ∞ cross Ω := maximalTransition_contDiffOn max₂ max₁
  have ds := sc.fderiv_of_isOpen op (m := ∞) (by simp)
  have hess (q : E n) (hq : q ∈ K) : ‖fderiv ℝ (fderiv ℝ cross) q‖ ≤ B ^ 2 := by
    have iq := paid q hq
    have secondJet := twoPartition_transition_bound site i₂ i₁ 2 (by decide) le_rfl q iq.1.1
      (Or.inr iq.2.1) (Or.inr iq.2.2)
    have eq : ‖fderiv ℝ (fderiv ℝ cross) q‖ = ‖iteratedFDeriv ℝ 2 cross q‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact eq.trans_le secondJet
  have cv : Convex ℝ K := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have move := cv.norm_image_sub_le_of_norm_fderiv_le
    (fun q hq => (ds.contDiffAt (op.mem_nhds (paid q hq).1)).differentiableAt (by simp)) hess hc hx
  have changeJ : ‖fderiv ℝ cross x - fderiv ℝ cross c₁‖ ≤ B ^ 2 * (t₁ + cut₁) :=
    move.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using first.toLattice) (sq_nonneg B))
  let O := ob.target ∩ (ob.symm : E n → M) ⁻¹' e₁.source
  have openO : IsOpen O := ob.isOpen_inter_preimage_symm e₁.open_source
  have reg : ContDiffOn ℝ ∞ firstLeg O := maximalTransition_contDiffOn max₁ maxOb
  have agrees : direct =ᶠ[𝓝 z] cross ∘ firstLeg := by
    filter_upwards [openO.mem_nhds (show z ∈ O from ⟨hz, ps₁⟩)] with v hv
    change e₂ (ob.symm v) = e₂ (e₁.symm (e₁ (ob.symm v)))
    rw [e₁.left_inv hv.2]
  have chain : C = (fderiv ℝ cross x).comp (fderiv ℝ firstLeg z) := agrees.fderiv_eq.trans
    (fderiv_comp z ((sc.contDiffAt (op.mem_nhds (paid x hx).1)).differentiableAt (by simp))
      ((reg.contDiffAt (openO.mem_nhds (show z ∈ O from ⟨hz, ps₁⟩))).differentiableAt (by simp)))
  have actual : C - Z = (fderiv ℝ cross x - fderiv ℝ cross c₁).comp (fderiv ℝ firstLeg z) := by
    rw [chain]; ext u; rfl
  have drift : ‖C - Z‖ ≤ B ^ 3 * (t₁ + cut₁) := by
    rw [actual]
    calc
      _ ≤ _ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (B ^ 2 * (t₁ + cut₁)) * B := mul_le_mul changeJ fcost (norm_nonneg _) (mul_nonneg (sq_nonneg B) nonneg)
      _ = _ := by ring
  refine ⟨bpos, dcost, drift, ?_⟩
  intro ξ η
  have sep : ξ.comp C - η.comp Z = (ξ - η).comp C + η.comp (C - Z) := by
    ext u
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [sep]
  exact (norm_add_le _ _).trans (add_le_add
    (((ξ - η).opNorm_comp_le C).trans (mul_le_mul_of_nonneg_left dcost (norm_nonneg _)))
    ((η.opNorm_comp_le (C - Z)).trans (mul_le_mul_of_nonneg_left drift (norm_nonneg _))))

/-- **Two-Partition Determinant Transfer from Donor Center to Observing Cell Center**:
Works identically whether the donor `a` belongs to Band 0 OR Band 1, using only coarse `8 * w₀` room
containment in `(R a).packet.window` and `PurchasedNormalRowBounds` on `(R a).packet.window`! -/
theorem twoPartition_grid_det_from_first_center
    {n h : ℕ} {L M : Type*} {S : Type} {F₁ Idx : Type*}
    [Fintype L] [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis Idx ℝ F₁)
    (atlas : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas) (cap : ℝ) :
    ∃ chartFee : ℝ, 1 ≤ chartFee ∧ ∃ rowFee : ℝ, 1 ≤ rowFee ∧
    ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M),
      site.atlas = atlas → site.window = windows.window →
      ∀ (o i : L) (N : NormalMeanChart S h site.G (site.chart i) site.slope) (roomCenter y z : E n)
        (w₀ cut : ℝ) (win : Set (E n)),
        N.stress = tensor →
        z ∈ site.obs o →
        (site.chart o).symm z ∈ site.window i →
        Metric.closedBall roomCenter (8 * w₀) ⊆ win →
        win ⊆ N.domain →
        y ∈ Metric.closedBall roomCenter (8 * w₀) →
        (site.chart i) ((site.chart o).symm z) ∈ Metric.closedBall roomCenter (8 * w₀) →
        dist ((site.chart i) ((site.chart o).symm z)) y ≤ cut →
      ∀ (t R₀ K : ℝ) (J : ℕ), 0 < t → PurchasedNormalRowBounds N metric J win t R₀ K →
        let back : E n → E n := (site.chart i : M → E n) ∘ ((site.chart o).symm : E n → M)
        let row := physicalMaterialShapeRow tensor site.slope (site.G ∘ ((site.chart o).symm : E n → M))
          (N.frame ∘ back) (fun _ : E n => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) z
        let motion := K * (R₀ * cut)
        motion ≤ 1 → ∀ (oldBasis : (N.row y).ker ≃ₗᵢ[ℝ] F₁) (gridBasis : row.ker ≃ₗᵢ[ℝ] F₁)
          (ξ η : StrongDual ℝ (E n)), ‖ξ‖ ≤ cap → ‖η‖ ≤ cap → ∀ Δ : ℝ,
        rowFee * (chartFee * (2 * Δ) + motion + ‖ξ - η‖) ≤
          |(materialGridCenterMatrix tensor dual basis (N.row y) oldBasis ξ).det| →
        2 * Δ ≤ |(materialGridCenterMatrix tensor dual basis row gridBasis (η.comp (fderiv ℝ back z))).det| := by
  let B := twoPartitionTransitionPrice atlas windows
  obtain ⟨U₀, hU, V₀, hV, transfer⟩ := purchased_grid_det_from_owner_reference (M := M) tensor dual basis B cap
  refine ⟨U₀, hU, V₀, hV, ?_⟩
  intro site hAtlas hWin o i N roomCenter y z w₀ cut win hStress seen visit hBallWin hWinDom hy hBackZ hDist
    t R₀ K J ht prices back row motion small oldBasis gridBasis ξ η cap₁ cap₂ Δ gap
  let obs := site.chart o
  let own := site.chart i
  have target : z ∈ obs.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
  have inChart : obs.symm z ∈ own.source := site.inside i visit
  have hObsBody : obs.symm z ∈ site.atlas.observationBody o := by
    have nativeCut : site.center o + (site.scale : ℝ) • z ∈ tsupport (site.atlas.cutoff o) := by
      change z ∈ tsupport (site.atlas.nativeCutoffs site.center site.scale o) at seen
      rwa [nativeOuterCutoff_tsupport] at seen
    exact ⟨_, nativeCut, rfl⟩
  have hB_eq : twoPartitionTransitionPrice site.atlas ⟨site.window, site.closed, site.inside⟩ = B := by
    subst hAtlas
    congr 1
    cases windows
    congr
  have forward : ‖fderiv ℝ back z‖ ≤ B := by
    have h1 := twoPartition_transition_bound site i o 1 le_rfl (by decide) z target
      (Or.inr visit) (Or.inl hObsBody)
    rw [norm_iteratedFDeriv_one, pow_one, hB_eq] at h1
    exact h1
  have backward : ‖fderiv ℝ ((obs : M → E n) ∘ (own.symm : E n → M)) (back z)‖ ≤ B := by
    have hTgtOwn : back z ∈ own.target := own.map_source inChart
    have hSymm : own.symm (back z) = obs.symm z := own.left_inv inChart
    have h1 := twoPartition_transition_bound site o i 1 le_rfl (by decide) (back z) hTgtOwn
      (by rw [hSymm]; exact Or.inl hObsBody) (by rw [hSymm]; exact Or.inr visit)
    rw [norm_iteratedFDeriv_one, pow_one, hB_eq] at h1
    exact h1
  have smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun u : E (criticalDim n) => (site.scale : ℝ)⁻¹ • u) from
      contDiff_id.const_smul _).contMDiff.comp site.smooth
  have lower : 0 ≤ R₀ := (prices.unweighted_first ht hBallWin).1
  have kNN : 0 ≤ K := (norm_nonneg _).trans (prices.section_at (hBallWin hBackZ)).2
  have move : K * (R₀ * ‖back z - y‖) ≤ motion :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hDist) lower) kNN
  have maxOb : obs ∈ maximalAtlas 𝓘(ℝ, E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have maxOwn : own ∈ maximalAtlas 𝓘(ℝ, E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have read := transfer site.G smooth obs own maxOb maxOwn h site.slope N hStress metric J win t R₀ K ht prices
    roomCenter (8 * w₀) hBallWin (hBallWin.trans hWinDom) y hy z target inChart hBackZ forward backward
    (move.trans small) oldBasis gridBasis ξ η cap₁ cap₂ Δ
  apply read
  exact (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_left move _) _) (zero_le_one.trans hV)).trans gap

private theorem twoPartition_chart_jacobian_right_inverse {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (ob own : OpenPartialHomeomorph M (E n))
    (hb : ob ∈ maximalAtlas 𝓘(ℝ, E n) ∞ M) (ho : own ∈ maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (z : E n) (hz : z ∈ ob.target) (hx : ob.symm z ∈ own.source) :
    let f : E n → E n := (own : M → E n) ∘ (ob.symm : E n → M)
    let g : E n → E n := (ob : M → E n) ∘ (own.symm : E n → M)
    (fderiv ℝ f z).comp (fderiv ℝ g (f z)) = ContinuousLinearMap.id ℝ (E n) := by
  intro f g
  let U := ob.target ∩ (ob.symm : E n → M) ⁻¹' own.source
  let V := own.target ∩ (own.symm : E n → M) ⁻¹' ob.source
  have hU : IsOpen U := ob.isOpen_inter_preimage_symm own.open_source
  have hV : IsOpen V := own.isOpen_inter_preimage_symm ob.open_source
  have inside : f z ∈ V := by
    refine ⟨own.map_source hx, ?_⟩
    change own.symm (own (ob.symm z)) ∈ ob.source
    rw [own.left_inv hx]
    exact ob.map_target hz
  have gf : g (f z) = z := by
    change ob (own.symm (own (ob.symm z))) = z
    rw [own.left_inv hx, ob.right_inv hz]
  have smoothF : ContDiffOn ℝ ∞ f U := maximalTransition_contDiffOn ho hb
  have smoothG : ContDiffOn ℝ ∞ g V := maximalTransition_contDiffOn hb ho
  have df := (smoothF.contDiffAt (hU.mem_nhds (show z ∈ U from ⟨hz, hx⟩))).differentiableAt (by simp)
  have dg := (smoothG.contDiffAt (hV.mem_nhds inside)).differentiableAt (by simp)
  have pair : f ∘ g =ᶠ[𝓝 (f z)] id := by
    filter_upwards [hV.mem_nhds inside] with b h
    change own (ob.symm (ob (own.symm b))) = b
    rw [ob.left_inv h.2, own.right_inv h.1]
  have chain := fderiv_comp (f z) (show DifferentiableAt ℝ f (g (f z)) by simpa only [gf] using df) dg
  rw [gf] at chain
  exact chain.symm.trans (pair.fderiv_eq.trans (by simp only [fderiv_id]))

/-- Continuous linear equivalence pullback `ξ ↦ ξ.comp (fderiv ℝ cross c)` on `StrongDual ℝ (E n)`
for two overlapping charts, falling back to `refl` outside the overlap; its inverse norm is bounded
by `twoPartitionTransitionPrice` at every visible pair! -/
def twoPartitionCoordPullback {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (i₁ i₂ : L) (c : E n) :
    StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n) :=
  let e₁ := site.chart i₁
  let e₂ := site.chart i₂
  if h : c ∈ e₁.target ∧ e₁.symm c ∈ e₂.source then
    let f : E n → E n := (e₂ : M → E n) ∘ (e₁.symm : E n → M)
    let g : E n → E n := (e₁ : M → E n) ∘ (e₂.symm : E n → M)
    let A : E n →L[ℝ] E n := fderiv ℝ f c
    let B : E n →L[ℝ] E n := fderiv ℝ g (f c)
    have max₁ : e₁ ∈ maximalAtlas 𝓘(ℝ, E n) ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart i₁) (site.center i₁) site.scale
    have max₂ : e₂ ∈ maximalAtlas 𝓘(ℝ, E n) ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart i₂) (site.center i₂) site.scale
    have hfg : A.comp B = ContinuousLinearMap.id ℝ (E n) :=
      twoPartition_chart_jacobian_right_inverse e₁ e₂ max₁ max₂ c h.1 h.2
    have hgf : B.comp A = ContinuousLinearMap.id ℝ (E n) := by
      have h1 := twoPartition_chart_jacobian_right_inverse e₂ e₁ max₂ max₁ (f c) (e₂.map_source h.2)
        (by change e₂.symm (e₂ (e₁.symm c)) ∈ e₁.source; rw [e₂.left_inv h.2]; exact e₁.map_target h.1)
      have hback : g (f c) = c := by
        change e₁ (e₂.symm (e₂ (e₁.symm c))) = c
        rw [e₂.left_inv h.2, e₁.right_inv h.1]
      simpa only [A, B, f, g, hback] using h1
    { toFun := fun ξ => ξ.comp A
      map_add' := fun ξ η => by ext u; simp
      map_smul' := fun r ξ => by ext u; simp
      invFun := fun η => η.comp B
      left_inv := fun ξ => by
        ext u
        change ξ (A (B u)) = ξ u
        have hu := congrArg (fun T : E n →L[ℝ] E n => T u) hfg
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using congrArg ξ hu
      right_inv := fun η => by
        ext u
        change η (B (A u)) = η u
        have hu := congrArg (fun T : E n →L[ℝ] E n => T u) hgf
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using congrArg η hu
      continuous_toFun := (ContinuousLinearMap.compL ℝ (E n) (E n) ℝ).flip A |>.continuous
      continuous_invFun := (ContinuousLinearMap.compL ℝ (E n) (E n) ℝ).flip B |>.continuous }
  else
    ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))

theorem twoPartitionCoordPullback_apply_and_symm_norm {n : ℕ} {L M : Type*} [Fintype L]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (i₁ i₂ : L) (c : E n)
    (hc : c ∈ (site.chart i₁).target) (hsrc : (site.chart i₁).symm c ∈ (site.chart i₂).source)
    (hWin₁ : (site.chart i₁).symm c ∈ site.window i₁)
    (hWin₂ : (site.chart i₁).symm c ∈ site.window i₂) :
    (∀ ξ : StrongDual ℝ (E n), twoPartitionCoordPullback site i₁ i₂ c ξ =
      ξ.comp (fderiv ℝ (((site.chart i₂ : M → E n) ∘ ((site.chart i₁).symm : E n → M))) c)) ∧
    ‖(twoPartitionCoordPullback site i₁ i₂ c).symm.toContinuousLinearMap‖ ≤
      twoPartitionTransitionPrice site.atlas ⟨site.window, site.closed, site.inside⟩ := by
  have hcond : c ∈ (site.chart i₁).target ∧ (site.chart i₁).symm c ∈ (site.chart i₂).source := ⟨hc, hsrc⟩
  refine ⟨fun ξ => ?_, ?_⟩
  · simp only [twoPartitionCoordPullback, dif_pos hcond]; rfl
  · apply ContinuousLinearMap.opNorm_le_bound _
      (zero_le_one.trans (twoPartitionTransitionPrice_spec site.atlas ⟨site.window, site.closed, site.inside⟩).1)
    intro η
    have hVal : (twoPartitionCoordPullback site i₁ i₂ c).symm η =
        η.comp (fderiv ℝ (((site.chart i₁ : M → E n) ∘ ((site.chart i₂).symm : E n → M)))
          ((site.chart i₂) ((site.chart i₁).symm c))) := by
      simp only [twoPartitionCoordPullback, dif_pos hcond]; rfl
    change ‖(twoPartitionCoordPullback site i₁ i₂ c).symm η‖ ≤ _
    rw [hVal]
    have hB := twoPartition_transition_bound site i₁ i₂ 1 le_rfl (by decide)
      ((site.chart i₂) ((site.chart i₁).symm c)) ((site.chart i₂).map_source hsrc)
      (by rw [(site.chart i₂).left_inv hsrc]; exact Or.inr hWin₁)
      (by rw [(site.chart i₂).left_inv hsrc]; exact Or.inr hWin₂)
    rw [norm_iteratedFDeriv_one, pow_one] at hB
    exact (η.opNorm_comp_le _).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hB (norm_nonneg η))

/-- Pre-state halo span constant for enlarged 1-hop / 2-hop palette radius `C_hit * h^(e/2 - par.β)`. -/
def twoPartitionEnlargedSpan (n : ℕ) (A C_hit : ℝ) : ℝ :=
  (A + 1) * (A * (((n : ℝ) + 1) + C_hit) + 2 * Real.sqrt (n : ℝ))

/-- Enlarged-palette counterpart of `exists_charged_lattice_reference_entry_with_span`:
replaces the standard diameter `2 * (n + 1) * d₀` by `((n + 1) * d₀) + C_hit * h^(e/2 - par.β)`
with ZERO extra exponent loss (the constant `C_hit` enters only into `twoPartitionEnlargedSpan n A C_hit`). -/
theorem exists_enlarged_lattice_reference_entry_with_span {n stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (A δ fee tolerance C_hit : ℝ) (hA : 1 ≤ A) (hδ : 0 < δ) (feeNN : 0 ≤ fee)
    (tol : 0 < tolerance) (hC : 0 ≤ C_hit) :
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      let e := blockExponent stage
      let w := 33 * h ^ (e / 2 - e / 640) / 128
      let R_hit := C_hit * h ^ (e / 2 - par.β)
      let diam := ((n : ℝ) + 1) * Real.sqrt (h ^ e) + R_hit
      let step := A * diam
      let cut := fun x : ℝ => Real.sqrt (n : ℝ) * (Real.sqrt (h ^ x) * (2 / h ^ par.β))
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ x y : ℝ, (x = e ∨ x = e + 2 * par.β) → (y = e ∨ y = e + 2 * par.β) →
        twoPartitionEnlargedSpan n A C_hit * h ^ (e / 2 - par.β) ≤ w ∧
        A * (step + cut x) + step + cut y ≤ twoPartitionEnlargedSpan n A C_hit * h ^ (e / 2 - par.β) ∧
        s * diam ≤ δ ∧ step ≤ 4 * w ∧ s * (step + cut x) ≤ δ ∧ A * (step + cut x) + step ≤ 4 * w ∧
        fee * ((A * (step + cut x) + step + cut y) / w) ≤ tolerance * (h ^ (2 * par.β)) ^ n * h ^ par.η := by
  let base := A * (((n : ℝ) + 1) + C_hit) + 2 * Real.sqrt (n : ℝ)
  let span := twoPartitionEnlargedSpan n A C_hit
  have nn : 0 ≤ A := zero_le_one.trans hA
  have mon : 0 ≤ base := by dsimp only [base]; positivity
  have spanNN : 0 ≤ span := mul_nonneg (by linarith only [hA]) mon
  let target := min δ (min 1 tolerance)
  have positive : 0 < target := lt_min hδ (lt_min one_pos tol)
  let cost := max 1 fee
  have costOne : 1 ≤ cost := le_max_left _ _
  obtain ⟨entry, pos, one, paid⟩ := exists_registered_cluster_transfer_entry par span cost target 1
    spanNN (zero_le_one.trans costOne) positive one_pos
  refine ⟨entry, pos, one, ?_⟩
  intro h hp low e w R_hit diam step cut s hs ss x y xb yb
  let u := h ^ (e / 2 - par.β)
  have small := low.trans one
  have hβ : 0 < h ^ par.β := Real.rpow_pos_of_pos hp _
  have hu : 0 ≤ u := Real.rpow_nonneg hp.le _
  have wp : 0 < w := by dsimp only [w]; positivity
  have wone : w ≤ 1 := by
    have p := Real.rpow_le_one hp.le small
      (show 0 ≤ e / 2 - e / 640 by dsimp only [e]; linarith only [blockExponent_pos stage])
    change 33 * h ^ (e / 2 - e / 640) / 128 ≤ 1
    linarith only [p]
  have uratio : h ^ (e / 2) / h ^ par.β = u := by dsimp only [u]; rw [Real.rpow_sub hp]
  have sqrtBound (a : ℝ) (band : a = e ∨ a = e + 2 * par.β) : Real.sqrt (h ^ a) ≤ h ^ (e / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    rcases band with eq | eq <;> rw [eq] <;> linarith only [par.beta_pos]
  have widen : h ^ (e / 2) ≤ u :=
    Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [par.beta_pos])
  have dBound : diam ≤ (((n : ℝ) + 1) + C_hit) * u := by
    have h1 : ((n : ℝ) + 1) * Real.sqrt (h ^ e) ≤ ((n : ℝ) + 1) * u :=
      mul_le_mul_of_nonneg_left ((sqrtBound e (Or.inl rfl)).trans widen) (by positivity)
    dsimp only [diam, R_hit, u]
    linarith only [h1]
  have cutBound (a : ℝ) (band : a = e ∨ a = e + 2 * par.β) : cut a ≤ (2 * Real.sqrt (n : ℝ)) * u := by
    calc
      cut a = (2 * Real.sqrt (n : ℝ)) * (Real.sqrt (h ^ a) / h ^ par.β) := by dsimp only [cut]; ring
      _ ≤ (2 * Real.sqrt (n : ℝ)) * (h ^ (e / 2) / h ^ par.β) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sqrtBound a band) hβ.le) (by positivity)
      _ = (2 * Real.sqrt (n : ℝ)) * u := by rw [uratio]
  have leg (a : ℝ) (band : a = e ∨ a = e + 2 * par.β) : step + cut a ≤ base * u := by
    have bound := add_le_add (mul_le_mul_of_nonneg_left dBound nn) (cutBound a band)
    dsimp only [step, base]
    linarith only [bound]
  have total : A * (step + cut x) + step + cut y ≤ span * u := by
    have bound := add_le_add (mul_le_mul_of_nonneg_left (leg x xb) nn) (leg y yb)
    dsimp only [span, twoPartitionEnlargedSpan, base] at bound ⊢
    linarith only [bound]
  have diamNN : 0 ≤ diam := by dsimp only [diam, R_hit]; positivity
  have stepNN : 0 ≤ step := mul_nonneg nn diamNN
  have cutNN (a : ℝ) : 0 ≤ cut a := by dsimp only [cut]; positivity
  have firstNN := add_nonneg stepNN (cutNN x)
  have bigNN : 0 ≤ span * u := mul_nonneg spanNN hu
  have weight : (h ^ (2 * par.β)) ^ n * h ^ par.η ≤ 1 := by
    have v := Real.rpow_le_one hp.le small (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) par.beta_pos.le)
    calc
      (h ^ (2 * par.β)) ^ n * h ^ par.η ≤ 1 * 1 :=
        mul_le_mul (pow_le_one₀ (Real.rpow_nonneg hp.le _) v)
          (Real.rpow_le_one hp.le small par.eta_pos.le) (Real.rpow_nonneg hp.le _) zero_le_one
      _ = 1 := one_mul _
  have shrunk := (paid h hp low).2 (span * u) bigNN le_rfl
  have ratio : span * u / w ≤ target := by
    have unit : span * u / w ≤ cost * (span * u / w) :=
      le_mul_of_one_le_left (div_nonneg bigNN wp.le) costOne
    have tar : target * (h ^ (2 * par.β)) ^ n * h ^ par.η ≤ target := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right positive.le weight
    exact unit.trans (shrunk.trans tar)
  have cap : span * u ≤ target :=
    ((div_le_iff₀ wp).mp ratio).trans (mul_le_of_le_one_right positive.le wone)
  have tδ : target ≤ δ := min_le_left _ _
  have tOne : target ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have budget : span * u ≤ w := (div_le_one wp).mp (ratio.trans tOne)
  have scaleMotion : s * (step + cut x) ≤ δ := by
    have enlarge : step + cut x ≤ A * (step + cut x) := le_mul_of_one_le_left firstNN hA
    have sBound : step + cut x ≤ target := by linarith only [enlarge, total, cap, stepNN, cutNN y]
    exact (mul_le_of_le_one_left firstNN ss).trans (sBound.trans tδ)
  have diamStep : diam ≤ step := le_mul_of_one_le_left diamNN hA
  have smallDiagram : s * diam ≤ δ :=
    (mul_le_mul_of_nonneg_left (diamStep.trans (le_add_of_nonneg_right (cutNN x))) hs).trans scaleMotion
  have full : A * (step + cut x) + step ≤ w := by linarith only [total, budget, cutNN y]
  refine ⟨budget, total, smallDiagram, by linarith only [full, mul_nonneg nn firstNN, wp],
    scaleMotion, by linarith only [full, wp], ?_⟩
  have hTtol : target ≤ tolerance := (min_le_right _ _).trans (min_le_right _ _)
  have hPowNN : 0 ≤ (h ^ (2 * par.β)) ^ n := pow_nonneg (Real.rpow_nonneg hp.le _) _
  have hEtaNN : 0 ≤ h ^ par.η := Real.rpow_nonneg hp.le _
  calc
    fee * ((A * (step + cut x) + step + cut y) / w)
        ≤ cost * (span * u / w) :=
      mul_le_mul (le_max_right 1 fee) (div_le_div_of_nonneg_right total wp.le)
        (div_nonneg (by linarith only [mul_nonneg nn firstNN, stepNN, cutNN y]) wp.le)
        (zero_le_one.trans costOne)
    _ ≤ target * (h ^ (2 * par.β)) ^ n * h ^ par.η := shrunk
    _ ≤ tolerance * (h ^ (2 * par.β)) ^ n * h ^ par.η := by
      rw [mul_assoc target, mul_assoc tolerance]
      exact mul_le_mul_of_nonneg_right hTtol (mul_nonneg hPowNN hEtaNN)

theorem enlarged_window_subset_of_le {n : ℕ} {L M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (origins : L → E n) (b : {t : ℝ // 0 < t})
    (o : L) (idx : Fin n → ℤ) {R₁ R₂ : ℝ} (hLe : R₁ ≤ R₂) :
    twoPartitionEnlargedWindow site origins b o idx R₁ ⊆
      twoPartitionEnlargedWindow site origins b o idx R₂ :=
  inter_subset_inter_right _ (Metric.closedBall_subset_closedBall hLe)

theorem twoPartitionEnlarged_radii_le {n stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {h : ℝ} (hp : 0 < h) (h1 : h ≤ 1)
    {C_cell_0 C_cell_1 : ℝ} (hC0 : 0 ≤ C_cell_0) (hC1 : 0 ≤ C_cell_1) :
    let e := blockExponent stage
    let C_hit := max ((n : ℝ) + 1) (max C_cell_0 C_cell_1)
    let R_hit := C_hit * h ^ (e / 2 - par.β)
    let d₀ := Real.sqrt (h ^ e)
    ((n : ℝ) + 1) * d₀ ≤ R_hit ∧ C_cell_0 * d₀ * h ^ (-par.β) ≤ R_hit ∧ C_cell_1 * d₀ ≤ R_hit := by
  intro e C_hit R_hit d₀
  have hd₀Eq : d₀ = h ^ (e / 2) := by
    dsimp only [d₀]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    congr 1; ring
  have hd₀Le : d₀ ≤ h ^ (e / 2 - par.β) := by
    rw [hd₀Eq]
    exact Real.rpow_le_rpow_of_exponent_ge hp h1 (by linarith only [par.beta_pos])
  have hd₀Beta : d₀ * h ^ (-par.β) = h ^ (e / 2 - par.β) := by
    rw [hd₀Eq, ← Real.rpow_add hp, sub_eq_add_neg]
  have huNN : 0 ≤ h ^ (e / 2 - par.β) := Real.rpow_nonneg hp.le _
  have hC0Le : C_cell_0 ≤ C_hit := (le_max_left _ _).trans (le_max_right _ _)
  have hC1Le : C_cell_1 ≤ C_hit := (le_max_right _ _).trans (le_max_right _ _)
  have hnLe : (n : ℝ) + 1 ≤ C_hit := le_max_left _ _
  refine ⟨?_, ?_, ?_⟩
  · calc
      ((n : ℝ) + 1) * d₀ ≤ ((n : ℝ) + 1) * h ^ (e / 2 - par.β) :=
        mul_le_mul_of_nonneg_left hd₀Le (by positivity)
      _ ≤ C_hit * h ^ (e / 2 - par.β) := mul_le_mul_of_nonneg_right hnLe huNN
  · rw [mul_assoc, hd₀Beta]
    exact mul_le_mul_of_nonneg_right hC0Le huNN
  · calc
      C_cell_1 * d₀ ≤ C_cell_1 * h ^ (e / 2 - par.β) := mul_le_mul_of_nonneg_left hd₀Le hC1
      _ ≤ C_hit * h ^ (e / 2 - par.β) := mul_le_mul_of_nonneg_right hC1Le huNN

/-- Monotonicity inclusions showing that the single unified enlarged palette window
`twoPartitionEnlargedWindow ... R_hit` (with `C_hit = max (n + 1) (max C_cell_0 C_cell_1)`)
simultaneously contains the standard `nativeGridPaletteWindow`, the 1-hop / 2-hop Band-0 window
`C_cell_0 * d₀ * h^(-par.β)`, and the 1-hop Band-1 window `C_cell_1 * d₀`! -/
theorem twoPartition_enlarged_palette_inclusions {n stage : ℕ} {L M : Type*}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (par : PhysicalFeedbackParameters n stage)
    (installed : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (hSmall : installed.amplitude ≤ 1)
    {U₀ P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (cover₀ : MixedPrimaryCover installed U₀) (cover₁ : MixedPrimaryCover installed P₀)
    (origins : L → E n) (o : L) (idx : Fin n → ℤ)
    {C_cell_0 C_cell_1 : ℝ} (hC0 : 0 ≤ C_cell_0) (hC1 : 0 ≤ C_cell_1) :
    let e := blockExponent stage
    let d₀ : {t : ℝ // 0 < t} := ⟨Real.sqrt (installed.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos installed.positive _)⟩
    let C_hit := max ((n : ℝ) + 1) (max C_cell_0 C_cell_1)
    let R_hit := C_hit * installed.amplitude ^ (e / 2 - par.β)
    fourierCellPrimaryPalette installed U₀ cover₀ o (nativeGridPaletteWindow installed origins d₀ o idx) ⊆
      fourierCellPrimaryPalette installed U₀ cover₀ o (twoPartitionEnlargedWindow installed origins d₀ o idx R_hit) ∧
    fourierCellPrimaryPalette installed P₀ cover₁ o (nativeGridPaletteWindow installed origins d₀ o idx) ⊆
      fourierCellPrimaryPalette installed P₀ cover₁ o (twoPartitionEnlargedWindow installed origins d₀ o idx R_hit) ∧
    fourierCellPrimaryPalette installed U₀ cover₀ o
        (twoPartitionEnlargedWindow installed origins d₀ o idx (C_cell_0 * (d₀ : ℝ) * installed.amplitude ^ (-par.β))) ⊆
      fourierCellPrimaryPalette installed U₀ cover₀ o (twoPartitionEnlargedWindow installed origins d₀ o idx R_hit) ∧
    fourierCellPrimaryPalette installed P₀ cover₁ o
        (twoPartitionEnlargedWindow installed origins d₀ o idx (C_cell_1 * (d₀ : ℝ))) ⊆
      fourierCellPrimaryPalette installed P₀ cover₁ o (twoPartitionEnlargedWindow installed origins d₀ o idx R_hit) := by
  intro e d₀ C_hit R_hit
  have hRad := twoPartitionEnlarged_radii_le par installed.positive hSmall hC0 hC1
  exact ⟨fourierCellPrimaryPalette_mono installed U₀ cover₀ o
      (nativeGridPaletteWindow_subset_enlarged installed origins d₀ o idx hRad.1),
    fourierCellPrimaryPalette_mono installed P₀ cover₁ o
      (nativeGridPaletteWindow_subset_enlarged installed origins d₀ o idx hRad.1),
    fourierCellPrimaryPalette_mono installed U₀ cover₀ o
      (enlarged_window_subset_of_le installed origins d₀ o idx hRad.2.1),
    fourierCellPrimaryPalette_mono installed P₀ cover₁ o
      (enlarged_window_subset_of_le installed origins d₀ o idx hRad.2.2)⟩

/-- Direct pointwise-hit membership helper for enlarged palettes: if mode `a`'s body hits some point
`y ∈ (installed.chart o).source` within chart distance `R_hit` of `nativeGridCenter (origins o) b idx`,
then `cover.primary a` belongs to `fourierCellPrimaryPalette installed W cover o (twoPartitionEnlargedWindow ... R_hit)`. -/
theorem mem_fourierCellPrimaryPalette_enlarged_of_hit {n : ℕ} {L M : Type*}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (installed : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) {W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
    (cover : MixedPrimaryCover installed W) (origins : L → E n) (b : {t : ℝ // 0 < t})
    (o : L) (idx : Fin n → ℤ) (R_hit : ℝ) (a : Fin W.weight.count) {y : M}
    (hySrc : y ∈ (installed.chart o).source)
    (hyBall : dist (installed.chart o y) (nativeGridCenter (origins o) b idx) ≤ R_hit)
    (hyBody : y ∈ (installed.chart (cover.source a)).symm '' cover.body a) :
    cover.primary a ∈ fourierCellPrimaryPalette installed W cover o
      (twoPartitionEnlargedWindow installed origins b o idx R_hit) := by
  classical
  have ⟨hMem, hLeft⟩ := mem_twoPartitionEnlargedWindow_of_source_ball installed origins b o idx hySrc hyBall
  refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, installed.chart o y, hMem, ?_⟩, rfl⟩
  rw [hLeft]
  exact hyBody

/-- **Explicit-Cover Core of Two-Partition Visible Radial Cell Words (Enlarged 1-Hop / 2-Hop Windows)**:
Given explicit covers/sources `(src₀, src₁, cover₀, cover₁, layout₀, layout₁)` for Band 0 `(R₀, E₀, w₀)`
on `Sum.inl` and Band 1 `(R₁, E₁, w₁)` on `Sum.inr`, lifts EVERY multi-letter word `m` supported in
the enlarged union palette `pal₀ ∪ pal₁` (covering `nativeGridPaletteWindow`, Band-0 `C_cell_0 * d₀ * h^(-β)`,
and Band-1 `C_cell_1 * d₀`) with `∑ |m l| ≤ 4` into `registeredClusterTests zone` of
`exists_twoPartition_charged_mixed_grid_packets`! -/
theorem twoPartition_visible_radial_cell_words_of_covers
    {n h : ℕ} {L M : Type*} {H₀ H₁ : L → Type*} {S : Type}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner₀ owner₁ : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {r₀ r₁ : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h) (Hh := H₀ (owner₀ xm)) site (owner₀ xm) tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r₀ xm)
    (E₀ : ReachedGaussianPartition R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h) (Hh := H₁ (owner₁ xm)) site (owner₁ xm) tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r₁ xm)
    (E₁ : ReachedGaussianPartition R₁)
    (order₀ p₀ degree₀ slots₀ : ℕ) (C₀ : ℝ)
    (order₁ p₁ degree₁ slots₁ : ℕ) (C₁ : ℝ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step₀ step₁ : {s : ℝ // 0 < s})
    (w₀ w₁ : {s : ℝ // 0 < s})
    (widthEq₀ : (w₀ : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (hwLe : (w₁ : ℝ) ≤ (w₀ : ℝ))
    (bumps₀ : E₀.PhysicalBumps R₀ w₀) (wide₀ : ∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val)
    (bumps₁ : E₁.PhysicalBumps R₁ w₁)
    (coarseWin₁ : ∀ j : ↥E₁.labels,
      Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
      (site.chart (owner₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
        site.window (owner₁ j.val))
    (siteSmall : (site.scale : ℝ) ≤ 1)
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (selected₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
    (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
    (selected₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1)
    (A δ fee tolerance C_cell_0 C_cell_1 : ℝ)
    (hA : 1 ≤ A) (hδ : 0 < δ) (feeNN : 0 ≤ fee) (tol : 0 < tolerance)
    (hC0 : 0 ≤ C_cell_0) (hC1 : 0 ≤ C_cell_1)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ A)
    (carried : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o) :
    let C_hit := max ((n : ℝ) + 1) (max C_cell_0 C_cell_1)
    let entry := (exists_enlarged_lattice_reference_entry_with_span par A δ fee tolerance C_hit
      hA hδ feeNN tol (le_trans (by positivity) (le_max_left _ _))).choose
    let e := blockExponent stage
    let h₀ := site.amplitude
    let span := twoPartitionEnlargedSpan n A C_hit
    let halo := span * h₀ ^ (e / 2 - par.β)
    let R_hit := C_hit * h₀ ^ (e / 2 - par.β)
    let b : {s : ℝ // 0 < s} := ⟨Real.sqrt (h₀ ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d₀ : {s : ℝ // 0 < s} := ⟨Real.sqrt (h₀ ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d₁ : {s : ℝ // 0 < s} := ⟨Real.sqrt (h₀ ^ (e + 2 * par.β)), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let Sites₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀
    let Sites₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁
    let Bank₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀ × Fin slots₀
    let Bank₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁ × Fin slots₁
    let Node := Bank₀ ⊕ Bank₁
    let centers : Node → E n := Sum.elim
      (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
      (fun k => physicalLatticeSite (step₁ : ℝ) k.2.1.2.val)
    let owner : Node → L := Sum.elim (fun a => owner₀ a.1.val) (fun k => owner₁ k.1.val)
    let winOf : Node → Set (E n) := Sum.elim (fun a => (R₀ a.1.val).packet.window) (fun k => (R₁ k.1.val).packet.window)
    let zone := chargedVisibleClusterZone site.chart owner centers winOf halo
    h₀ ≤ entry → 0 ≤ halo ∧ halo ≤ (w₀ : ℝ) ∧
    ∀ (packets₀ : ∀ v : Sites₀, RadialFixedMomentPacket (arity₀ v.1) degree₀ slots₀)
      (packets₁ : ∀ v : Sites₁, RadialFixedMomentPacket (arity₁ v.1) degree₁ slots₁)
      (other : (ℕ ⊕ ℕ) → M → ℝ) (later : (ℕ ⊕ ℕ) → ℝ),
      let index₀ := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R₀ i step₀)).symm
      let index₁ := fun i : ↥E₁.labels => (Fintype.equivFin (E₁.chargedGridIndex R₁ i step₁)).symm
      let atoms₀ := fun i l => E₀.radialSiteMomentAtoms R₀ order₀ i (arity₀ i) (selected₀ i) (packets₀ ⟨i, index₀ i l⟩)
      let atoms₁ := fun i l => E₁.radialSiteMomentAtoms R₁ order₁ i (arity₁ i) (selected₁ i) (packets₁ ⟨i, index₁ i l⟩)
      let prim₀ := fun i => E₀.chargedGridPrimary R₀ order₀ p₀ C₀ par (Or.inl rfl) i d₀ step₀
      let prim₁ := fun i => E₁.chargedGridPrimary R₁ order₁ p₁ C₁ par (Or.inr rfl) i d₁ step₁
      let U₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨originalSiteLatticeWeight atoms₀ prim₀ (fun _ => (d₀ : ℝ) ^ 2), sampledPrimaryLabel⟩
      let P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨originalSiteLatticeWeight atoms₁ prim₁ (fun _ => (d₁ : ℝ) ^ 2),
        fun k => Finsupp.single (.inr k.val) 1⟩
      let lay₀ := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))), Fin 1 × Fin slots₀
      let lay₁ := Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))), Fin 1 × Fin slots₁
      let room₀ := fun l : Fin U₀.weight.count => ((Fintype.equivFin lay₀).symm l).1.1
      let room₁ := fun l : Fin P₀.weight.count => ((Fintype.equivFin lay₁).symm l).1.1
      let ticket₀ : Bank₀ ≃ Fin U₀.weight.count :=
        { toFun := fun a => Fintype.equivFin lay₀ ⟨⟨a.1, Fintype.equivFin (E₀.chargedGridIndex R₀ a.1 step₀) a.2.1⟩, 0, a.2.2⟩
          invFun := fun l =>
            let q := (Fintype.equivFin lay₀).symm l
            ⟨q.1.1, index₀ q.1.1 q.1.2, q.2.2⟩
          left_inv := fun ⟨i, p, s⟩ => by simp [index₀]
          right_inv := fun l => by
            let q := (Fintype.equivFin lay₀).symm l
            have hq : (⟨⟨q.1.1, Fintype.equivFin (E₀.chargedGridIndex R₀ q.1.1 step₀) (index₀ q.1.1 q.1.2)⟩, 0, q.2.2⟩ : lay₀) = q := by
              rcases q with ⟨⟨i, r⟩, ⟨f, s⟩⟩
              fin_cases f
              simp [index₀]
            simpa only [q] using (congrArg (Fintype.equivFin lay₀) hq).trans ((Fintype.equivFin lay₀).apply_symm_apply l) }
      let ticket₁ : Bank₁ ≃ Fin P₀.weight.count :=
        { toFun := fun a => Fintype.equivFin lay₁ ⟨⟨a.1, Fintype.equivFin (E₁.chargedGridIndex R₁ a.1 step₁) a.2.1⟩, 0, a.2.2⟩
          invFun := fun l =>
            let q := (Fintype.equivFin lay₁).symm l
            ⟨q.1.1, index₁ q.1.1 q.1.2, q.2.2⟩
          left_inv := fun ⟨i, p, s⟩ => by simp [index₁]
          right_inv := fun l => by
            let q := (Fintype.equivFin lay₁).symm l
            have hq : (⟨⟨q.1.1, Fintype.equivFin (E₁.chargedGridIndex R₁ q.1.1 step₁) (index₁ q.1.1 q.1.2)⟩, 0, q.2.2⟩ : lay₁) = q := by
              rcases q with ⟨⟨i, r⟩, ⟨f, s⟩⟩
              fin_cases f
              simp [index₁]
            simpa only [q] using (congrArg (Fintype.equivFin lay₁) hq).trans ((Fintype.equivFin lay₁).apply_symm_apply l) }
      let encode : Node → (ℕ ⊕ ℕ) := Sum.elim (fun a => .inl (ticket₀ a).val) (fun k => .inr (ticket₁ k).val)
      ∀ (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
        (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
        (hSrc₁ : ∀ k, (src₁ k).source = owner₁ (room₁ k).val),
        let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
        let waves := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
        let installed := site.withMaterialPhases (twoPartitionPhaseRegister src₀ phase₁ other) waves
        ∀ (cover₀ : MixedPrimaryCover installed U₀) (cover₁ : MixedPrimaryCover installed P₀),
          E₀.ChargedBufferedLayout R₀ cover₀ src₀ (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ →
          E₁.ChargedBufferedLayout R₁ cover₁ src₁ (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ →
          (∀ a, cover₀.body a ⊆ Metric.closedBall (src₀ a).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / h₀ ^ par.β)))) →
          (∀ k, cover₁.body k ⊆ Metric.closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / h₀ ^ par.β)))) →
          (∀ a, (src₀ a).center = centers (.inl (ticket₀.symm a))) →
          (∀ k, (src₁ k).center = centers (.inr (ticket₁.symm k))) →
          ∀ (origins : L → E n) (o : L) (idx : Fin n → ℤ),
            (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
            2 * materialGridRadius n b ≤ site.atlas.radius →
            let pal₀ := fourierCellPrimaryPalette installed U₀ cover₀ o (twoPartitionEnlargedWindow site origins b o idx R_hit)
            let pal₁ := fourierCellPrimaryPalette installed P₀ cover₁ o (twoPartitionEnlargedWindow site origins b o idx R_hit)
            ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
              ∃ (mNode : Node →₀ ℤ),
                mNode.mapDomain encode = m ∧
                (∀ a ∈ mNode.support, encode a ∈ m.support ∧ mNode a = m (encode a)) ∧
                (∀ a ∈ mNode.support,
                  match a with
                  | .inl a₀ => ∃ y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
                      (site.chart o).symm y ∈ (site.chart (cover₀.source (ticket₀ a₀))).symm '' cover₀.body (ticket₀ a₀)
                  | .inr a₁ => ∃ y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
                      (site.chart o).symm y ∈ (site.chart (cover₁.source (ticket₁ a₁))).symm '' cover₁.body (ticket₁ a₁)) ∧
                (∀ a ∈ mNode.support, ∀ l ∈ mNode.support, l ∈ zone a) ∧
                (2 ≤ m.support.card → ∃ sign : Fin 4 → Fin 3, ∃ ℓ : Fin 4 → Node,
                  (some sign, ℓ) ∈ registeredClusterTests zone ∧
                  quarticOccurrenceWord sign ℓ = mNode ∧ ∀ j, ℓ j ∈ mNode.support) := by
  classical
  intro C_hit entry e h₀ span halo R_hit b d₀ d₁ Sites₀ Sites₁ Bank₀ Bank₁ Node centers owner winOf zone low
  have hC_hit : 0 ≤ C_hit := le_trans (by positivity) (le_max_left _ _)
  have hANN : 0 ≤ A := zero_le_one.trans hA
  have spec := (exists_enlarged_lattice_reference_entry_with_span par A δ fee tolerance C_hit
    hA hδ feeNN tol hC_hit).choose_spec
  have paid := spec.2.2 h₀ site.positive low (site.scale : ℝ) site.scale.property.le siteSmall
  have base := paid e e (Or.inl rfl) (Or.inl rfl)
  have nonneg : 0 ≤ halo := by dsimp only [halo, span, twoPartitionEnlargedSpan]; positivity
  refine ⟨nonneg, by rw [widthEq₀]; exact base.1, ?_⟩
  intro packets₀ packets₁ other later index₀ index₁ atoms₀ atoms₁ prim₀ prim₁ U₀ P₀ lay₀ lay₁ room₀ room₁
    ticket₀ ticket₁ encode src₀ src₁ hSrc₁ phase₁ waves installed cover₀ cover₁ layout₀ layout₁
    smallBody₀ smallBody₁ hCenter₀ hCenter₁ origins o idx active observation pal₀ pal₁ m hSupp hMass
  have hEncInj : Injective encode := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (ticket₀.injective (Fin.ext (Sum.inl.inj h)))
    · cases h
    · cases h
    · exact congrArg Sum.inr (ticket₁.injective (Fin.ext (Sum.inr.inj h)))
  have hInRange (l : ℕ ⊕ ℕ) (hl : l ∈ m.support) : ∃ a : Node, encode a = l := by
    rcases Finset.mem_union.mp (hSupp hl) with hl₀ | hl₁
    · obtain ⟨a, _, eqn⟩ := Finset.mem_image.mp hl₀
      rw [cover_primary_eq_inl cover₀ (fun _ => rfl) a] at eqn
      exact ⟨.inl (ticket₀.symm a), by simp only [encode, Sum.elim_inl, Equiv.apply_symm_apply, eqn]⟩
    · obtain ⟨k, _, eqn⟩ := Finset.mem_image.mp hl₁
      rw [cover_primary_eq_inr cover₁ (fun _ => rfl) k] at eqn
      exact ⟨.inr (ticket₁.symm k), by simp only [encode, Sum.elim_inr, Equiv.apply_symm_apply, eqn]⟩
  let mNode : Node →₀ ℤ := Finsupp.onFinset Finset.univ (fun a => m (encode a)) (fun _ _ => Finset.mem_univ _)
  have hNodeApply (a : Node) : mNode a = m (encode a) := rfl
  have hNodeSupp (a : Node) : a ∈ mNode.support ↔ encode a ∈ m.support := by
    simp only [Finsupp.mem_support_iff, hNodeApply]
  have hMapEq : mNode.mapDomain encode = m := by
    ext l
    by_cases hl : l ∈ m.support
    · obtain ⟨a, rfl⟩ := hInRange l hl
      rw [Finsupp.mapDomain_apply hEncInj, hNodeApply]
    · have hm0 : m l = 0 := Finsupp.notMem_support_iff.mp hl
      rw [hm0]
      by_cases hEx : ∃ a : Node, encode a = l
      · obtain ⟨a, rfl⟩ := hEx
        rw [Finsupp.mapDomain_apply hEncInj, hNodeApply, hm0]
      · exact Finsupp.mapDomain_notin_range mNode l hEx
  have hHitNode (a : Node) (ha : a ∈ mNode.support) :
      match a with
      | .inl a₀ => ∃ y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
          (site.chart o).symm y ∈ (site.chart (cover₀.source (ticket₀ a₀))).symm '' cover₀.body (ticket₀ a₀)
      | .inr a₁ => ∃ y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
          (site.chart o).symm y ∈ (site.chart (cover₁.source (ticket₁ a₁))).symm '' cover₁.body (ticket₁ a₁) := by
    have hl : encode a ∈ m.support := (hNodeSupp a).mp ha
    cases a with
    | inl a₀ =>
      rcases Finset.mem_union.mp (hSupp hl) with hl₀ | hl₁
      · obtain ⟨u, hu, eqn⟩ := Finset.mem_image.mp hl₀
        rw [cover_primary_eq_inl cover₀ (fun _ => rfl) u] at eqn
        have huEq : u = ticket₀ a₀ := Fin.ext (Sum.inl.inj eqn)
        subst huEq
        exact (Finset.mem_filter.mp hu).2
      · obtain ⟨k, _, eqn⟩ := Finset.mem_image.mp hl₁
        rw [cover_primary_eq_inr cover₁ (fun _ => rfl) k] at eqn
        cases eqn
    | inr a₁ =>
      rcases Finset.mem_union.mp (hSupp hl) with hl₀ | hl₁
      · obtain ⟨u, _, eqn⟩ := Finset.mem_image.mp hl₀
        rw [cover_primary_eq_inl cover₀ (fun _ => rfl) u] at eqn
        cases eqn
      · obtain ⟨k, hk, eqn⟩ := Finset.mem_image.mp hl₁
        rw [cover_primary_eq_inr cover₁ (fun _ => rfl) k] at eqn
        have hkEq : k = ticket₁ a₁ := Fin.ext (Sum.inr.inj eqn)
        subst hkEq
        exact (Finset.mem_filter.mp hk).2
  let z := nativeGridCenter (origins o) b idx
  let diam := ((n : ℝ) + 1) * (b : ℝ) + R_hit
  let leg := A * diam
  let reach : Node → ℝ := Sum.elim
    (fun _ => Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / h₀ ^ par.β)))
    (fun _ => Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / h₀ ^ par.β)))
  have hMesh : leg ≤ 4 * (w₀ : ℝ) := by rw [widthEq₀]; exact base.2.2.2.1
  let roomCenter : Node → E n := Sum.elim (fun a => (R₀ a.1.val).center) (fun k => (R₁ k.1.val).center)
  have hits (a : Node) (ha : a ∈ mNode.support) :
      ChargedLatticeLetterAt site (owner a) (roomCenter a) (centers a) (w₀ : ℝ) leg (reach a) ((site.chart o).symm z) := by
    cases a with
    | inl a₀ =>
      have hhit := hHitNode (.inl a₀) ha
      have hce : (src₀ (ticket₀ a₀)).center = centers (.inl a₀) := by
        simpa only [Equiv.symm_apply_apply] using hCenter₀ (ticket₀ a₀)
      have hroomEq : room₀ (ticket₀ a₀) = a₀.1 := by simp [room₀, ticket₀, lay₀]
      have hLat := twoPartition_left_enlarged_lattice_letter_at R₀ E₀ (twoPartitionPhaseRegister src₀ phase₁ other) waves
        cover₀ src₀ (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ layout₀
        w₀ bumps₀ wide₀ δ A hA compare carried origins b o idx R_hit base.2.2.1 hMesh
        (ticket₀ a₀) hhit active observation z (Metric.mem_closedBall_self (materialGridRadius_pos n b).le)
        (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / h₀ ^ par.β)))
        (smallBody₀ (ticket₀ a₀))
        (by rw [(layout₀.1 (ticket₀ a₀)).2.2.1]; exact E₀.charged_grid_phase_center_mem R₀ order₀ step₀ (d₀ : ℝ) atoms₀ (ticket₀ a₀))
      simpa only [hroomEq, hce, owner, roomCenter, reach, Sum.elim_inl, leg, diam] using hLat
    | inr a₁ =>
      have hhit := hHitNode (.inr a₁) ha
      have hce : (src₁ (ticket₁ a₁)).center = centers (.inr a₁) := by
        simpa only [Equiv.symm_apply_apply] using hCenter₁ (ticket₁ a₁)
      have hroomEq : room₁ (ticket₁ a₁) = a₁.1 := by simp [room₁, ticket₁, lay₁]
      have hLat := twoPartition_right_lattice_letter_at R₁ E₁ (twoPartitionPhaseRegister src₀ phase₁ other) waves
        cover₁ src₁ (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ layout₁
        w₀ w₁ hwLe bumps₁ coarseWin₁ δ A hA compare carried origins b o idx R_hit base.2.2.1 hMesh
        (ticket₁ a₁) hhit active observation z (Metric.mem_closedBall_self (materialGridRadius_pos n b).le)
        (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / h₀ ^ par.β)))
        (smallBody₁ (ticket₁ a₁))
        (by rw [(layout₁.1 (ticket₁ a₁)).2.2.1]; exact E₁.charged_grid_phase_center_mem R₁ order₁ step₁ (d₁ : ℝ) atoms₁ (ticket₁ a₁))
      simpa only [hroomEq, hce, owner, roomCenter, reach, Sum.elim_inr, leg, diam] using hLat
  let bandOf : Node → ℝ := Sum.elim (fun _ => e) (fun _ => e + 2 * par.β)
  have hBandOf (a : Node) : bandOf a = e ∨ bandOf a = e + 2 * par.β := by
    cases a <;> simp [bandOf]
  have close (a : Node) (ha : a ∈ mNode.support) (l : Node) (hl : l ∈ mNode.support) : l ∈ zone a := by
    have gates := paid (bandOf a) (bandOf l) (hBandOf a) (hBandOf l)
    have hFit : A * (leg + reach a) + leg ≤ 4 * (w₀ : ℝ) := by
      cases a <;> simpa [bandOf, reach, d₀, d₁, leg, diam, R_hit, widthEq₀] using gates.2.2.2.2.2.1
    have hCollar : (site.scale : ℝ) * (leg + reach a) ≤ δ := by
      cases a <;> simpa [bandOf, reach, d₀, d₁, leg, diam, R_hit] using gates.2.2.2.2.1
    obtain ⟨visSrc, inEight, _, motion⟩ := (hits a ha).common_reference (hits l hl)
      hANN compare hCollar hFit
    have hInWin : (site.chart (owner l)) ((site.chart (owner a)).symm (centers a)) ∈ winOf l := by
      cases l with
      | inl l₀ =>
        have hK := Metric.closedBall_subset_closedBall (wide₀ l₀.1) inEight
        exact (R₀ l₀.1.val).subset ((E₀.buffer l₀.1.val).2 hK).1
      | inr l₁ => exact (coarseWin₁ l₁.1).1 inEight
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, visSrc, hInWin, ?_⟩
    rw [dist_comm]
    have hBound : A * (leg + reach a) + leg + reach l ≤ halo := by
      cases a <;> cases l <;> simpa [bandOf, reach, d₀, d₁, leg, diam, R_hit, halo, span] using gates.2.1
    exact motion.trans hBound
  have hMassNode : (∑ a ∈ mNode.support, |(mNode a : ℝ)|) ≤ 4 := by
    have hImg : mNode.support.image encode = m.support := by
      ext l
      simp only [Finset.mem_image, hNodeSupp]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hl; obtain ⟨a, rfl⟩ := hInRange l hl; exact ⟨a, hl, rfl⟩
    have hSumEq : (∑ a ∈ mNode.support, |(mNode a : ℝ)|) = ∑ l ∈ m.support, |(m l : ℝ)| := by
      rw [← hImg, Finset.sum_image (fun x _ y _ h => hEncInj h)]
      exact Finset.sum_congr rfl fun a _ => by rw [hNodeApply]
    rw [hSumEq]; exact hMass
  have hCardEq : mNode.support.card = m.support.card := by
    have hImg : mNode.support.image encode = m.support := by
      ext l
      simp only [Finset.mem_image, hNodeSupp]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hl; obtain ⟨a, rfl⟩ := hInRange l hl; exact ⟨a, hl, rfl⟩
    rw [← hImg, Finset.card_image_of_injective _ hEncInj]
  refine ⟨mNode, hMapEq, fun a ha => ⟨(hNodeSupp a).mp ha, hNodeApply a⟩, hHitNode, close, ?_⟩
  intro hTwo
  rw [← hCardEq] at hTwo
  obtain ⟨sign, ℓ, hTest, hWord, hMem⟩ := registeredClusterTests_complete zone mNode hTwo hMassNode close
  exact ⟨sign, ℓ, hTest, hWord, hMem⟩

/-- **Two-Partition Visible Radial Cell Words (Enlarged 1-Hop / 2-Hop Windows)**:
Generalizes `ReachedGaussianPartition.charged_visible_radial_cell_words` to TWO INDEPENDENT PARTITIONS
Band 0 `(R₀, E₀, w₀)` on `Sum.inl` ⊕ Band 1 `(R₁, E₁, w₁)` on `Sum.inr` with arbitrary pre-state
enlarged cell-palette constants `C_cell_0, C_cell_1 ≥ 0`! -/
theorem twoPartition_visible_radial_cell_words
    {n h : ℕ} {L M : Type*} {H₀ H₁ : L → Type*} {S : Type}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner₀ owner₁ : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {r₀ r₁ : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h) (Hh := H₀ (owner₀ xm)) site (owner₀ xm) tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r₀ xm)
    (E₀ : ReachedGaussianPartition R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h) (Hh := H₁ (owner₁ xm)) site (owner₁ xm) tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r₁ xm)
    (E₁ : ReachedGaussianPartition R₁)
    (order₀ p₀ N₀ sheets₀ degree₀ slots₀ : ℕ) (C₀ : ℝ)
    (order₁ p₁ N₁ sheets₁ degree₁ slots₁ : ℕ) (C₁ : ℝ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step₀ step₁ : {s : ℝ // 0 < s})
    (spacing₀ : (step₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ par.β)
    (spacing₁ : (step₁ : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)) * site.amplitude ^ par.β)
    (w₀ w₁ : {s : ℝ // 0 < s})
    (widthEq₀ : (w₀ : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (hwLe : (w₁ : ℝ) ≤ (w₀ : ℝ))
    (within₀ : Real.sqrt (site.amplitude ^ blockExponent stage) ≤ (w₀ : ℝ))
    (within₁ : Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)) ≤ (w₁ : ℝ))
    (bumps₀ : E₀.PhysicalBumps R₀ w₀) (wide₀ : ∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val)
    (bumps₁ : E₁.PhysicalBumps R₁ w₁)
    (coarseWin₁ : ∀ j : ↥E₁.labels,
      Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
      (site.chart (owner₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
        site.window (owner₁ j.val))
    (siteSmall : (site.scale : ℝ) ≤ 1)
    (sheetBound₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀)
    (sheetBound₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁)
    (cut₀ : ∀ i : ↥E₀.labels, (R₀ i.val).ground.cut = physicalGroundCutoff n)
    (cut₁ : ∀ i : ↥E₁.labels, (R₁ i.val).ground.cut = physicalGroundCutoff n)
    (rate₀ value₀ : ℝ) (pos₀ : 0 < rate₀)
    (early₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.PolynomialGaussianBounds r₀ rate₀ value₀)
    (rate₁ value₁ : ℝ) (pos₁ : 0 < rate₁)
    (early₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.PolynomialGaussianBounds r₁ rate₁ value₁)
    (admitted₀ : ∀ i a, E₀.admitsBand R₀ order₀ par (blockExponent stage) site.amplitude i a)
    (admitted₁ : ∀ i a, E₁.admitsBand R₁ order₁ par (blockExponent stage + 2 * par.β) site.amplitude i a)
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (selected₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
    (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
    (selected₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1)
    (A δ fee tolerance C_cell_0 C_cell_1 : ℝ)
    (hA : 1 ≤ A) (hδ : 0 < δ) (feeNN : 0 ≤ fee) (tol : 0 < tolerance)
    (hC0 : 0 ≤ C_cell_0) (hC1 : 0 ≤ C_cell_1)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ A)
    (carried : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o) :
    let C_hit := max ((n : ℝ) + 1) (max C_cell_0 C_cell_1)
    let entry := (exists_enlarged_lattice_reference_entry_with_span par A δ fee tolerance C_hit
      hA hδ feeNN tol (le_trans (by positivity) (le_max_left _ _))).choose
    let e := blockExponent stage
    let h₀ := site.amplitude
    let span := twoPartitionEnlargedSpan n A C_hit
    let halo := span * h₀ ^ (e / 2 - par.β)
    let R_hit := C_hit * h₀ ^ (e / 2 - par.β)
    let b : {s : ℝ // 0 < s} := ⟨Real.sqrt (h₀ ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d₀ : {s : ℝ // 0 < s} := ⟨Real.sqrt (h₀ ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d₁ : {s : ℝ // 0 < s} := ⟨Real.sqrt (h₀ ^ (e + 2 * par.β)), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let Sites₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀
    let Sites₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁
    let Bank₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀ × Fin slots₀
    let Bank₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁ × Fin slots₁
    let Node := Bank₀ ⊕ Bank₁
    let centers : Node → E n := Sum.elim
      (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
      (fun k => physicalLatticeSite (step₁ : ℝ) k.2.1.2.val)
    let owner : Node → L := Sum.elim (fun a => owner₀ a.1.val) (fun k => owner₁ k.1.val)
    let winOf : Node → Set (E n) := Sum.elim (fun a => (R₀ a.1.val).packet.window) (fun k => (R₁ k.1.val).packet.window)
    let zone := chargedVisibleClusterZone site.chart owner centers winOf halo
    h₀ ≤ entry → 0 ≤ halo ∧ halo ≤ (w₀ : ℝ) ∧
    ∀ (packets₀ : ∀ v : Sites₀, RadialFixedMomentPacket (arity₀ v.1) degree₀ slots₀)
      (packets₁ : ∀ v : Sites₁, RadialFixedMomentPacket (arity₁ v.1) degree₁ slots₁)
      (other : (ℕ ⊕ ℕ) → M → ℝ) (later : (ℕ ⊕ ℕ) → ℝ),
      let index₀ := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R₀ i step₀)).symm
      let index₁ := fun i : ↥E₁.labels => (Fintype.equivFin (E₁.chargedGridIndex R₁ i step₁)).symm
      let atoms₀ := fun i l => E₀.radialSiteMomentAtoms R₀ order₀ i (arity₀ i) (selected₀ i) (packets₀ ⟨i, index₀ i l⟩)
      let atoms₁ := fun i l => E₁.radialSiteMomentAtoms R₁ order₁ i (arity₁ i) (selected₁ i) (packets₁ ⟨i, index₁ i l⟩)
      let prim₀ := fun i => E₀.chargedGridPrimary R₀ order₀ p₀ C₀ par (Or.inl rfl) i d₀ step₀
      let prim₁ := fun i => E₁.chargedGridPrimary R₁ order₁ p₁ C₁ par (Or.inr rfl) i d₁ step₁
      let U₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨originalSiteLatticeWeight atoms₀ prim₀ (fun _ => (d₀ : ℝ) ^ 2), sampledPrimaryLabel⟩
      let P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨originalSiteLatticeWeight atoms₁ prim₁ (fun _ => (d₁ : ℝ) ^ 2),
        fun k => Finsupp.single (.inr k.val) 1⟩
      let lay₀ := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))), Fin 1 × Fin slots₀
      let lay₁ := Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))), Fin 1 × Fin slots₁
      let room₀ := fun l : Fin U₀.weight.count => ((Fintype.equivFin lay₀).symm l).1.1
      let room₁ := fun l : Fin P₀.weight.count => ((Fintype.equivFin lay₁).symm l).1.1
      let ticket₀ : Bank₀ ≃ Fin U₀.weight.count :=
        { toFun := fun a => Fintype.equivFin lay₀ ⟨⟨a.1, Fintype.equivFin (E₀.chargedGridIndex R₀ a.1 step₀) a.2.1⟩, 0, a.2.2⟩
          invFun := fun l =>
            let q := (Fintype.equivFin lay₀).symm l
            ⟨q.1.1, index₀ q.1.1 q.1.2, q.2.2⟩
          left_inv := fun ⟨i, p, s⟩ => by simp [index₀]
          right_inv := fun l => by
            let q := (Fintype.equivFin lay₀).symm l
            have hq : (⟨⟨q.1.1, Fintype.equivFin (E₀.chargedGridIndex R₀ q.1.1 step₀) (index₀ q.1.1 q.1.2)⟩, 0, q.2.2⟩ : lay₀) = q := by
              rcases q with ⟨⟨i, r⟩, ⟨f, s⟩⟩
              fin_cases f
              simp [index₀]
            simpa only [q] using (congrArg (Fintype.equivFin lay₀) hq).trans ((Fintype.equivFin lay₀).apply_symm_apply l) }
      let ticket₁ : Bank₁ ≃ Fin P₀.weight.count :=
        { toFun := fun a => Fintype.equivFin lay₁ ⟨⟨a.1, Fintype.equivFin (E₁.chargedGridIndex R₁ a.1 step₁) a.2.1⟩, 0, a.2.2⟩
          invFun := fun l =>
            let q := (Fintype.equivFin lay₁).symm l
            ⟨q.1.1, index₁ q.1.1 q.1.2, q.2.2⟩
          left_inv := fun ⟨i, p, s⟩ => by simp [index₁]
          right_inv := fun l => by
            let q := (Fintype.equivFin lay₁).symm l
            have hq : (⟨⟨q.1.1, Fintype.equivFin (E₁.chargedGridIndex R₁ q.1.1 step₁) (index₁ q.1.1 q.1.2)⟩, 0, q.2.2⟩ : lay₁) = q := by
              rcases q with ⟨⟨i, r⟩, ⟨f, s⟩⟩
              fin_cases f
              simp [index₁]
            simpa only [q] using (congrArg (Fintype.equivFin lay₁) hq).trans ((Fintype.equivFin lay₁).apply_symm_apply l) }
      let encode : Node → (ℕ ⊕ ℕ) := Sum.elim (fun a => .inl (ticket₀ a).val) (fun k => .inr (ticket₁ k).val)
      ∃ (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
        (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
        (hSrc₁ : ∀ k, (src₁ k).source = owner₁ (room₁ k).val),
        let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
        let waves := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
        let installed := site.withMaterialPhases (twoPartitionPhaseRegister src₀ phase₁ other) waves
        ∃ (cover₀ : MixedPrimaryCover installed U₀) (cover₁ : MixedPrimaryCover installed P₀),
          E₀.ChargedBufferedLayout R₀ cover₀ src₀ (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ ∧
          E₁.ChargedBufferedLayout R₁ cover₁ src₁ (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ ∧
          (∀ a, cover₀.body a ⊆ Metric.closedBall (src₀ a).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / h₀ ^ par.β)))) ∧
          (∀ k, cover₁.body k ⊆ Metric.closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / h₀ ^ par.β)))) ∧
          (∀ a, (src₀ a).center = centers (.inl (ticket₀.symm a)) ∧ ‖(src₀ a).frequency‖ ≤ value₀) ∧
          (∀ k, (src₁ k).center = centers (.inr (ticket₁.symm k)) ∧ ‖(src₁ k).frequency‖ ≤ value₁) ∧
          ∀ (origins : L → E n) (o : L) (idx : Fin n → ℤ),
            (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
            2 * materialGridRadius n b ≤ site.atlas.radius →
            let pal₀ := fourierCellPrimaryPalette installed U₀ cover₀ o (twoPartitionEnlargedWindow site origins b o idx R_hit)
            let pal₁ := fourierCellPrimaryPalette installed P₀ cover₁ o (twoPartitionEnlargedWindow site origins b o idx R_hit)
            ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
              ∃ (mNode : Node →₀ ℤ),
                mNode.mapDomain encode = m ∧
                (∀ a ∈ mNode.support, encode a ∈ m.support ∧ mNode a = m (encode a)) ∧
                (∀ a ∈ mNode.support,
                  match a with
                  | .inl a₀ => ∃ y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
                      (site.chart o).symm y ∈ (site.chart (cover₀.source (ticket₀ a₀))).symm '' cover₀.body (ticket₀ a₀)
                  | .inr a₁ => ∃ y ∈ twoPartitionEnlargedWindow site origins b o idx R_hit,
                      (site.chart o).symm y ∈ (site.chart (cover₁.source (ticket₁ a₁))).symm '' cover₁.body (ticket₁ a₁)) ∧
                (∀ a ∈ mNode.support, ∀ l ∈ mNode.support, l ∈ zone a) ∧
                (2 ≤ m.support.card → ∃ sign : Fin 4 → Fin 3, ∃ ℓ : Fin 4 → Node,
                  (some sign, ℓ) ∈ registeredClusterTests zone ∧
                  quarticOccurrenceWord sign ℓ = mNode ∧ ∀ j, ℓ j ∈ mNode.support) := by
  classical
  intro C_hit entry e h₀ span halo R_hit b d₀ d₁ Sites₀ Sites₁ Bank₀ Bank₁ Node centers owner winOf zone low
  have hC_hit : 0 ≤ C_hit := le_trans (by positivity) (le_max_left _ _)
  have spec := (exists_enlarged_lattice_reference_entry_with_span par A δ fee tolerance C_hit
    hA hδ feeNN tol hC_hit).choose_spec
  have small := low.trans spec.2.1
  have hCore := twoPartition_visible_radial_cell_words_of_covers R₀ E₀ R₁ E₁
    order₀ p₀ degree₀ slots₀ C₀ order₁ p₁ degree₁ slots₁ C₁ par step₀ step₁ w₀ w₁ widthEq₀ hwLe
    bumps₀ wide₀ bumps₁ coarseWin₁ siteSmall arity₀ selected₀ arity₁ selected₁
    A δ fee tolerance C_cell_0 C_cell_1 hA hδ feeNN tol hC0 hC1 compare carried low
  refine ⟨hCore.1, hCore.2.1, ?_⟩
  intro packets₀ packets₁ other later index₀ index₁ atoms₀ atoms₁ prim₀ prim₁ U₀ P₀ lay₀ lay₁ room₀ room₁
    ticket₀ ticket₁ encode
  obtain ⟨rawCov₀, _, _, src₀, layoutRaw₀, smallBody₀, rows₀⟩ :=
    E₀.charged_sitewise_native_velocities_with_center_radius R₀ order₀ p₀ N₀ sheets₀ slots₀ C₀ par
      (Or.inl rfl) small step₀ spacing₀ w₀ within₀ bumps₀ siteSmall sheetBound₀ cut₀ rate₀ value₀ pos₀
      early₀ admitted₀ atoms₀ (fun _ _ => le_rfl) other later
  obtain ⟨rawCov₁, _, _, src₁, layoutRaw₁, smallBody₁, rows₁⟩ :=
    E₁.charged_sitewise_native_velocities_with_center_radius R₁ order₁ p₁ N₁ sheets₁ slots₁ C₁ par
      (Or.inr rfl) small step₁ spacing₁ w₁ within₁ bumps₁ siteSmall sheetBound₁ cut₁ rate₁ value₁ pos₁
      early₁ admitted₁ atoms₁ (fun _ _ => le_rfl) other later
  have hSrc₁ : ∀ k, (src₁ k).source = owner₁ (room₁ k).val := fun k => (layoutRaw₁.2 k).1
  refine ⟨src₀, src₁, hSrc₁, ?_⟩
  intro phase₁ waves installed
  let cover₀ : MixedPrimaryCover installed U₀ :=
    ⟨rawCov₀.source, rawCov₀.body, rawCov₀.primary, rawCov₀.closed, rawCov₀.realBody, rawCov₀.imagBody,
      rawCov₀.label, rawCov₀.countRate, rawCov₀.loss, rawCov₀.count⟩
  let cover₁ : MixedPrimaryCover installed P₀ :=
    ⟨rawCov₁.source, rawCov₁.body, fun k => .inr k.val, rawCov₁.closed, rawCov₁.realBody, rawCov₁.imagBody,
      fun _ => Or.inl rfl, rawCov₁.countRate, rawCov₁.loss, rawCov₁.count⟩
  have hCenter₀ (a : Fin U₀.weight.count) : (src₀ a).center = centers (.inl (ticket₀.symm a)) := (rows₀ a).2.2.1
  have hCenter₁ (k : Fin P₀.weight.count) : (src₁ k).center = centers (.inr (ticket₁.symm k)) := (rows₁ k).2.2.1
  have hSmall₀ (a : Fin U₀.weight.count) :
      cover₀.body a ⊆ Metric.closedBall (src₀ a).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / h₀ ^ par.β))) := by
    rw [hCenter₀ a]; exact smallBody₀ a
  have hSmall₁ (k : Fin P₀.weight.count) :
      cover₁.body k ⊆ Metric.closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / h₀ ^ par.β))) := by
    rw [hCenter₁ k]; exact smallBody₁ k
  exact ⟨cover₀, cover₁, layoutRaw₀, layoutRaw₁, hSmall₀, hSmall₁,
    fun a => ⟨hCenter₀ a, (rows₀ a).2.2.2.2.1⟩,
    fun k => ⟨hCenter₁ k, (rows₁ k).2.2.2.2.1⟩,
    hCore.2.2 packets₀ packets₁ other later src₀ src₁ hSrc₁ cover₀ cover₁
      layoutRaw₀ layoutRaw₁ hSmall₀ hSmall₁ hCenter₀ hCenter₁⟩

end TwoPartitionVisibilityAndDet

/-! ## Section 4: End-to-End Two-Partition Four-Stage Carrier Oracle -/

section FourStageCarrierOracle

private theorem chargedGridPhaseData_at_ticket
    {n h : ℕ} {L M : Type*} {Hh : L → Type*} {S : Type}
    [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner xm) tensor metric
      (laws (owner xm)) (bodies (owner xm)) r xm)
    (E₀ : ReachedGaussianPartition R)
    (order degree slots : ℕ) (step : {t : ℝ // 0 < t}) (d : ℝ)
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (shape : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (packets : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step),
      RadialFixedMomentPacket (arity v.1) degree slots)
    (k : Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step × Fin slots) :
    let index := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm
    let atoms := fun i l => E₀.radialSiteMomentAtoms R order i (arity i) (shape i) (packets ⟨i, index i l⟩)
    let lay := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))), Fin 1 × Fin slots
    let tkt : Fin (Fintype.card lay) :=
      Fintype.equivFin lay ⟨⟨k.1, Fintype.equivFin (E₀.chargedGridIndex R k.1 step) k.2.1⟩, 0, k.2.2⟩
    E₀.chargedGridPhaseData R order step d atoms tkt =
      ⟨owner k.1.val, physicalLatticeSite (step : ℝ) k.2.1.2.val,
        (((E₀.gaussian R order k.1).menu k.2.1.1).mark
          (radialMomentCommonRead (R k.1.val).packet.sheet (R k.1.val).packet.arity (arity k.1) (shape k.1)
            ((packets ⟨k.1, k.2.1⟩).rule.node k.2.2))
          (d, physicalLatticeSite (step : ℝ) k.2.1.2.val)).frequency⟩ := by
  intro index atoms lay tkt
  let evalNode : lay → L × E n × StrongDual ℝ (E n) := fun node =>
    let i := node.1.1
    let l := node.1.2
    let pick := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
    let center := physicalLatticeSite (step : ℝ) pick.2.val
    let θ := (atoms i l).point node.2.2
    ⟨owner i.val, center, (((E₀.gaussian R order i).menu pick.1).mark θ (d, center)).frequency⟩
  have h1 : E₀.chargedGridPhaseData R order step d atoms tkt =
      evalNode ⟨⟨k.1, Fintype.equivFin (E₀.chargedGridIndex R k.1 step) k.2.1⟩, 0, k.2.2⟩ :=
    congrArg evalNode ((Fintype.equivFin lay).symm_apply_apply _)
  let evalPick : E₀.chargedGridIndex R k.1 step → L × E n × StrongDual ℝ (E n) := fun pick =>
    let center := physicalLatticeSite (step : ℝ) pick.2.val
    let θ := radialMomentCommonRead (R k.1.val).packet.sheet (R k.1.val).packet.arity (arity k.1) (shape k.1)
      ((packets ⟨k.1, pick⟩).rule.node k.2.2)
    ⟨owner k.1.val, center, (((E₀.gaussian R order k.1).menu pick.1).mark θ (d, center)).frequency⟩
  have h2 : evalNode ⟨⟨k.1, Fintype.equivFin (E₀.chargedGridIndex R k.1 step) k.2.1⟩, 0, k.2.2⟩ =
      evalPick k.2.1 :=
    congrArg evalPick ((Fintype.equivFin (E₀.chargedGridIndex R k.1 step)).symm_apply_apply k.2.1)
  exact h1.trans h2

private theorem det_eq_of_room_eq
    {n h : ℕ} {L M : Type*} {Hh : L → Type*} {S : Type}
    [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ p : M, OriginalSpatialSiteRoom (h := h) site (owner p) tensor metric
      (laws (owner p)) (bodies (owner p)) r p}
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ (E n))
    {p₁ p₂ : M} (hp : p₁ = p₂) {y₁ y₂ : E n} (hy : y₁ = y₂)
    (hv₁ : y₁ ∈ (R p₁).packet.window) (hv₂ : y₂ ∈ (R p₂).packet.window)
    (ξ : StrongDual ℝ (E n)) :
    (materialGridCenterMatrix tensor dual basis ((R p₁).normal.row y₁)
      (twoPartitionActualKernelCoords (R p₁).packet y₁ hv₁) ξ).det =
    (materialGridCenterMatrix tensor dual basis ((R p₂).normal.row y₂)
      (twoPartitionActualKernelCoords (R p₂).packet y₂ hv₂) ξ).det := by
  subst hp; subst hy; rfl

private theorem materialGridCenterMatrix_smul_det
    {n q : ℕ} {S : Type} {Idx F : Type*} [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Basis Idx ℝ (StrongDual ℝ (E n))) (basis : Basis Idx ℝ F)
    (B : S →L[ℝ] CriticalEmbedding.E q) (frame : B.ker ≃ₗᵢ[ℝ] F)
    (c : ℝ) (ξ : StrongDual ℝ (E n)) :
    (materialGridCenterMatrix j₀ dual basis B frame (c • ξ)).det =
      c ^ Fintype.card Idx * (materialGridCenterMatrix j₀ dual basis B frame ξ).det := by
  rw [materialGridCenterMatrix_registered, materialGridCenterMatrix_registered]
  have hMat : nativeRegisteredPencilMatrix j₀ dual (fun i => (frame.symm (basis i) : S)) (c • ξ) =
      c • nativeRegisteredPencilMatrix j₀ dual (fun i => (frame.symm (basis i) : S)) ξ := by
    ext i l
    simp only [nativeRegisteredPencilMatrix, Matrix.smul_apply, smul_eq_mul,
      coordinatePencilOperator_apply, mixedStressCovector, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply]
  rw [hMat, Matrix.det_smul, smul_eq_mul]

/-- `MaterialGridKernelCosts.rates basis` is idempotent (since `joint` depends only on `rightInverse`). -/
theorem materialGridKernelCosts_rates_idempotent
    {F Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (basis : Module.Basis Idx ℝ F) (R : MixedInverseRates) :
    MaterialGridKernelCosts.rates basis (MaterialGridKernelCosts.rates basis R) =
      MaterialGridKernelCosts.rates basis R := rfl

/-- Upgrading `rates` to `MaterialGridKernelCosts.rates basis rates` preserves `MaterialGridCarrierSource`
(none of its fields read `rates.kernel`, and `spectralFraction` reads only `rates.rightInverse`). -/
def materialGridCarrierSource_kernelRates
    {n q : ℕ} {L M : Type*} {S : Type} {BIdx F₁ : Type*}
    [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {installed : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {dual : Basis BIdx ℝ (StrongDual ℝ (E n))} {basis : Basis BIdx ℝ F₁}
    {rates : MixedInverseRates} {budget : MaterialGridKernelCosts} {J : ℕ}
    {o : L} {m : (ℕ ⊕ ℕ) →₀ ℤ} {center : E n} {rad exp Δ : ℝ}
    (src : MaterialGridCarrierSource (q := q) installed j₀ dual basis rates budget J o m center rad exp Δ) :
    MaterialGridCarrierSource (q := q) installed j₀ dual basis
      (MaterialGridKernelCosts.rates basis rates) budget J o m center rad exp Δ where
  domain := src.domain
  openDomain := src.openDomain
  readingDomain := src.readingDomain
  frame := src.frame
  strength := src.strength
  referenceBasis := src.referenceBasis
  nominal := src.nominal
  angleBound := src.angleBound
  centerCost := src.centerCost
  spectrum := src.spectrum
  fastest := src.fastest
  phaseSmooth := src.phaseSmooth
  phaseFirst := src.phaseFirst
  hessian := src.hessian
  phaseJets := src.phaseJets
  rowSlope := src.rowSlope
  material := src.material

/-- Order monotonicity for `MaterialGridCarrierSource`: a single carrier source built at `J₂`
immediately yields a carrier source at any lower order `J₁ ≤ J₂`. -/
def materialGridCarrierSource_lower_order
    {n q : ℕ} {L M : Type*} {S : Type} {BIdx F₁ : Type*}
    [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {installed : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {dual : Basis BIdx ℝ (StrongDual ℝ (E n))} {basis : Basis BIdx ℝ F₁}
    {rates : MixedInverseRates} {budget : MaterialGridKernelCosts} {J₁ J₂ : ℕ}
    (hJ : J₁ ≤ J₂)
    {o : L} {m : (ℕ ⊕ ℕ) →₀ ℤ} {center : E n} {rad exp Δ : ℝ}
    (src : MaterialGridCarrierSource (q := q) installed j₀ dual basis rates budget J₂ o m center rad exp Δ) :
    MaterialGridCarrierSource (q := q) installed j₀ dual basis rates budget J₁ o m center rad exp Δ where
  domain := src.domain
  openDomain := src.openDomain
  readingDomain := src.readingDomain
  frame := src.frame
  strength := src.strength
  referenceBasis := src.referenceBasis
  nominal := src.nominal
  angleBound := src.angleBound
  centerCost := src.centerCost
  spectrum := src.spectrum
  fastest := src.fastest
  phaseSmooth := src.phaseSmooth
  phaseFirst := src.phaseFirst
  hessian := src.hessian
  phaseJets := fun k hk1 hk2 => src.phaseJets k hk1 (hk2.trans hJ)
  rowSlope := src.rowSlope
  material := {
    src.material with
    position := fun i hi => src.material.position i (hi.trans hJ)
    rows := fun d hd1 hd2 => src.material.rows d hd1 (hd2.trans hJ)
    frameJets := fun d hd => src.material.frameJets d (hd.trans hJ) }

/-- Support-congruence transport for `MaterialGridCarrierSource`: if `(φ₁, w₁)` and `(φ₂, w₂)` agree
on every letter in `m.support`, then a carrier source on `site.withMaterialPhases φ₁ w₁` transports
directly to `site.withMaterialPhases φ₂ w₂` (e.g. `live_both → live_L` for Band-0 words!). -/
def materialGridCarrierSource_congr_support
    {n q : ℕ} {L M : Type*} {S : Type} {BIdx F₁ : Type*}
    [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    {φ₁ φ₂ : (ℕ ⊕ ℕ) → M → ℝ} {w₁ w₂ : (ℕ ⊕ ℕ) → ℝ}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {dual : Basis BIdx ℝ (StrongDual ℝ (E n))} {basis : Basis BIdx ℝ F₁}
    {rates : MixedInverseRates} {budget : MaterialGridKernelCosts} {J : ℕ}
    {o : L} {m : (ℕ ⊕ ℕ) →₀ ℤ} {center : E n} {rad exp Δ : ℝ}
    (hEq : ∀ l ∈ m.support, φ₁ l = φ₂ l ∧ w₁ l = w₂ l)
    (src : MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ₁ w₁)
      j₀ dual basis rates budget J o m center rad exp Δ) :
    MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ₂ w₂)
      j₀ dual basis rates budget J o m center rad exp Δ where
  domain := src.domain
  openDomain := src.openDomain
  readingDomain := src.readingDomain
  frame := src.frame
  strength := src.strength
  referenceBasis := src.referenceBasis
  nominal := src.nominal
  angleBound := src.angleBound
  centerCost := by
    have hCar : materialGridCenterCarrier (site.withMaterialPhases φ₂ w₂) o m exp center =
        materialGridCenterCarrier (site.withMaterialPhases φ₁ w₁) o m exp center := by
      unfold materialGridCenterCarrier
      have hFun : (fun y : E n => Complex.exp (Complex.I *
          ((∑ v ∈ m.support, (m v : ℝ) * (site.withMaterialPhases φ₂ w₂).phase o v y /
              (site.withMaterialPhases φ₂ w₂).wavelength o v : ℝ) : ℂ))) =
        (fun y : E n => Complex.exp (Complex.I *
          ((∑ v ∈ m.support, (m v : ℝ) * (site.withMaterialPhases φ₁ w₁).phase o v y /
              (site.withMaterialPhases φ₁ w₁).wavelength o v : ℝ) : ℂ))) := by
        funext y
        refine congrArg (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ))) ?_
        refine Finset.sum_congr rfl fun v hv => ?_
        have ⟨hφ, hw⟩ := hEq v hv
        simp only [MixedPhysicalSite.withMaterialPhases, hφ, hw]
      simp only [hFun]
    rw [hCar]
    exact src.centerCost
  spectrum := src.spectrum
  fastest := fun l hl => by
    have ⟨_, hw⟩ := hEq l hl
    simpa only [MixedPhysicalSite.withMaterialPhases, hw] using src.fastest l hl
  phaseSmooth := fun l hl => by
    have ⟨hφ, _⟩ := hEq l hl
    have hP : (site.withMaterialPhases φ₂ w₂).phase o l = (site.withMaterialPhases φ₁ w₁).phase o l := by
      funext y; simp only [MixedPhysicalSite.withMaterialPhases, hφ]
    rw [hP]
    exact src.phaseSmooth l hl
  phaseFirst := fun z hz l hl => by
    have ⟨hφ, _⟩ := hEq l hl
    have hP : (site.withMaterialPhases φ₂ w₂).phase o l = (site.withMaterialPhases φ₁ w₁).phase o l := by
      funext y; simp only [MixedPhysicalSite.withMaterialPhases, hφ]
    rw [hP]
    exact src.phaseFirst z hz l hl
  hessian := fun z hz l hl => by
    have ⟨hφ, _⟩ := hEq l hl
    have hP : (site.withMaterialPhases φ₂ w₂).phase o l = (site.withMaterialPhases φ₁ w₁).phase o l := by
      funext y; simp only [MixedPhysicalSite.withMaterialPhases, hφ]
    rw [hP]
    exact src.hessian z hz l hl
  phaseJets := fun k hk1 hk2 z hz l hl => by
    have ⟨hφ, _⟩ := hEq l hl
    have hP : (site.withMaterialPhases φ₂ w₂).phase o l = (site.withMaterialPhases φ₁ w₁).phase o l := by
      funext y; simp only [MixedPhysicalSite.withMaterialPhases, hφ]
    rw [hP]
    exact src.phaseJets k hk1 hk2 z hz l hl
  rowSlope := src.rowSlope
  material := src.material

/-- **Explicit-Cover End-to-End Two-Partition Carrier Oracle (Enlarged 1-Hop / 2-Hop Windows)**:
Given explicit `(src₀, src₁, cover₀, cover₁, layout₀, layout₁)` and ONE joint Band-0 ⊕ Band-1 draw
`(packets₀, packets₁)` avoiding all `registeredClusterTests zone` determinant failures (as elected by
`Neon2TwoPartitionJointLLL.exists_twoPartition_charged_mixed_grid_packets`), produces BOTH:
1. Uniform fine (`x = blockExponent stage + 2 * par.β`) `MaterialGridCarrierSource` for EVERY word
   `m` supported in the enlarged union palette `pal₀ ∪ pal₁` (covering `nativeGridPaletteWindow`,
   1-hop / 2-hop Band-0 `C_cell_0 * d₀ * h^(-par.β)`, and 1-hop Band-1 `C_cell_1 * d₀`), AND
2. Band-0 coarse (`x = blockExponent stage`) `MaterialGridCarrierSource` for EVERY pure-left word
   `m` supported in `pal₀`! -/
theorem twoPartition_carrier_from_joint_packets_of_covers
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {mM : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ₀ : ℝ}
    {Cm : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {Bf : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z mM ρ sf θ d ds ε δ₀ Cm code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) Bf}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {windows : MixedPriceGeometry atlas}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {basis₀ : Basis (Fin n) ℝ (E n)}
    {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code weight
          (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code weight
          (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ (E n))
    (J stage : ℕ) (orderPos : 1 ≤ J) (par : PhysicalFeedbackParameters n stage)
    (Cdet : {t : ℝ // 0 < t}) (α₀ : {t : ℝ // 0 < t}) (L₀ Rrow Krow value freqFee : ℝ)
    (hVal : 0 ≤ value) (hFreqFee : 0 ≤ freqFee) (hRrow : 0 ≤ Rrow) (hKrow : 0 ≤ Krow)
    (C_cell_0 C_cell_1 : ℝ) (hC0 : 0 ≤ C_cell_0) (hC1 : 0 ≤ C_cell_1) :
    let T : ℝ := atlas.integerPacketTransitionCost windows.window windows.closed windows.inside J
    let Btrans : ℝ := twoPartitionTransitionPrice atlas windows
    let C_hit : ℝ := max ((n : ℝ) + 1) (max C_cell_0 C_cell_1)
    ∃ A : ℝ, 1 ≤ A ∧ ∃ P₀ : ℝ, 0 ≤ P₀ ∧ ∃ gain : ℝ, 0 < gain ∧
      let cost := fun j : ℕ => ∑ l : Fin qFrame, materialTensorPullbackPrice j A * (‖physicalNormalColumnRead j₀ l‖ * Rrow)
      let rates := measuredGridInverseRates α₀ L₀ (cost J) (1 + P₀ * Krow) (((J.factorial : ℝ) * A ^ J) * 2) (value + 1) T J
      let budget := measuredGridKernelCosts (cost 1) (value + 1) T 4
      ∃ entry > 0, entry ≤ 1 ∧
      ∀ (c : L → E n) (s : {u : ℝ // 0 < u}) (small : (s : ℝ) ≤ 1) (blocks : ℕ → TransferBlock)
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
        state.amplitude ≤ entry →
      ∀ (ph : L → (ℕ ⊕ ℕ) → E n → ℝ) (wv : L → (ℕ ⊕ ℕ) → ℝ),
        let site := physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
          stage par.β par.beta_pos.le par.fine_width state ph wv
        ∀ (own₀ own₁ : M → L)
          (R₀ : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (own₀ p) j₀ met
            (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ p)) j₀ g
              (originalCutoffBody atlas chart (own₀ p))) k => (volume : Measure (NativeMarkSource 96 k))))
            (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ p)) j₀ g
              (originalCutoffBody atlas chart (own₀ p))) k => nativeSamplingUnitBall k))
            ((r / 2) * state.amplitude ^ par.β) p)
          (E₀ : ReachedGaussianPartition R₀)
          (trace₀ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₀ p) true)
          (R₁ : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (own₁ p) j₀ met
            (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ p)) j₀ g
              (originalCutoffBody atlas chart (own₁ p))) k => (volume : Measure (NativeMarkSource 96 k))))
            (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ p)) j₀ g
              (originalCutoffBody atlas chart (own₁ p))) k => nativeSamplingUnitBall k))
            ((r / 2) * state.amplitude ^ par.β) p)
          (E₁ : ReachedGaussianPartition R₁)
          (trace₁ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₁ p) true)
          (order₀ p₀ degree₀ slots₀ : ℕ) (C₀ : ℝ)
          (order₁ p₁ degree₁ slots₁ : ℕ) (C₁ : ℝ)
          (step₀ step₁ : {u : ℝ // 0 < u})
          (w₀ w₁ : {u : ℝ // 0 < u}),
          (w₀ : ℝ) = 33 * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 →
          (w₁ : ℝ) ≤ (w₀ : ℝ) →
          E₀.PhysicalBumps R₀ w₀ → (∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val) →
          E₁.PhysicalBumps R₁ w₁ →
          (coarseWin₁ : ∀ j : ↥E₁.labels,
            Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
            (site.chart (own₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
              site.window (own₁ j.val)) →
          ∀ (rate₀ rate₁ : ℝ),
          (∀ i : ↥E₀.labels, (R₀ i.val).packet.PolynomialGaussianBounds ((r / 2) * state.amplitude ^ par.β) rate₀ value) →
          (∀ i : ↥E₁.labels, (R₁ i.val).packet.PolynomialGaussianBounds ((r / 2) * state.amplitude ^ par.β) rate₁ value) →
          (∀ i : ↥E₀.labels, ∀ Z ⊆ (R₀ i.val).packet.window, (R₀ i.val).packet.JointCoefficientPrice 1 w₀ Z freqFee) →
          (∀ i : ↥E₁.labels, ∀ Z ⊆ (R₁ i.val).packet.window, (R₁ i.val).packet.JointCoefficientPrice 1 w₀ Z freqFee) →
          (∀ i : ↥E₀.labels, PurchasedNormalRowBounds (R₀ i.val).normal met J (R₀ i.val).packet.window w₀ Rrow Krow) →
          (∀ i : ↥E₁.labels, PurchasedNormalRowBounds (R₁ i.val).normal met J (R₁ i.val).packet.window w₀ Rrow Krow) →
          (∀ o : L, tsupport (atlas.part o) ⊆ windows.window o) →
        ∀ (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
          (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
          (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
          (shape₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1),
          let Sites₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀
          let Sites₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁
          let Bank₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀ × Fin slots₀
          let Bank₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁ × Fin slots₁
          let Node := Bank₀ ⊕ Bank₁
          let centers : Node → E n := Sum.elim
            (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
            (fun k => physicalLatticeSite (step₁ : ℝ) k.2.1.2.val)
          let owner : Node → L := Sum.elim (fun a => own₀ a.1.val) (fun k => own₁ k.1.val)
          let anchorM : Node → M := Sum.elim (fun a => a.1.val) (fun k => k.1.val)
          let roomOf : ∀ a : Node, OriginalSpatialSiteRoom (h := qFrame) site (owner a) j₀ met
            (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (owner a)) j₀ g
              (originalCutoffBody atlas chart (owner a))) k => (volume : Measure (NativeMarkSource 96 k))))
            (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (owner a)) j₀ g
              (originalCutoffBody atlas chart (owner a))) k => nativeSamplingUnitBall k))
            ((r / 2) * state.amplitude ^ par.β) (anchorM a) :=
            fun a => match a with | .inl a => R₀ a.1.val | .inr b => R₁ b.1.val
          let traceOf : ∀ a : Node, OriginalRadialRoomTrace (δ₁ := δ₁) bank (roomOf a) true :=
            fun a => match a with | .inl a => trace₀ a.1.val | .inr b => trace₁ b.1.val
          let ticketOf : ∀ a : Node, Fin (roomOf a).packet.count :=
            fun a => match a with | .inl a => a.2.1.1 | .inr b => b.2.1.1
          let arityOf : ∀ a : Node, Fin (roomOf a).packet.count → ℕ :=
            fun a => match a with | .inl a => arity₀ a.1 | .inr b => arity₁ b.1
          let shapeOf : ∀ a : Node, (roomOf a).packet.arity = fun j => arityOf a j + 1 :=
            fun a => match a with | .inl a => shape₀ a.1 | .inr b => shape₁ b.1
          let ref := fun a k : Node => (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
          let reading := fun a : Node => (traceOf a).registered_sheet (anchors := bank) (ticketOf a)
          let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
          let coord : Node → Node → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n) :=
            fun a k => twoPartitionCoordPullback site (owner a) (owner k) (centers a)
          let chartRead := fun a k => if a = k then idv else
            if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ Btrans then coord a k else idv
          let rf := fun a k => if ref a k ∈ (roomOf k).packet.window then
            fun t : radialMomentBody (arityOf k) => chartRead a k
              (twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) t)
            else fun _ => 0
          let fine : Node → Bool := Sum.elim (fun _ => false) (fun _ => true)
          let waveB := fun t : Bool => if t then state.amplitude ^ (blockExponent stage + 2 * par.β)
            else state.amplitude ^ blockExponent stage
          let cmpA := (original_charged_chart_displacement_near atlas windows).choose_spec.2.choose
          let halo := twoPartitionEnlargedSpan n cmpA C_hit *
            state.amplitude ^ (blockExponent stage / 2 - par.β)
          let R_hit := C_hit * state.amplitude ^ (blockExponent stage / 2 - par.β)
          let zone := chargedVisibleClusterZone site.chart owner centers (fun a => (roomOf a).packet.window) halo
          ∀ (packets₀ : ∀ v : Sites₀, RadialFixedMomentPacket (arity₀ v.1) degree₀ slots₀)
            (packets₁ : ∀ v : Sites₁, RadialFixedMomentPacket (arity₁ v.1) degree₁ slots₁),
            let draw : ∀ a : Node, radialMomentBody (arityOf a) := fun a => match a with
              | .inl a => (packets₀ ⟨a.1, a.2.1⟩).rule.node a.2.2
              | .inr b => (packets₁ ⟨b.1, b.2.1⟩).rule.node b.2.2
            (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
              (some sg, letters) ∈ registeredClusterTests zone →
              let word := quarticOccurrenceWord sg letters
              ∃ a ∈ word.support, ∃ visible : ref a a ∈ (roomOf a).packet.window,
                let frame := twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visible
                gain * state.amplitude ^ par.detLoss <
                  |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a)) frame
                    (∑ k ∈ word.support, ((word k : ℝ) * (waveB true / waveB (fine k))) • rf a k (draw k))).det|) →
            ∀ (other : (ℕ ⊕ ℕ) → M → ℝ) (later : (ℕ ⊕ ℕ) → ℝ),
              let d₀ : {u : ℝ // 0 < u} := ⟨Real.sqrt (state.amplitude ^ blockExponent stage),
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
              let d₁ : {u : ℝ // 0 < u} := ⟨Real.sqrt (state.amplitude ^ (blockExponent stage + 2 * par.β)),
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
              let index₀ := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R₀ i step₀)).symm
              let index₁ := fun i : ↥E₁.labels => (Fintype.equivFin (E₁.chargedGridIndex R₁ i step₁)).symm
              let atoms₀ := fun i l => E₀.radialSiteMomentAtoms R₀ order₀ i (arity₀ i) (shape₀ i) (packets₀ ⟨i, index₀ i l⟩)
              let atoms₁ := fun i l => E₁.radialSiteMomentAtoms R₁ order₁ i (arity₁ i) (shape₁ i) (packets₁ ⟨i, index₁ i l⟩)
              let prim₀ := fun i => E₀.chargedGridPrimary R₀ order₀ p₀ C₀ par (Or.inl rfl) i d₀ step₀
              let prim₁ := fun i => E₁.chargedGridPrimary R₁ order₁ p₁ C₁ par (Or.inr rfl) i d₁ step₁
              let U₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨originalSiteLatticeWeight atoms₀ prim₀ (fun _ => (d₀ : ℝ) ^ 2), sampledPrimaryLabel⟩
              let P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨originalSiteLatticeWeight atoms₁ prim₁ (fun _ => (d₁ : ℝ) ^ 2),
                fun k => Finsupp.single (.inr k.val) 1⟩
              let lay₀ := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))), Fin 1 × Fin slots₀
              let lay₁ := Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))), Fin 1 × Fin slots₁
              let room₀ := fun l : Fin U₀.weight.count => ((Fintype.equivFin lay₀).symm l).1.1
              let room₁ := fun l : Fin P₀.weight.count => ((Fintype.equivFin lay₁).symm l).1.1
              let ticket₀ : Bank₀ ≃ Fin U₀.weight.count :=
                { toFun := fun a => Fintype.equivFin lay₀ ⟨⟨a.1, Fintype.equivFin (E₀.chargedGridIndex R₀ a.1 step₀) a.2.1⟩, 0, a.2.2⟩
                  invFun := fun l =>
                    let q := (Fintype.equivFin lay₀).symm l
                    ⟨q.1.1, index₀ q.1.1 q.1.2, q.2.2⟩
                  left_inv := fun ⟨i, p, s⟩ => by simp [index₀]
                  right_inv := fun l => by
                    let q := (Fintype.equivFin lay₀).symm l
                    have hq : (⟨⟨q.1.1, Fintype.equivFin (E₀.chargedGridIndex R₀ q.1.1 step₀) (index₀ q.1.1 q.1.2)⟩, 0, q.2.2⟩ : lay₀) = q := by
                      rcases q with ⟨⟨i, r⟩, ⟨f, s⟩⟩; fin_cases f; simp [index₀]
                    simpa only [q] using (congrArg (Fintype.equivFin lay₀) hq).trans ((Fintype.equivFin lay₀).apply_symm_apply l) }
              let ticket₁ : Bank₁ ≃ Fin P₀.weight.count :=
                { toFun := fun a => Fintype.equivFin lay₁ ⟨⟨a.1, Fintype.equivFin (E₁.chargedGridIndex R₁ a.1 step₁) a.2.1⟩, 0, a.2.2⟩
                  invFun := fun l =>
                    let q := (Fintype.equivFin lay₁).symm l
                    ⟨q.1.1, index₁ q.1.1 q.1.2, q.2.2⟩
                  left_inv := fun ⟨i, p, s⟩ => by simp [index₁]
                  right_inv := fun l => by
                    let q := (Fintype.equivFin lay₁).symm l
                    have hq : (⟨⟨q.1.1, Fintype.equivFin (E₁.chargedGridIndex R₁ q.1.1 step₁) (index₁ q.1.1 q.1.2)⟩, 0, q.2.2⟩ : lay₁) = q := by
                      rcases q with ⟨⟨i, r⟩, ⟨f, s⟩⟩; fin_cases f; simp [index₁]
                    simpa only [q] using (congrArg (Fintype.equivFin lay₁) hq).trans ((Fintype.equivFin lay₁).apply_symm_apply l) }
              ∀ (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
                (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
                (hSrc₁ : ∀ k, (src₁ k).source = own₁ (room₁ k).val),
                let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
                let phase := twoPartitionPhaseRegister src₀ phase₁ other
                let waves := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
                let installed := site.withMaterialPhases phase waves
                ∀ (cover₀ : MixedPrimaryCover installed U₀) (cover₁ : MixedPrimaryCover installed P₀),
                  E₀.ChargedBufferedLayout R₀ cover₀ src₀ (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ →
                  E₁.ChargedBufferedLayout R₁ cover₁ src₁ (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ →
                  (∀ a, cover₀.body a ⊆ Metric.closedBall (src₀ a).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)))) →
                  (∀ k, cover₁.body k ⊆ Metric.closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)))) →
                  (∀ a, (src₀ a).center = centers (.inl (ticket₀.symm a)) ∧ ‖(src₀ a).frequency‖ ≤ value) →
                  (∀ k, (src₁ k).center = centers (.inr (ticket₁.symm k)) ∧ ‖(src₁ k).frequency‖ ≤ value) →
                  ∀ (origins : L → E n) (o : L) (idx : Fin n → ℤ),
                    (physicalGridSourceBody atlas c s origins d₀ o idx).Nonempty →
                    2 * materialGridRadius n d₀ ≤ atlas.radius →
                    let pal₀ := fourierCellPrimaryPalette installed U₀ cover₀ o (twoPartitionEnlargedWindow site origins d₀ o idx R_hit)
                    let pal₁ := fourierCellPrimaryPalette installed P₀ cover₁ o (twoPartitionEnlargedWindow site origins d₀ o idx R_hit)
                    let center := nativeGridCenter (origins o) d₀ idx
                    ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
                      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
                      let Δ := state.amplitude ^ par.detLoss / (Cdet : ℝ)
                      Nonempty (MaterialGridCarrierSource installed j₀ dual basis rates budget J o m center
                        (materialGridRadius n d₀) (blockExponent stage + 2 * par.β) Δ) ∧
                      (m.support ⊆ pal₀ →
                        Nonempty (MaterialGridCarrierSource installed j₀ dual basis rates budget J o m center
                          (materialGridRadius n d₀) (blockExponent stage) Δ)) := by
  classical
  intro T Btrans C_hit
  have hC_hit : 0 ≤ C_hit := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨A, hA, P₀, hP, carrierFromPaid⟩ := twoPartition_grid_carrier_from_paid_rows
    j₀ met dual basis atlas windows J 4 qFrame stage orderPos par Cdet α₀ L₀ Rrow Krow (value + 1) (by linarith only [hVal])
  let capDet : ℝ := 4 * (value * Btrans) + 1
  obtain ⟨chartFee, hChartFee, rowFee, hRowFee, detTransfer⟩ :=
    twoPartition_grid_det_from_first_center (h := qFrame) j₀ met dual basis atlas windows capDet
  let cmp := original_charged_chart_displacement_near atlas windows
  let δc := cmp.choose
  have hδc : 0 < δc := cmp.choose_spec.1
  let Ac := cmp.choose_spec.2.choose
  have hAc : 1 ≤ Ac := cmp.choose_spec.2.choose_spec.1
  have hAcNN : 0 ≤ Ac := zero_le_one.trans hAc
  have hCmp : ChargedAtlasComparisonNear atlas windows δc Ac := cmp.choose_spec.2.choose_spec.2
  have hBtrans : 1 ≤ Btrans := (twoPartitionTransitionPrice_spec atlas windows).1
  have hBtransNN : 0 ≤ Btrans := zero_le_one.trans hBtrans
  let cost := fun j : ℕ => ∑ l : Fin qFrame, materialTensorPullbackPrice j A * (‖physicalNormalColumnRead j₀ l‖ * Rrow)
  let rates := measuredGridInverseRates α₀ L₀ (cost J) (1 + P₀ * Krow) (((J.factorial : ℝ) * A ^ J) * 2) (value + 1) T J
  let budget := measuredGridKernelCosts (cost 1) (value + 1) T 4
  let frac : ℝ := (budget.spectralFraction j₀ dual basis rates : ℝ)
  have hFracPos : 0 < frac := (budget.spectralFraction j₀ dual basis rates).property
  let driftFee : ℝ := Krow * Rrow + 4 * (freqFee * Btrans + value * Btrans ^ 3) + 1
  have hDriftNN : 0 ≤ driftFee := by dsimp only [driftFee]; positivity
  let tol : ℝ := min 1 (min (1 / (Cdet : ℝ)) (frac / (Cdet : ℝ)))
  have hTolPos : 0 < tol := lt_min one_pos (lt_min (div_pos one_pos Cdet.property) (div_pos hFracPos Cdet.property))
  let spanVal : ℝ := twoPartitionEnlargedSpan n Ac C_hit
  have hSpanValNN : 0 ≤ spanVal := by dsimp only [spanVal, twoPartitionEnlargedSpan]; positivity
  have hSpanEntry := exists_enlarged_lattice_reference_entry_with_span par Ac δc driftFee tol C_hit
    hAc hδc hDriftNN hTolPos hC_hit
  let eSpan := hSpanEntry.choose
  have hESpanPos : 0 < eSpan := hSpanEntry.choose_spec.1
  have hESpanOne : eSpan ≤ 1 := hSpanEntry.choose_spec.2.1
  have hTransferEntry := exists_registered_cluster_transfer_entry par spanVal driftFee tol 1 hSpanValNN hDriftNN hTolPos one_pos
  let eTrans := hTransferEntry.choose
  have hETransPos : 0 < eTrans := hTransferEntry.choose_spec.1
  let eRow := originalChargedGridRowCap par Cdet
  have hERowPos : 0 < eRow := (originalChargedGridRowCap_spec par Cdet).1
  let gain : ℝ := rowFee * (chartFee * (2 / (Cdet : ℝ)) + 2 / (Cdet : ℝ))
  have hGainPos : 0 < gain := by
    have h1 : 0 < chartFee := zero_lt_one.trans_le hChartFee
    have h2 : 0 < rowFee := zero_lt_one.trans_le hRowFee
    have h3 : 0 < (Cdet : ℝ) := Cdet.property
    dsimp only [gain]; positivity
  refine ⟨A, hA, P₀, hP, gain, hGainPos, min (min eSpan eRow) eTrans,
    lt_min (lt_min hESpanPos hERowPos) hETransPos,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hESpanOne, ?_⟩
  intro c s small blocks g₁ F regular μ low hμ one state source std exp hAmp ph wv site
    own₀ own₁ R₀ E₀ trace₀ R₁ E₁ trace₁ order₀ p₀ degree₀ slots₀ C₀
    order₁ p₁ degree₁ slots₁ C₁ step₀ step₁
    w₀ w₁ width₀ hwLe bumps₀ wide₀ bumps₁ coarseWin₁
    rate₀ rate₁ early₀ early₁ joint₀ joint₁
    rowBd₀ rowBd₁ carried arity₀ shape₀ arity₁ shape₁
    Sites₀ Sites₁ Bank₀ Bank₁ Node centers owner anchorM roomOf traceOf ticketOf arityOf shapeOf
    ref reading idv coord chartRead rf fine waveB cmpA halo R_hit zone
    packets₀ packets₁ draw hAvoid other later d₀ d₁ index₀ index₁ atoms₀ atoms₁ prim₀ prim₁ U₀ P₀
    lay₀ lay₁ room₀ room₁ ticket₀ ticket₁ src₀ src₁ hSrc₁ phase₁ phase waves installed
    cover₀ cover₁ layout₀ layout₁ smallBody₀ smallBody₁ srcInfo₀ srcInfo₁
    origins o idx occupied seen pal₀ pal₁ center m hSupp hMass hTwo Δ
  have hAmpSpan : state.amplitude ≤ eSpan := (hAmp.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hAmpRow : state.amplitude ≤ eRow := (hAmp.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hAmpTrans : state.amplitude ≤ eTrans := hAmp.trans (min_le_right _ _)
  have hRhitNN : 0 ≤ R_hit := mul_nonneg hC_hit (Real.rpow_nonneg state.positive.le _)
  have hHaloNN : 0 ≤ halo := mul_nonneg hSpanValNN (Real.rpow_nonneg state.positive.le _)
  have hHaloRatioNN : 0 ≤ halo / (w₀ : ℝ) := div_nonneg hHaloNN w₀.property.le
  have hVis := twoPartition_visible_radial_cell_words_of_covers R₀ E₀ R₁ E₁
    order₀ p₀ degree₀ slots₀ C₀ order₁ p₁ degree₁ slots₁ C₁
    par step₀ step₁ w₀ w₁ width₀ hwLe bumps₀ wide₀ bumps₁ coarseWin₁
    small arity₀ shape₀ arity₁ shape₁ Ac δc driftFee tol C_cell_0 C_cell_1
    hAc hδc hDriftNN hTolPos hC0 hC1 hCmp carried hAmpSpan
  have hWords := hVis.2.2 packets₀ packets₁ other later src₀ src₁ hSrc₁
    cover₀ cover₁ layout₀ layout₁ smallBody₀ smallBody₁ (fun u => (srcInfo₀ u).1) (fun k => (srcInfo₁ k).1)
  obtain ⟨mNode, hMapEq, hNodeMem, hHitNode, hZoneNode, hReg⟩ :=
    hWords origins o idx occupied seen m hSupp hMass
  obtain ⟨sg, ℓ, hTested, hWordEq, _⟩ := hReg hTwo
  have hDetAvoid := hAvoid sg ℓ hTested
  rw [hWordEq] at hDetAvoid
  obtain ⟨a, haNode, visibleA, hDetStrict⟩ := hDetAvoid
  let encode : Node → (ℕ ⊕ ℕ) := Sum.elim (fun a => .inl (ticket₀ a).val) (fun k => .inr (ticket₁ k).val)
  let anchor : Fin U₀.weight.count ⊕ Fin P₀.weight.count := match a with
    | .inl a₀ => .inl (ticket₀ a₀)
    | .inr a₁ => .inr (ticket₁ a₁)
  have hHitAnchor : match anchor with
      | .inl u => ∃ z ∈ twoPartitionEnlargedWindow site origins d₀ o idx R_hit,
          (site.chart o).symm z ∈ (site.chart (cover₀.source u)).symm '' cover₀.body u
      | .inr k => ∃ z ∈ twoPartitionEnlargedWindow site origins d₀ o idx R_hit,
          (site.chart o).symm z ∈ (site.chart (cover₁.source k)).symm '' cover₁.body k := by
    cases a with
    | inl a₀ => exact hHitNode (.inl a₀) haNode
    | inr a₁ => exact hHitNode (.inr a₁) haNode
  have hPaidSpan := hSpanEntry.choose_spec.2.2 state.amplitude state.positive hAmpSpan (s : ℝ) s.property.le small
  have hBase := hPaidSpan (blockExponent stage) (blockExponent stage) (Or.inl rfl) (Or.inl rfl)
  have hCollar : (s : ℝ) * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) ≤ δc := hBase.2.2.1
  have hMesh : Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) ≤ 4 * (w₀ : ℝ) := by rw [width₀]; exact hBase.2.2.2.1
  have hBoundGeom₀ (u : Fin U₀.weight.count) :
      ‖(E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀ u).2.2‖ ≤ value := by
    rw [← (layout₀.1 u).2.2.2.1]; exact (srcInfo₀ u).2
  have hBoundGeom₁ (k : Fin P₀.weight.count) :
      ‖(E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁ k).2.2‖ ≤ value := by
    rw [← (layout₁.1 k).2.2.2.1]; exact (srcInfo₁ k).2
  have hΔReserve : state.amplitude ^ par.detLoss ≤ (Cdet : ℝ) * Δ := by
    dsimp only [Δ]; rw [mul_div_cancel₀ _ Cdet.property.ne']
  have hRowAnchor : PurchasedNormalRowBounds
      (match anchor with
        | .inl u => (R₀ (room₀ u).val).normal
        | .inr k => (R₁ (room₁ k).val).normal)
      met J
      (match anchor with
        | .inl u => (R₀ (room₀ u).val).packet.window
        | .inr k => (R₁ (room₁ k).val).packet.window)
      w₀ Rrow Krow := by
    cases a with
    | inl a₀ => exact rowBd₀ (room₀ (ticket₀ a₀))
    | inr a₁ => exact rowBd₁ (room₁ (ticket₁ a₁))
  let ownIdx : L := match anchor with
    | .inl u => own₀ (room₀ u).val
    | .inr k => own₁ (room₁ k).val
  have hOwnEq : ownIdx = owner a := by
    cases a with
    | inl a₀ =>
      have hr : room₀ (ticket₀ a₀) = a₀.1 := by simp [room₀, ticket₀, lay₀]
      simp only [ownIdx, anchor, owner, Sum.elim_inl, hr]
    | inr a₁ =>
      have hr : room₁ (ticket₁ a₁) = a₁.1 := by simp [room₁, ticket₁, lay₁]
      simp only [ownIdx, anchor, owner, Sum.elim_inr, hr]
  let N_anc : NormalMeanChart S qFrame site.G (site.chart ownIdx) site.slope := match anchor with
    | .inl u => (R₀ (room₀ u).val).normal
    | .inr k => (R₁ (room₁ k).val).normal
  let obs := site.chart o
  let back : E n → E n := (site.chart ownIdx : M → E n) ∘ (obs.symm : E n → M)
  let frame := N_anc.frame ∘ back
  let ident := fun _ : E n => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
  let row := physicalMaterialShapeRow j₀ site.slope (site.G ∘ (obs.symm : E n → M)) frame ident center
  let ξ := twoPartitionObservedFrequency site.chart
    (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀)
    (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) other obs center
  have hSuppBound : ∀ l ∈ m.support, match l with | .inl j => j < U₀.weight.count | .inr k => k < P₀.weight.count := by
    intro l hl
    rcases Finset.mem_union.mp (hSupp hl) with hl₀ | hl₁
    · obtain ⟨u, _, eqn⟩ := Finset.mem_image.mp hl₀
      rw [cover_primary_eq_inl cover₀ (fun _ => rfl) u] at eqn
      subst l; exact u.isLt
    · obtain ⟨k, _, eqn⟩ := Finset.mem_image.mp hl₁
      rw [cover_primary_eq_inr cover₁ (fun _ => rfl) k] at eqn
      subst l; exact k.isLt
  have hJetsAll := twoPartition_closed_ball_phase_jets R₀ E₀ R₁ E₁ src₀
    (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ src₁
    (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁
    w₀ w₁ hwLe bumps₀ wide₀ bumps₁ coarseWin₁ hSrc₁ other waves cover₀ layout₀ (fun _ => rfl)
    cover₁ layout₁ (fun _ => rfl) δc Ac hAc hCmp carried origins d₀ o idx R_hit hCollar hMesh occupied seen
    J value hBoundGeom₀ hBoundGeom₁ m hSupp
  have hNomNormOf (xVal : ℝ) (hFastX : ∀ l ∈ m.support, state.amplitude ^ xVal ≤ waves l) :
      ‖∑ l ∈ m.support, ((m l : ℝ) * (state.amplitude ^ xVal / waves l)) • ξ l‖ ≤ (4 : ℝ) * (value * T) := by
    have hCtrIn : center ∈ Metric.closedBall center (materialGridRadius n d₀) :=
      Metric.mem_closedBall_self (materialGridRadius_pos n d₀).le
    have hTnn : 0 ≤ T := zero_le_one.trans (atlas.integerPacketTransitionCost_spec windows.window windows.closed windows.inside J).1
    have hPosW : 0 < state.amplitude ^ xVal := Real.rpow_pos_of_pos state.positive _
    apply (norm_sum_le _ _).trans
    calc
      ∑ l ∈ m.support, ‖((m l : ℝ) * (state.amplitude ^ xVal / waves l)) • ξ l‖
          ≤ ∑ l ∈ m.support, |(m l : ℝ)| * (value * T) := by
        apply Finset.sum_le_sum
        intro l hl
        have hfl := hFastX l hl
        have hpos := hPosW.trans_le hfl
        have hrat := (div_le_one hpos).mpr hfl
        have hξl : ‖ξ l‖ ≤ value * T := by
          rw [← ((hJetsAll l hl).2 center hCtrIn).1]
          have hb := ((hJetsAll l hl).2 center hCtrIn).2 1 le_rfl (by omega)
          simpa only [norm_iteratedFDeriv_one, pow_one] using hb
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hPosW.le hpos.le)]
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hrat) hξl (norm_nonneg _) (abs_nonneg _)
      _ = (∑ l ∈ m.support, |(m l : ℝ)|) * (value * T) := (Finset.sum_mul ..).symm
      _ ≤ (4 : ℝ) * (value * T) := mul_le_mul_of_nonneg_right hMass (mul_nonneg hVal hTnn)
  have hSeenCenter : center ∈ site.obs o :=
    physicalGrid_closedBall_observed site origins d₀ o idx occupied seen
      (Metric.mem_closedBall_self (materialGridRadius_pos n d₀).le)
  have hTgtCenter : center ∈ obs.target :=
    nativeOuterCutoff_support_in_chart (atlas.supportCutoff o) _ _ hSeenCenter
  have hRowInfo : obs.symm center ∈ site.window ownIdx ∧
      back center ∈ Metric.closedBall (match anchor with | .inl u => (R₀ (room₀ u).val).center | .inr k => (R₁ (room₁ k).val).center) (8 * (w₀ : ℝ)) ∧
      (match anchor with | .inl u => (R₀ (room₀ u).val).center | .inr k => (R₁ (room₁ k).val).center) ∈
        Metric.closedBall (match anchor with | .inl u => (R₀ (room₀ u).val).center | .inr k => (R₁ (room₁ k).val).center) (8 * (w₀ : ℝ)) ∧
      centers a ∈ Metric.closedBall (match anchor with | .inl u => (R₀ (room₀ u).val).center | .inr k => (R₁ (room₁ k).val).center) (8 * (w₀ : ℝ)) ∧
      Metric.closedBall (match anchor with | .inl u => (R₀ (room₀ u).val).center | .inr k => (R₁ (room₁ k).val).center) (8 * (w₀ : ℝ)) ⊆
        (match anchor with | .inl u => (R₀ (room₀ u).val).packet.window | .inr k => (R₁ (room₁ k).val).packet.window) ∧
      dist (back center) (centers a) ≤ Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) +
        (match a with | .inl _ => Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β))
          | .inr _ => Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β))) := by
    have hCtrIn := Metric.mem_closedBall_self (materialGridRadius_pos n d₀).le
    have hLegNN : 0 ≤ Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) :=
      mul_nonneg hAcNN (add_nonneg (mul_nonneg (by positivity) d₀.property.le) hRhitNN)
    cases a with
    | inl a₀ =>
      have hce : (src₀ (ticket₀ a₀)).center = centers (.inl a₀) := by
        simpa only [Equiv.symm_apply_apply] using (srcInfo₀ (ticket₀ a₀)).1
      have hLat := twoPartition_left_enlarged_lattice_letter_at R₀ E₀ phase waves
        cover₀ src₀ (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ layout₀
        w₀ bumps₀ wide₀ δc Ac hAc hCmp carried origins d₀ o idx R_hit hCollar hMesh
        (ticket₀ a₀) hHitAnchor occupied seen center hCtrIn
        (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)))
        (smallBody₀ (ticket₀ a₀))
        (by rw [(layout₀.1 (ticket₀ a₀)).2.2.1]; exact E₀.charged_grid_phase_center_mem R₀ order₀ step₀ (d₀ : ℝ) atoms₀ (ticket₀ a₀))
      have hRoomBall : back center ∈ Metric.closedBall (R₀ (room₀ (ticket₀ a₀)).val).center (8 * (w₀ : ℝ)) := by
        apply Metric.mem_closedBall.mpr
        have h1 := hLat.toRoom
        linarith only [h1, hMesh]
      have hCtr8 : centers (.inl a₀) ∈ Metric.closedBall (R₀ (room₀ (ticket₀ a₀)).val).center (8 * (w₀ : ℝ)) := by
        have hDistCtr : dist (back center) (centers (.inl a₀)) ≤ Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) +
            Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)) := by
          simpa only [hce] using hLat.toLattice
        have h1 := hLat.toRoom
        have htri := dist_triangle (centers (.inl a₀)) (back center) (R₀ (room₀ (ticket₀ a₀)).val).center
        rw [dist_comm (centers (.inl a₀)) (back center)] at htri
        have hCutNN : 0 ≤ Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)) := by positivity
        have hSpanLe : Ac * (Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) + Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β))) +
            Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) + Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)) ≤ (w₀ : ℝ) :=
          hBase.2.1.trans (by rw [width₀]; exact hBase.1)
        apply Metric.mem_closedBall.mpr
        nlinarith only [htri, h1, hDistCtr, hSpanLe, hAc, hLegNN, hCutNN]
      refine ⟨hLat.ownerWindow, hRoomBall, Metric.mem_closedBall_self (by positivity), hCtr8,
        fun q hq => (R₀ (room₀ (ticket₀ a₀)).val).subset ((E₀.buffer (room₀ (ticket₀ a₀)).val).2
          (Metric.closedBall_subset_closedBall (wide₀ _) hq)).1,
        by simpa only [hce] using hLat.toLattice⟩
    | inr a₁ =>
      have hce : (src₁ (ticket₁ a₁)).center = centers (.inr a₁) := by
        simpa only [Equiv.symm_apply_apply] using (srcInfo₁ (ticket₁ a₁)).1
      have hLat := twoPartition_right_lattice_letter_at R₁ E₁ phase waves
        cover₁ src₁ (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ layout₁
        w₀ w₁ hwLe bumps₁ coarseWin₁ δc Ac hAc hCmp carried origins d₀ o idx R_hit hCollar hMesh
        (ticket₁ a₁) hHitAnchor occupied seen center hCtrIn
        (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)))
        (smallBody₁ (ticket₁ a₁))
        (by rw [(layout₁.1 (ticket₁ a₁)).2.2.1]; exact E₁.charged_grid_phase_center_mem R₁ order₁ step₁ (d₁ : ℝ) atoms₁ (ticket₁ a₁))
      have hRoomBall : back center ∈ Metric.closedBall (R₁ (room₁ (ticket₁ a₁)).val).center (8 * (w₀ : ℝ)) := by
        apply Metric.mem_closedBall.mpr
        have h1 := hLat.toRoom
        linarith only [h1, hMesh]
      have hBase1 := hPaidSpan (blockExponent stage + 2 * par.β) (blockExponent stage + 2 * par.β)
        (Or.inr rfl) (Or.inr rfl)
      have hCtr8 : centers (.inr a₁) ∈ Metric.closedBall (R₁ (room₁ (ticket₁ a₁)).val).center (8 * (w₀ : ℝ)) := by
        have hDistCtr : dist (back center) (centers (.inr a₁)) ≤ Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) +
            Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)) := by
          simpa only [hce] using hLat.toLattice
        have h1 := hLat.toRoom
        have htri := dist_triangle (centers (.inr a₁)) (back center) (R₁ (room₁ (ticket₁ a₁)).val).center
        rw [dist_comm (centers (.inr a₁)) (back center)] at htri
        have hCutNN : 0 ≤ Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)) := by positivity
        have hSpanLe : Ac * (Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) + Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β))) +
            Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit) + Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)) ≤ (w₀ : ℝ) :=
          hBase1.2.1.trans (by rw [width₀]; exact hBase1.1)
        apply Metric.mem_closedBall.mpr
        nlinarith only [htri, h1, hDistCtr, hSpanLe, hAc, hLegNN, hCutNN]
      refine ⟨hLat.ownerWindow, hRoomBall, Metric.mem_closedBall_self (by positivity), hCtr8,
        (coarseWin₁ (room₁ (ticket₁ a₁))).1,
        by simpa only [hce] using hLat.toLattice⟩
  have hNStress : N_anc.stress = j₀ := by
    cases a with
    | inl a₀ => exact (R₀ (room₀ (ticket₀ a₀)).val).tensor_eq
    | inr a₁ => exact (R₁ (room₁ (ticket₁ a₁)).val).tensor_eq
  have hWinDom : (match anchor with | .inl u => (R₀ (room₀ u).val).packet.window | .inr k => (R₁ (room₁ k).val).packet.window) ⊆
      N_anc.domain := by
    cases a with
    | inl a₀ => exact (R₀ (room₀ (ticket₀ a₀)).val).packet.inDomain
    | inr a₁ => exact (R₁ (room₁ (ticket₁ a₁)).val).packet.inDomain
  have hRegG : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun u : E (criticalDim n) => (site.scale : ℝ)⁻¹ • u) from
      contDiff_id.const_smul _).contMDiff.comp site.smooth
  have hRowOnto : Function.Surjective row := by
    obtain ⟨_, _, hMeas⟩ := measured_row_in_observer_chart (M := M) j₀ Btrans
    exact (hMeas site.G hRegG obs (site.chart ownIdx)
      (nativeChart_mem_maximalAtlas (atlas.smoothChart o) (c o) s)
      (nativeChart_mem_maximalAtlas (atlas.smoothChart ownIdx) (c ownIdx) s)
      site.slope N_anc hNStress center hTgtCenter (site.inside ownIdx hRowInfo.1)
      (hWinDom (hRowInfo.2.2.2.2.1 hRowInfo.2.1))).2.2.1
  have hDimKer : Module.finrank ℝ row.ker = n := by
    have hOldDim : Module.finrank ℝ (N_anc.row (centers a)).ker = n := by
      cases a with
      | inl a₀ =>
        have hWinA : centers (.inl a₀) ∈ (R₀ (room₀ (ticket₀ a₀)).val).packet.window :=
          hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1
        exact ((R₀ (room₀ (ticket₀ a₀)).val).packet.menu (centers (.inl a₀)) hWinA).coordinates.toLinearEquiv.finrank_eq.trans
          finrank_euclideanSpace_fin
      | inr a₁ =>
        have hWinA : centers (.inr a₁) ∈ (R₁ (room₁ (ticket₁ a₁)).val).packet.window :=
          hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1
        exact ((R₁ (room₁ (ticket₁ a₁)).val).packet.menu (centers (.inr a₁)) hWinA).coordinates.toLinearEquiv.finrank_eq.trans
          finrank_euclideanSpace_fin
    have hNOnto := N_anc.onto (centers a) (hWinDom (hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1))
    have hR1 := row.toLinearMap.finrank_range_add_finrank_ker
    have hR2 := (N_anc.row (centers a)).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hRowOnto, finrank_top] at hR1
    rw [LinearMap.range_eq_top.mpr hNOnto, finrank_top] at hR2
    omega
  let gridBasis : row.ker ≃ₗᵢ[ℝ] E n :=
    ((stdOrthonormalBasis ℝ row.ker).reindex (finCongr hDimKer)).repr
  let cutA : ℝ := match a with
    | .inl _ => Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β))
    | .inr _ => Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β))
  have hPairDrift (k : Node) (hk : k ∈ mNode.support) :
      ‖(ξ (encode k)) - (rf a k (draw k)).comp (fderiv ℝ back center)‖ ≤
        (freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ)) ∧
      ‖rf a k (draw k)‖ ≤ value * Btrans + (freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ)) := by
    have hInZone : k ∈ zone a := hZoneNode a haNode k hk
    have hVisAK : ref a k ∈ (roomOf k).packet.window := (Finset.mem_filter.mp hInZone).2.2.1
    have hDistRef : dist (centers k) (ref a k) ≤ halo := (Finset.mem_filter.mp hInZone).2.2.2
    have hSrcAK : (site.chart (owner a)).symm (centers a) ∈ (site.chart (owner k)).source :=
      (Finset.mem_filter.mp hInZone).2.1
    have hCtrIn := Metric.mem_closedBall_self (materialGridRadius_pos n d₀).le
    let leg := Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit)
    have hLegNN : 0 ≤ leg := mul_nonneg hAcNN (add_nonneg (mul_nonneg (by positivity) d₀.property.le) hRhitNN)
    let cutK : ℝ := match k with
      | .inl _ => Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β))
      | .inr _ => Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β))
    let rcOf : Node → E n := Sum.elim (fun u => (R₀ u.1.val).center) (fun u => (R₁ u.1.val).center)
    have hLatOf (u : Node) (hu : u ∈ mNode.support) :
        ChargedLatticeLetterAt site (owner u) (rcOf u) (centers u) (w₀ : ℝ) leg
          (match u with | .inl _ => Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β))
            | .inr _ => Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)))
          (obs.symm center) ∧
        centers u ∈ Metric.closedBall (rcOf u) (8 * (w₀ : ℝ)) ∧
        ((site.chart (owner u)).symm '' Metric.closedBall (rcOf u) (8 * (w₀ : ℝ)) ⊆ site.window (owner u) ∧
          Metric.closedBall (rcOf u) (8 * (w₀ : ℝ)) ⊆ (site.chart (owner u)).target) := by
      cases u with
      | inl u₀ =>
        have hr : room₀ (ticket₀ u₀) = u₀.1 := by simp [room₀, ticket₀, lay₀]
        have hce : (src₀ (ticket₀ u₀)).center = centers (.inl u₀) := by
          simpa only [Equiv.symm_apply_apply] using (srcInfo₀ (ticket₀ u₀)).1
        have hLat := twoPartition_left_enlarged_lattice_letter_at R₀ E₀ phase waves
          cover₀ src₀ (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ layout₀
          w₀ bumps₀ wide₀ δc Ac hAc hCmp carried origins d₀ o idx R_hit hCollar hMesh
          (ticket₀ u₀) (hHitNode (.inl u₀) hu) occupied seen center hCtrIn
          (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)))
          (smallBody₀ (ticket₀ u₀))
          (by rw [(layout₀.1 (ticket₀ u₀)).2.2.1]; exact E₀.charged_grid_phase_center_mem R₀ order₀ step₀ (d₀ : ℝ) atoms₀ (ticket₀ u₀))
        have hLat' : ChargedLatticeLetterAt site (owner (.inl u₀)) (rcOf (.inl u₀)) (centers (.inl u₀)) (w₀ : ℝ) leg
            (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β))) (obs.symm center) := by
          simpa only [hr, hce, owner, rcOf, Sum.elim_inl, leg] using hLat
        have hSpanLe : Ac * (leg + Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β))) +
            leg + Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)) ≤ (w₀ : ℝ) :=
          hBase.2.1.trans (by rw [width₀]; exact hBase.1)
        have hCtr8 : centers (.inl u₀) ∈ Metric.closedBall (rcOf (.inl u₀)) (8 * (w₀ : ℝ)) := by
          have htri := dist_triangle (centers (.inl u₀)) ((site.chart (owner (.inl u₀))) (obs.symm center)) (rcOf (.inl u₀))
          rw [dist_comm (centers (.inl u₀))] at htri
          have h1 := hLat'.toRoom; have h2 := hLat'.toLattice
          have hCutNN : 0 ≤ Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β)) := by positivity
          apply Metric.mem_closedBall.mpr
          nlinarith only [htri, h1, h2, hSpanLe, hAc, hLegNN, hCutNN]
        have hWin8 : (site.chart (owner (.inl u₀))).symm '' Metric.closedBall (rcOf (.inl u₀)) (8 * (w₀ : ℝ)) ⊆
            site.window (owner (.inl u₀)) := by
          rintro _ ⟨q, hq, rfl⟩
          have hK := Metric.closedBall_subset_closedBall (wide₀ u₀.1) hq
          exact (interior_subset ((R₀ u₀.1.val).source (subset_closure ((E₀.buffer u₀.1.val).2 hK).1))).2
        have hTgt8 : Metric.closedBall (rcOf (.inl u₀)) (8 * (w₀ : ℝ)) ⊆ (site.chart (owner (.inl u₀))).target :=
          fun q hq => ((E₀.buffer u₀.1.val).2 (Metric.closedBall_subset_closedBall (wide₀ u₀.1) hq)).2
        exact ⟨hLat', hCtr8, hWin8, hTgt8⟩
      | inr u₁ =>
        have hr : room₁ (ticket₁ u₁) = u₁.1 := by simp [room₁, ticket₁, lay₁]
        have hce : (src₁ (ticket₁ u₁)).center = centers (.inr u₁) := by
          simpa only [Equiv.symm_apply_apply] using (srcInfo₁ (ticket₁ u₁)).1
        have hLat := twoPartition_right_lattice_letter_at R₁ E₁ phase waves
          cover₁ src₁ (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ layout₁
          w₀ w₁ hwLe bumps₁ coarseWin₁ δc Ac hAc hCmp carried origins d₀ o idx R_hit hCollar hMesh
          (ticket₁ u₁) (hHitNode (.inr u₁) hu) occupied seen center hCtrIn
          (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)))
          (smallBody₁ (ticket₁ u₁))
          (by rw [(layout₁.1 (ticket₁ u₁)).2.2.1]; exact E₁.charged_grid_phase_center_mem R₁ order₁ step₁ (d₁ : ℝ) atoms₁ (ticket₁ u₁))
        have hLat' : ChargedLatticeLetterAt site (owner (.inr u₁)) (rcOf (.inr u₁)) (centers (.inr u₁)) (w₀ : ℝ) leg
            (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β))) (obs.symm center) := by
          simpa only [hr, hce, owner, rcOf, Sum.elim_inr, leg] using hLat
        have hBase1 := hPaidSpan (blockExponent stage + 2 * par.β) (blockExponent stage + 2 * par.β) (Or.inr rfl) (Or.inr rfl)
        have hSpanLe : Ac * (leg + Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β))) +
            leg + Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)) ≤ (w₀ : ℝ) :=
          hBase1.2.1.trans (by rw [width₀]; exact hBase1.1)
        have hCtr8 : centers (.inr u₁) ∈ Metric.closedBall (rcOf (.inr u₁)) (8 * (w₀ : ℝ)) := by
          have htri := dist_triangle (centers (.inr u₁)) ((site.chart (owner (.inr u₁))) (obs.symm center)) (rcOf (.inr u₁))
          rw [dist_comm (centers (.inr u₁))] at htri
          have h1 := hLat'.toRoom; have h2 := hLat'.toLattice
          have hCutNN : 0 ≤ Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β)) := by positivity
          apply Metric.mem_closedBall.mpr
          nlinarith only [htri, h1, h2, hSpanLe, hAc, hLegNN, hCutNN]
        have hTgt8 : Metric.closedBall (rcOf (.inr u₁)) (8 * (w₀ : ℝ)) ⊆ (site.chart (owner (.inr u₁))).target :=
          ((coarseWin₁ u₁.1).1.trans (R₁ u₁.1.val).packet.inDomain).trans (R₁ u₁.1.val).normal.inside
        exact ⟨hLat', hCtr8, (coarseWin₁ u₁.1).2, hTgt8⟩
    obtain ⟨hLatA, hCtr8A, hWin8A⟩ := hLatOf a haNode
    obtain ⟨hLatK, _, hWin8K⟩ := hLatOf k hk
    have hGatesAK := hPaidSpan (if a.isRight then blockExponent stage + 2 * par.β else blockExponent stage)
      (if k.isRight then blockExponent stage + 2 * par.β else blockExponent stage)
      (by cases a <;> simp) (by cases k <;> simp)
    have hCollarA : (site.scale : ℝ) * (leg + cutA) ≤ δc := by
      cases a <;> simpa [cutA, leg, d₀, d₁, R_hit] using hGatesAK.2.2.2.2.1
    have hFitAK : Ac * (leg + cutA) + leg ≤ 4 * (w₀ : ℝ) := by
      cases a <;> simpa [cutA, leg, d₀, d₁, R_hit, width₀] using hGatesAK.2.2.2.2.2.1
    have hJac := twoPartition_reference_jacobians site o (owner a) (owner k) center hSeenCenter
      hLatA hLatK hCtr8A hWin8A hWin8K hMesh hAcNN hCmp hCollarA hFitAK
    have hWinA_ref : (site.chart (owner a)).symm (centers a) ∈ site.window (owner a) :=
      hWin8A.1 ⟨centers a, hCtr8A, rfl⟩
    have hWinK_ref : (site.chart (owner a)).symm (centers a) ∈ site.window (owner k) := by
      have hIn8K := (hLatA.common_reference hLatK hAcNN hCmp hCollarA hFitAK).2.1
      have hmem := hWin8K.1 ⟨(site.chart (owner k)) ((site.chart (owner a)).symm (centers a)), hIn8K, rfl⟩
      rwa [(site.chart (owner k)).left_inv hSrcAK] at hmem
    have hPull := twoPartitionCoordPullback_apply_and_symm_norm site (owner a) (owner k) (centers a)
      (hWin8A.2 hCtr8A) hSrcAK hWinA_ref hWinK_ref
    have hChartReadEq (η : StrongDual ℝ (E n)) :
        chartRead a k η = η.comp (fderiv ℝ (((site.chart (owner k) : M → E n) ∘ ((site.chart (owner a)).symm : E n → M))) (centers a)) := by
      by_cases hak : a = k
      · subst hak
        have hId : fderiv ℝ (((site.chart (owner a) : M → E n) ∘ ((site.chart (owner a)).symm : E n → M))) (centers a) =
            ContinuousLinearMap.id ℝ (E n) := by
          have hEv : ((site.chart (owner a) : M → E n) ∘ ((site.chart (owner a)).symm : E n → M)) =ᶠ[𝓝 (centers a)] id := by
            filter_upwards [(site.chart (owner a)).open_target.mem_nhds (hWin8A.2 hCtr8A)] with v hv
            exact (site.chart (owner a)).right_inv hv
          rw [hEv.fderiv_eq, fderiv_id]
        rw [hId, ContinuousLinearMap.comp_id]
        simp only [chartRead, if_pos rfl, idv, ContinuousLinearEquiv.refl_apply]
      · simp only [chartRead, if_neg hak, if_pos hPull.2]
        exact hPull.1 η
    have hRfEq : rf a k (draw k) =
        (twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) (draw k)).comp
          (fderiv ℝ (((site.chart (owner k) : M → E n) ∘ ((site.chart (owner a)).symm : E n → M))) (centers a)) := by
      simp only [rf, if_pos hVisAK]
      exact hChartReadEq _
    let Cdir := fderiv ℝ (((site.chart (owner k) : M → E n) ∘ (obs.symm : E n → M))) center
    let Zdir := (fderiv ℝ (((site.chart (owner k) : M → E n) ∘ ((site.chart (owner a)).symm : E n → M))) (centers a)).comp
      (fderiv ℝ (((site.chart (owner a) : M → E n) ∘ (obs.symm : E n → M))) center)
    have hCompRf : (rf a k (draw k)).comp (fderiv ℝ back center) =
        (twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) (draw k)).comp Zdir := by
      rw [hRfEq]
      have hBackEq : back = (site.chart (owner a) : M → E n) ∘ (obs.symm : E n → M) := by
        dsimp only [back]; rw [hOwnEq]
      rw [hBackEq]
      ext u; rfl
    have hRefBound : ‖(ξ (encode k)) - (rf a k (draw k)).comp (fderiv ℝ back center)‖ ≤
        (freqFee / (w₀ : ℝ) * dist (centers k) (ref a k)) * ‖Cdir‖ + value * ‖Cdir - Zdir‖ := by
      rw [hCompRf]
      cases k with
      | inl k₀ =>
        have hRefSpec := ((reading (.inl k₀)).reference (ref a (.inl k₀)) hVisAK).2.2.2
          (materialChartPart (site.chart (own₀ k₀.1.val)) (E₀.part k₀.1))
          (E₀.charts k₀.1).1 (E₀.charts k₀.1).2.1 (E₀.charts k₀.1).2.2.1
          order₀ (radialMomentCommonRead (R₀ k₀.1.val).packet.sheet (R₀ k₀.1.val).packet.arity (arity₀ k₀.1) (shape₀ k₀.1) (draw (.inl k₀)))
          (d₀ : ℝ) w₀ 1 le_rfl rate₀ value freqFee (early₀ k₀.1) (joint₀ k₀.1) (centers (.inl k₀))
          ((E₀.buffer k₀.1.val).2 ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₀ _).mp k₀.2.1.2.property)).1
          Cdir Zdir
        have hData₀ := chargedGridPhaseData_at_ticket R₀ E₀ order₀ degree₀ slots₀ step₀ (d₀ : ℝ) arity₀ shape₀ packets₀ k₀
        have hXiEq : ξ (encode (.inl k₀)) =
            (((E₀.gaussian R₀ order₀ k₀.1).menu k₀.2.1.1).mark
              (radialMomentCommonRead (R₀ k₀.1.val).packet.sheet (R₀ k₀.1.val).packet.arity (arity₀ k₀.1) (shape₀ k₀.1) (draw (.inl k₀)))
              ((d₀ : ℝ), centers (.inl k₀))).frequency.comp Cdir := by
          dsimp only [ξ, twoPartitionObservedFrequency, encode, Sum.elim_inl]
          rw [dif_pos (ticket₀ k₀).isLt]
          have hG : E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀ ⟨(ticket₀ k₀).val, (ticket₀ k₀).isLt⟩ =
              ⟨own₀ k₀.1.val, centers (.inl k₀),
                (((E₀.gaussian R₀ order₀ k₀.1).menu k₀.2.1.1).mark
                  (radialMomentCommonRead (R₀ k₀.1.val).packet.sheet (R₀ k₀.1.val).packet.arity (arity₀ k₀.1) (shape₀ k₀.1) (draw (.inl k₀)))
                  ((d₀ : ℝ), centers (.inl k₀))).frequency⟩ := hData₀
          rw [hG]; rfl
        simpa only [hXiEq, twoPartitionMomentFrequency, reading, traceOf, ticketOf, arityOf, shapeOf, roomOf] using hRefSpec
      | inr k₁ =>
        have hRefSpec := ((reading (.inr k₁)).reference (ref a (.inr k₁)) hVisAK).2.2.2
          (materialChartPart (site.chart (own₁ k₁.1.val)) (E₁.part k₁.1))
          (E₁.charts k₁.1).1 (E₁.charts k₁.1).2.1 (E₁.charts k₁.1).2.2.1
          order₁ (radialMomentCommonRead (R₁ k₁.1.val).packet.sheet (R₁ k₁.1.val).packet.arity (arity₁ k₁.1) (shape₁ k₁.1) (draw (.inr k₁)))
          (d₁ : ℝ) w₀ 1 le_rfl rate₁ value freqFee (early₁ k₁.1) (joint₁ k₁.1) (centers (.inr k₁))
          ((E₁.buffer k₁.1.val).2 ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₁ _).mp k₁.2.1.2.property)).1
          Cdir Zdir
        have hData₁ := chargedGridPhaseData_at_ticket R₁ E₁ order₁ degree₁ slots₁ step₁ (d₁ : ℝ) arity₁ shape₁ packets₁ k₁
        have hXiEq : ξ (encode (.inr k₁)) =
            (((E₁.gaussian R₁ order₁ k₁.1).menu k₁.2.1.1).mark
              (radialMomentCommonRead (R₁ k₁.1.val).packet.sheet (R₁ k₁.1.val).packet.arity (arity₁ k₁.1) (shape₁ k₁.1) (draw (.inr k₁)))
              ((d₁ : ℝ), centers (.inr k₁))).frequency.comp Cdir := by
          dsimp only [ξ, twoPartitionObservedFrequency, encode, Sum.elim_inr]
          rw [dif_pos (ticket₁ k₁).isLt]
          have hG : E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁ ⟨(ticket₁ k₁).val, (ticket₁ k₁).isLt⟩ =
              ⟨own₁ k₁.1.val, centers (.inr k₁),
                (((E₁.gaussian R₁ order₁ k₁.1).menu k₁.2.1.1).mark
                  (radialMomentCommonRead (R₁ k₁.1.val).packet.sheet (R₁ k₁.1.val).packet.arity (arity₁ k₁.1) (shape₁ k₁.1) (draw (.inr k₁)))
                  ((d₁ : ℝ), centers (.inr k₁))).frequency⟩ := hData₁
          rw [hG]; rfl
        simpa only [hXiEq, twoPartitionMomentFrequency, reading, traceOf, ticketOf, arityOf, shapeOf, roomOf] using hRefSpec
    have hLegCutLeHalo : leg + cutA ≤ halo := by
      have h1 : Ac * (leg + cutA) + leg + cutK ≤ halo := by
        cases a <;> cases k <;> simpa [cutA, cutK, leg, d₀, d₁, R_hit, halo, cmpA, Ac, cmp] using hGatesAK.2.1
      have hCutANN : 0 ≤ cutA := by cases a <;> dsimp only [cutA] <;> positivity
      have hCutKNN : 0 ≤ cutK := by cases k <;> dsimp only [cutK] <;> positivity
      nlinarith only [h1, hAc, hLegNN, hCutANN, hCutKNN]
    have hW0Le1 : (w₀ : ℝ) ≤ 1 := by
      rw [width₀]
      have p := Real.rpow_le_one state.positive.le state.small.le
        (show 0 ≤ blockExponent stage / 2 - blockExponent stage / 640 by linarith only [blockExponent_pos stage])
      linarith only [p]
    have hHaloLeRatio : halo ≤ halo / (w₀ : ℝ) :=
      (le_div_iff₀ w₀.property).mpr (mul_le_of_le_one_right hHaloNN hW0Le1)
    have hDrift : ‖(ξ (encode k)) - (rf a k (draw k)).comp (fderiv ℝ back center)‖ ≤
        (freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ)) := by
      have h1 : (freqFee / (w₀ : ℝ) * dist (centers k) (ref a k)) * ‖Cdir‖ ≤
          freqFee * Btrans * (halo / (w₀ : ℝ)) := by
        have hC : ‖Cdir‖ ≤ Btrans := hJac.2.1
        have hdist : freqFee / (w₀ : ℝ) * dist (centers k) (ref a k) ≤ freqFee * (halo / (w₀ : ℝ)) := by
          rw [mul_div_assoc', div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDistRef hFreqFee) w₀.property.le
        calc
          (freqFee / (w₀ : ℝ) * dist (centers k) (ref a k)) * ‖Cdir‖
              ≤ (freqFee * (halo / (w₀ : ℝ))) * Btrans :=
            mul_le_mul hdist hC (norm_nonneg _) (mul_nonneg hFreqFee hHaloRatioNN)
          _ = freqFee * Btrans * (halo / (w₀ : ℝ)) := by ring
      have h2 : value * ‖Cdir - Zdir‖ ≤ value * Btrans ^ 3 * (halo / (w₀ : ℝ)) := by
        have hCZ : ‖Cdir - Zdir‖ ≤ Btrans ^ 3 * (leg + cutA) := hJac.2.2.1
        calc
          value * ‖Cdir - Zdir‖ ≤ value * (Btrans ^ 3 * (leg + cutA)) :=
            mul_le_mul_of_nonneg_left hCZ hVal
          _ ≤ value * (Btrans ^ 3 * (halo / (w₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hLegCutLeHalo.trans hHaloLeRatio)
              (pow_nonneg hBtransNN 3)) hVal
          _ = value * Btrans ^ 3 * (halo / (w₀ : ℝ)) := by ring
      linarith only [hRefBound, h1, h2]
    have hCrossNorm : ‖fderiv ℝ (((site.chart (owner k) : M → E n) ∘ ((site.chart (owner a)).symm : E n → M))) (centers a)‖ ≤ Btrans := by
      have h1 := twoPartition_transition_bound site (owner k) (owner a) 1 le_rfl (by decide)
        (centers a) (hWin8A.2 hCtr8A) (Or.inr hWinK_ref) (Or.inr hWinA_ref)
      simpa only [norm_iteratedFDeriv_one, pow_one] using h1
    have hFreqAtNorm : ‖twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) (draw k)‖ ≤
        value + freqFee * (halo / (w₀ : ℝ)) := by
      have hRawDiff : ‖(match k with
            | .inl k₀ => (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀ (ticket₀ k₀)).2.2
            | .inr k₁ => (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁ (ticket₁ k₁)).2.2) -
          twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) (draw k)‖ ≤
          freqFee * (halo / (w₀ : ℝ)) := by
        cases k with
        | inl k₀ =>
          have hData₀ := chargedGridPhaseData_at_ticket R₀ E₀ order₀ degree₀ slots₀ step₀ (d₀ : ℝ) arity₀ shape₀ packets₀ k₀
          have hFreq₀ : (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀ (ticket₀ k₀)).2.2 =
              (((E₀.gaussian R₀ order₀ k₀.1).menu k₀.2.1.1).mark
                (radialMomentCommonRead (R₀ k₀.1.val).packet.sheet (R₀ k₀.1.val).packet.arity (arity₀ k₀.1) (shape₀ k₀.1) (draw (.inl k₀)))
                ((d₀ : ℝ), centers (.inl k₀))).frequency := congrArg (fun p => p.2.2) hData₀
          have hSpecId := ((reading (.inl k₀)).reference (ref a (.inl k₀)) hVisAK).2.2.2
            (materialChartPart (site.chart (own₀ k₀.1.val)) (E₀.part k₀.1))
            (E₀.charts k₀.1).1 (E₀.charts k₀.1).2.1 (E₀.charts k₀.1).2.2.1
            order₀ (radialMomentCommonRead (R₀ k₀.1.val).packet.sheet (R₀ k₀.1.val).packet.arity (arity₀ k₀.1) (shape₀ k₀.1) (draw (.inl k₀)))
            (d₀ : ℝ) w₀ 1 le_rfl rate₀ value freqFee (early₀ k₀.1) (joint₀ k₀.1) (centers (.inl k₀))
            ((E₀.buffer k₀.1.val).2 ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₀ _).mp k₀.2.1.2.property)).1
            (ContinuousLinearMap.id ℝ (E n)) (ContinuousLinearMap.id ℝ (E n))
          rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_id, sub_self, norm_zero, mul_zero, add_zero] at hSpecId
          have hid : ‖ContinuousLinearMap.id ℝ (E n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          have hle : freqFee / (w₀ : ℝ) * dist (centers (.inl k₀)) (ref a (.inl k₀)) * ‖ContinuousLinearMap.id ℝ (E n)‖ ≤
              freqFee * (halo / (w₀ : ℝ)) := by
            calc
              _ ≤ (freqFee / (w₀ : ℝ) * halo) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hDistRef (div_nonneg hFreqFee w₀.property.le)) hid
                  (norm_nonneg _) (mul_nonneg (div_nonneg hFreqFee w₀.property.le) hHaloNN)
              _ = freqFee * (halo / (w₀ : ℝ)) := by ring
          rw [hFreq₀]
          exact hSpecId.trans hle
        | inr k₁ =>
          have hData₁ := chargedGridPhaseData_at_ticket R₁ E₁ order₁ degree₁ slots₁ step₁ (d₁ : ℝ) arity₁ shape₁ packets₁ k₁
          have hFreq₁ : (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁ (ticket₁ k₁)).2.2 =
              (((E₁.gaussian R₁ order₁ k₁.1).menu k₁.2.1.1).mark
                (radialMomentCommonRead (R₁ k₁.1.val).packet.sheet (R₁ k₁.1.val).packet.arity (arity₁ k₁.1) (shape₁ k₁.1) (draw (.inr k₁)))
                ((d₁ : ℝ), centers (.inr k₁))).frequency := congrArg (fun p => p.2.2) hData₁
          have hSpecId := ((reading (.inr k₁)).reference (ref a (.inr k₁)) hVisAK).2.2.2
            (materialChartPart (site.chart (own₁ k₁.1.val)) (E₁.part k₁.1))
            (E₁.charts k₁.1).1 (E₁.charts k₁.1).2.1 (E₁.charts k₁.1).2.2.1
            order₁ (radialMomentCommonRead (R₁ k₁.1.val).packet.sheet (R₁ k₁.1.val).packet.arity (arity₁ k₁.1) (shape₁ k₁.1) (draw (.inr k₁)))
            (d₁ : ℝ) w₀ 1 le_rfl rate₁ value freqFee (early₁ k₁.1) (joint₁ k₁.1) (centers (.inr k₁))
            ((E₁.buffer k₁.1.val).2 ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₁ _).mp k₁.2.1.2.property)).1
            (ContinuousLinearMap.id ℝ (E n)) (ContinuousLinearMap.id ℝ (E n))
          rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_id, sub_self, norm_zero, mul_zero, add_zero] at hSpecId
          have hid : ‖ContinuousLinearMap.id ℝ (E n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          have hle : freqFee / (w₀ : ℝ) * dist (centers (.inr k₁)) (ref a (.inr k₁)) * ‖ContinuousLinearMap.id ℝ (E n)‖ ≤
              freqFee * (halo / (w₀ : ℝ)) := by
            calc
              _ ≤ (freqFee / (w₀ : ℝ) * halo) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hDistRef (div_nonneg hFreqFee w₀.property.le)) hid
                  (norm_nonneg _) (mul_nonneg (div_nonneg hFreqFee w₀.property.le) hHaloNN)
              _ = freqFee * (halo / (w₀ : ℝ)) := by ring
          rw [hFreq₁]
          exact hSpecId.trans hle
      have hSiteNorm : ‖(match k with
            | .inl k₀ => (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀ (ticket₀ k₀)).2.2
            | .inr k₁ => (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁ (ticket₁ k₁)).2.2)‖ ≤ value := by
        cases k with
        | inl k₀ => exact hBoundGeom₀ (ticket₀ k₀)
        | inr k₁ => exact hBoundGeom₁ (ticket₁ k₁)
      have hTri := norm_sub_le (match k with
            | .inl k₀ => (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀ (ticket₀ k₀)).2.2
            | .inr k₁ => (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁ (ticket₁ k₁)).2.2)
          ((match k with
            | .inl k₀ => (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀ (ticket₀ k₀)).2.2
            | .inr k₁ => (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁ (ticket₁ k₁)).2.2) -
          twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) (draw k))
      rw [sub_sub_cancel] at hTri
      linarith only [hTri, hSiteNorm, hRawDiff]
    have hRfNorm : ‖rf a k (draw k)‖ ≤ value * Btrans + (freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ)) := by
      rw [hRfEq]
      have h1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hFreqAtNorm hCrossNorm (norm_nonneg _) (add_nonneg hVal (mul_nonneg hFreqFee hHaloRatioNN)))
      have hB3 : 0 ≤ value * Btrans ^ 3 * (halo / (w₀ : ℝ)) :=
        mul_nonneg (mul_nonneg hVal (pow_nonneg hBtransNN 3)) hHaloRatioNN
      linarith only [h1, hB3]
    exact ⟨hDrift, hRfNorm⟩
  have hEncInj : Injective encode := by
    rintro (a' | a') (b' | b') h
    · exact congrArg Sum.inl (ticket₀.injective (Fin.ext (Sum.inl.inj h)))
    · cases h
    · cases h
    · exact congrArg Sum.inr (ticket₁.injective (Fin.ext (Sum.inr.inj h)))
  have hSupportImg : mNode.support.image encode = m.support := by
    ext l
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact (hNodeMem k hk).1
    · intro hl
      rcases Finset.mem_union.mp (hSupp hl) with hl₀ | hl₁
      · obtain ⟨u, _, eqn⟩ := Finset.mem_image.mp hl₀
        rw [cover_primary_eq_inl cover₀ (fun _ => rfl) u] at eqn
        refine ⟨.inl (ticket₀.symm u), ?_, by simp only [encode, Sum.elim_inl, Equiv.apply_symm_apply, eqn]⟩
        rw [Finsupp.mem_support_iff]
        have hval : mNode (.inl (ticket₀.symm u)) = m (.inl u.val) := by
          have : encode (.inl (ticket₀.symm u)) = .inl u.val := by simp [encode]
          rw [← hMapEq, ← this, Finsupp.mapDomain_apply hEncInj]
        rw [hval, ← eqn]; exact Finsupp.mem_support_iff.mp hl
      · obtain ⟨u, _, eqn⟩ := Finset.mem_image.mp hl₁
        rw [cover_primary_eq_inr cover₁ (fun _ => rfl) u] at eqn
        refine ⟨.inr (ticket₁.symm u), ?_, by simp only [encode, Sum.elim_inr, Equiv.apply_symm_apply, eqn]⟩
        rw [Finsupp.mem_support_iff]
        have hval : mNode (.inr (ticket₁.symm u)) = m (.inr u.val) := by
          have : encode (.inr (ticket₁.symm u)) = .inr u.val := by simp [encode]
          rw [← hMapEq, ← this, Finsupp.mapDomain_apply hEncInj]
        rw [hval, ← eqn]; exact Finsupp.mem_support_iff.mp hl
  have hWaveMatch (k : Node) : waves (encode k) = waveB (fine k) := by
    cases k with
    | inl k₀ =>
      simp only [waves, twoPartitionWaveRegister, encode, Sum.elim_inl, if_pos (ticket₀ k₀).isLt,
        waveB, fine, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte, d₀, Real.sq_sqrt (Real.rpow_nonneg state.positive.le _)]
    | inr k₁ =>
      simp only [waves, twoPartitionWaveRegister, encode, Sum.elim_inr, if_pos (ticket₁ k₁).isLt,
        waveB, fine, Sum.elim_inr, ↓reduceIte, d₁, Real.sq_sqrt (Real.rpow_nonneg state.positive.le _)]
  have hMassNode : (∑ k ∈ mNode.support, |(mNode k : ℝ)|) ≤ 4 := by
    have hSumEq : (∑ k ∈ mNode.support, |(mNode k : ℝ)|) = ∑ l ∈ m.support, |(m l : ℝ)| := by
      rw [← hSupportImg, Finset.sum_image (fun x _ y _ h => hEncInj h)]
      exact Finset.sum_congr rfl fun k hk => by rw [(hNodeMem k hk).2]
    rw [hSumEq]; exact hMass
  have hDetPow : (state.amplitude ^ (2 * par.β)) ^ n * state.amplitude ^ par.η =
      state.amplitude ^ par.detLoss := by
    rw [← Real.rpow_mul_natCast state.positive.le, ← Real.rpow_add state.positive]
    congr 1; unfold PhysicalFeedbackParameters.detLoss; ring
  have hSmallDrift : driftFee * (halo / (w₀ : ℝ)) ≤ tol * state.amplitude ^ par.detLoss := by
    have hTr := (hTransferEntry.choose_spec.2.2 state.amplitude state.positive hAmpTrans).2 halo hHaloNN le_rfl
    rw [← width₀, mul_assoc, hDetPow] at hTr
    exact hTr
  have hDetPowLe1 : state.amplitude ^ par.detLoss ≤ 1 :=
    Real.rpow_le_one state.positive.le state.small.le
      (add_nonneg par.eta_pos.le (mul_nonneg (by positivity) par.beta_pos.le))
  have hDriftLe1 : driftFee * (halo / (w₀ : ℝ)) ≤ 1 :=
    hSmallDrift.trans (mul_le_one₀ (min_le_left _ _) (Real.rpow_nonneg state.positive.le _) hDetPowLe1)
  have hDriftLeDelta : driftFee * (halo / (w₀ : ℝ)) ≤ Δ := by
    have hTolDelta : tol ≤ 1 / (Cdet : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
    calc
      driftFee * (halo / (w₀ : ℝ)) ≤ tol * state.amplitude ^ par.detLoss := hSmallDrift
      _ ≤ (1 / (Cdet : ℝ)) * state.amplitude ^ par.detLoss :=
        mul_le_mul_of_nonneg_right hTolDelta (Real.rpow_nonneg state.positive.le _)
      _ = Δ := by dsimp only [Δ]; ring
  have hDriftLeFracDelta : driftFee * (halo / (w₀ : ℝ)) ≤ frac * Δ := by
    have hTolFrac : tol ≤ frac / (Cdet : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      driftFee * (halo / (w₀ : ℝ)) ≤ tol * state.amplitude ^ par.detLoss := hSmallDrift
      _ ≤ (frac / (Cdet : ℝ)) * state.amplitude ^ par.detLoss :=
        mul_le_mul_of_nonneg_right hTolFrac (Real.rpow_nonneg state.positive.le _)
      _ = frac * Δ := by dsimp only [Δ]; ring
  have hCoeffPartLe : 4 * ((freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ))) ≤ driftFee * (halo / (w₀ : ℝ)) := by
    have hle : 4 * (freqFee * Btrans + value * Btrans ^ 3) ≤ driftFee := by
      dsimp only [driftFee]; nlinarith only [hKrow, hRrow]
    calc
      4 * ((freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ)))
          = (4 * (freqFee * Btrans + value * Btrans ^ 3)) * (halo / (w₀ : ℝ)) := by ring
      _ ≤ driftFee * (halo / (w₀ : ℝ)) := mul_le_mul_of_nonneg_right hle hHaloRatioNN
  have hTge1 : 1 ≤ T := (atlas.integerPacketTransitionCost_spec windows.window windows.closed windows.inside J).1
  let legA : ℝ := Ac * (((n : ℝ) + 1) * (d₀ : ℝ) + R_hit)
  have hLegANN : 0 ≤ legA := mul_nonneg hAcNN (add_nonneg (mul_nonneg (by positivity) d₀.property.le) hRhitNN)
  have hLegCutLeHalo : legA + cutA ≤ halo := by
    have hG := hPaidSpan (if a.isRight then blockExponent stage + 2 * par.β else blockExponent stage)
      (if a.isRight then blockExponent stage + 2 * par.β else blockExponent stage)
      (by cases a <;> simp) (by cases a <;> simp)
    have h1 : Ac * (legA + cutA) + legA + cutA ≤ halo := by
      cases a <;> simpa [legA, cutA, d₀, d₁, R_hit, halo, cmpA, Ac, cmp] using hG.2.1
    have hCutANN : 0 ≤ cutA := by cases a <;> dsimp only [cutA] <;> positivity
    nlinarith only [h1, hAc, hLegANN, hCutANN]
  have hW0Le1 : (w₀ : ℝ) ≤ 1 := by
    rw [width₀]
    have p := Real.rpow_le_one state.positive.le state.small.le
      (show 0 ≤ blockExponent stage / 2 - blockExponent stage / 640 by linarith only [blockExponent_pos stage])
    linarith only [p]
  have hHaloLeRatio : halo ≤ halo / (w₀ : ℝ) :=
    (le_div_iff₀ w₀.property).mpr (mul_le_of_le_one_right hHaloNN hW0Le1)
  have hMotionLeDelta : Krow * (Rrow * (legA + cutA)) ≤ Δ := by
    have h1 : Krow * (Rrow * (legA + cutA)) ≤ Krow * Rrow * (halo / (w₀ : ℝ)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hLegCutLeHalo.trans hHaloLeRatio) (mul_nonneg hKrow hRrow)
    have h2 : Krow * Rrow * (halo / (w₀ : ℝ)) ≤ driftFee * (halo / (w₀ : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ hHaloRatioNN
      dsimp only [driftFee]
      have hpos1 : 0 ≤ 4 * (freqFee * Btrans + value * Btrans ^ 3) + 1 := by positivity
      linarith only [hpos1]
    exact h1.trans (h2.trans hDriftLeDelta)
  have hMotionLe1 : Krow * (Rrow * (legA + cutA)) ≤ 1 := by
    have h1 : Krow * (Rrow * (legA + cutA)) ≤ Krow * Rrow * (halo / (w₀ : ℝ)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hLegCutLeHalo.trans hHaloLeRatio) (mul_nonneg hKrow hRrow)
    have h2 : Krow * Rrow * (halo / (w₀ : ℝ)) ≤ driftFee * (halo / (w₀ : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ hHaloRatioNN
      dsimp only [driftFee]
      have hpos1 : 0 ≤ 4 * (freqFee * Btrans + value * Btrans ^ 3) + 1 := by positivity
      linarith only [hpos1]
    exact h1.trans (h2.trans hDriftLe1)
  have hRefAA : ref a a = centers a := by
    dsimp only [ref]
    have hTgtA : centers a ∈ (site.chart (owner a)).target := by
      cases a with
      | inl a₀ =>
        have hr : room₀ (ticket₀ a₀) = a₀.1 := by simp [room₀, ticket₀, lay₀]
        have hWinA : centers (.inl a₀) ∈ (R₀ a₀.1.val).packet.window := by
          simpa only [anchor, hr] using hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1
        exact (R₀ a₀.1.val).normal.inside ((R₀ a₀.1.val).packet.inDomain hWinA)
      | inr a₁ =>
        have hr : room₁ (ticket₁ a₁) = a₁.1 := by simp [room₁, ticket₁, lay₁]
        have hWinA : centers (.inr a₁) ∈ (R₁ a₁.1.val).packet.window := by
          simpa only [anchor, hr] using hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1
        exact (R₁ a₁.1.val).normal.inside ((R₁ a₁.1.val).packet.inDomain hWinA)
    exact (site.chart (owner a)).right_inv hTgtA
  have hMakeCarrier (useFine : Bool)
      (hFastestNode : ∀ k ∈ mNode.support, waveB useFine ≤ waveB (fine k))
      (hFastestWord : ∀ l ∈ m.support, state.amplitude ^ (if useFine then blockExponent stage + 2 * par.β else blockExponent stage) ≤ waves l)
      (hStrictUse : gain * state.amplitude ^ par.detLoss <
        |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a))
          (twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visibleA)
          (∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB useFine / waveB (fine k))) • rf a k (draw k))).det|) :
      Nonempty (MaterialGridCarrierSource installed j₀ dual basis rates budget J o m center
        (materialGridRadius n d₀) (if useFine then blockExponent stage + 2 * par.β else blockExponent stage) Δ) := by
    let xUse := if useFine then blockExponent stage + 2 * par.β else blockExponent stage
    have hxBand : xUse = blockExponent stage ∨ xUse = blockExponent stage + 2 * par.β := by
      cases useFine <;> simp [xUse]
    have hWaveEqX : waveB useFine = state.amplitude ^ xUse := by
      cases useFine <;> rfl
    have hWavePos : 0 < waveB useFine := by
      rw [hWaveEqX]; exact Real.rpow_pos_of_pos state.positive _
    let nomUse : StrongDual ℝ (E n) :=
      ∑ l ∈ m.support, ((m l : ℝ) * (state.amplitude ^ xUse / waves l)) • ξ l
    let ξ_tested : StrongDual ℝ (E n) :=
      ∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB useFine / waveB (fine k))) • rf a k (draw k)
    let ξ_pulled : StrongDual ℝ (E n) := ξ_tested.comp (fderiv ℝ back center)
    have hNomEqNode : nomUse =
        ∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB useFine / waveB (fine k))) • ξ (encode k) := by
      dsimp only [nomUse]
      rw [← hSupportImg, Finset.sum_image (fun x _ y _ h => hEncInj h)]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(hNodeMem k hk).2, hWaveEqX, hWaveMatch k]
    have hPulledEqNode : ξ_pulled =
        ∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB useFine / waveB (fine k))) •
          (rf a k (draw k)).comp (fderiv ℝ back center) := by
      dsimp only [ξ_pulled, ξ_tested]
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        ContinuousLinearMap.coe_smul', Pi.smul_apply]
    have hDriftTermNN : 0 ≤ (freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ)) :=
      mul_nonneg (add_nonneg (mul_nonneg hFreqFee hBtransNN) (mul_nonneg hVal (pow_nonneg hBtransNN 3))) hHaloRatioNN
    have hNomSubPulled : ‖nomUse - ξ_pulled‖ ≤ 4 * ((freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ))) := by
      rw [hNomEqNode, hPulledEqNode]
      exact material_word_reference_difference mNode 4 (waveB useFine) (fun k => waveB (fine k))
        (fun k => ξ (encode k)) (fun k => (rf a k (draw k)).comp (fderiv ℝ back center))
        ((freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ)))
        hWavePos hFastestNode hMassNode hDriftTermNN (fun k hk => (hPairDrift k hk).1)
    have hCloseFrac : ‖nomUse - ξ_pulled‖ ≤ frac * Δ :=
      hNomSubPulled.trans (hCoeffPartLe.trans hDriftLeFracDelta)
    have hCloseOne : ‖nomUse - ξ_pulled‖ ≤ 1 :=
      hNomSubPulled.trans (hCoeffPartLe.trans hDriftLe1)
    have hNomNorm : ‖nomUse‖ ≤ (4 : ℝ) * (value * T) := hNomNormOf xUse hFastestWord
    have hPulledCap : ‖ξ_pulled‖ ≤ (4 : ℝ) * ((value + 1) * T) := by
      have htri : ‖ξ_pulled‖ ≤ ‖nomUse‖ + ‖nomUse - ξ_pulled‖ := by
        have h1 := norm_sub_le nomUse (nomUse - ξ_pulled)
        simpa only [sub_sub_cancel] using h1
      nlinarith only [htri, hNomNorm, hCloseOne, hTge1]
    have hTestedCap : ‖ξ_tested‖ ≤ capDet := by
      dsimp only [ξ_tested]
      apply (norm_sum_le _ _).trans
      calc
        ∑ k ∈ mNode.support, ‖((mNode k : ℝ) * (waveB useFine / waveB (fine k))) • rf a k (draw k)‖
            ≤ ∑ k ∈ mNode.support, |(mNode k : ℝ)| *
                (value * Btrans + (freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ))) := by
          apply Finset.sum_le_sum
          intro k hk
          have hfl := hFastestNode k hk
          have hpos := hWavePos.trans_le hfl
          have hrat : waveB useFine / waveB (fine k) ≤ 1 := (div_le_one hpos).mpr hfl
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hWavePos.le hpos.le)]
          exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hrat) (hPairDrift k hk).2
            (norm_nonneg _) (abs_nonneg _)
        _ = (∑ k ∈ mNode.support, |(mNode k : ℝ)|) *
              (value * Btrans + (freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ))) :=
          (Finset.sum_mul ..).symm
        _ ≤ 4 * (value * Btrans + (freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right hMassNode (add_nonneg (mul_nonneg hVal hBtransNN) hDriftTermNN)
        _ = 4 * (value * Btrans) + 4 * ((freqFee * Btrans + value * Btrans ^ 3) * (halo / (w₀ : ℝ))) := by ring
        _ ≤ capDet := by
          dsimp only [capDet]
          linarith only [hCoeffPartLe, hDriftLe1]
    have hDonorDet : rowFee * (chartFee * (2 * Δ) + Krow * (Rrow * (legA + cutA)) + ‖ξ_tested - ξ_tested‖) ≤
        |(materialGridCenterMatrix j₀ dual basis (N_anc.row (centers a))
          (twoPartitionActualKernelCoords
            (match anchor with | .inl u => (R₀ (room₀ u).val).packet | .inr k => (R₁ (room₁ k).val).packet)
            (centers a) (hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1)) ξ_tested).det| := by
      have hLHS : rowFee * (chartFee * (2 * Δ) + Krow * (Rrow * (legA + cutA)) + ‖ξ_tested - ξ_tested‖) ≤
          gain * state.amplitude ^ par.detLoss := by
        rw [sub_self, norm_zero, add_zero]
        have hΔpos : 0 ≤ Δ := div_nonneg (Real.rpow_nonneg state.positive.le _) Cdet.property.le
        have hGainEq : gain * state.amplitude ^ par.detLoss = rowFee * (chartFee * (2 * Δ) + 2 * Δ) := by
          dsimp only [gain, Δ]; ring
        rw [hGainEq]
        apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hRowFee)
        linarith only [hMotionLeDelta, hΔpos]
      have hStrictEq : gain * state.amplitude ^ par.detLoss <
          |(materialGridCenterMatrix j₀ dual basis (N_anc.row (centers a))
            (twoPartitionActualKernelCoords
              (match anchor with | .inl u => (R₀ (room₀ u).val).packet | .inr k => (R₁ (room₁ k).val).packet)
              (centers a) (hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1)) ξ_tested).det| := by
        cases a with
        | inl a₀ =>
          have hr : room₀ (ticket₀ a₀) = a₀.1 := by simp [room₀, ticket₀, lay₀]
          have hDetEq := det_eq_of_room_eq (R := R₀) dual basis (congrArg Subtype.val hr.symm) hRefAA
            visibleA (hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1) ξ_tested
          simpa only [hDetEq] using hStrictUse
        | inr a₁ =>
          have hr : room₁ (ticket₁ a₁) = a₁.1 := by simp [room₁, ticket₁, lay₁]
          have hDetEq := det_eq_of_room_eq (R := R₁) dual basis (congrArg Subtype.val hr.symm) hRefAA
            visibleA (hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1) ξ_tested
          simpa only [hDetEq] using hStrictUse
      exact hLHS.trans hStrictEq.le
    have hDetAtCenter : 2 * Δ ≤ |(materialGridCenterMatrix j₀ dual basis row gridBasis ξ_pulled).det| := by
      exact detTransfer site rfl rfl o ownIdx N_anc
        (match anchor with | .inl u => (R₀ (room₀ u).val).center | .inr k => (R₁ (room₁ k).val).center)
        (centers a) center (w₀ : ℝ) (legA + cutA)
        (match anchor with | .inl u => (R₀ (room₀ u).val).packet.window | .inr k => (R₁ (room₁ k).val).packet.window)
        hNStress hSeenCenter hRowInfo.1 hRowInfo.2.2.2.2.1 hWinDom hRowInfo.2.2.2.1 hRowInfo.2.1
        hRowInfo.2.2.2.2.2 w₀ Rrow Krow J w₀.property hRowAnchor hMotionLe1
        (twoPartitionActualKernelCoords
          (match anchor with | .inl u => (R₀ (room₀ u).val).packet | .inr k => (R₁ (room₁ k).val).packet)
          (centers a) (hRowInfo.2.2.2.2.1 hRowInfo.2.2.2.1))
        gridBasis ξ_tested ξ_tested hTestedCap hTestedCap Δ hDonorDet
    have hPaid := carrierFromPaid c s small blocks g₁ F regular μ low hμ one state source std exp hAmpRow
      ph wv own₀ own₁ _ _ _ _ _ _ _ _ R₀ E₀ R₁ E₁ U₀ P₀ src₀
      (E₀.chargedGridPhaseData R₀ order₀ step₀ (d₀ : ℝ) atoms₀) room₀ src₁
      (E₁.chargedGridPhaseData R₁ order₁ step₁ (d₁ : ℝ) atoms₁) room₁ w₀ w₁ width₀ hwLe
      bumps₀ wide₀ bumps₁ coarseWin₁ hSrc₁ other later cover₀ layout₀ (fun _ => rfl)
      cover₁ layout₁ (fun _ => rfl) (fun u => (hBoundGeom₀ u).trans (by linarith))
      (fun k => (hBoundGeom₁ k).trans (by linarith)) δc Ac hAc hCmp carried origins d₀ o idx R_hit
      hCollar hMesh occupied seen anchor hHitAnchor w₀ w₀.property (by linarith [w₀.property])
      hRowAnchor m hSupp hMass xUse hxBand hFastestWord Δ hΔReserve ξ_pulled hPulledCap hCloseFrac
      gridBasis hDetAtCenter
    obtain ⟨_, data, _, _, _, _⟩ := hPaid
    exact ⟨data⟩
  obtain ⟨hWordFine, hWordCoarse⟩ := twoPartition_word_band_and_coeff par state.positive state.small.le later m hSuppBound
  refine ⟨?_, ?_⟩
  · refine hMakeCarrier true ?_ (fun l hl => (hWordFine l hl).1) hDetStrict
    intro k _
    cases k with
    | inl _ =>
      exact Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le (by linarith only [par.beta_pos])
    | inr _ => exact le_rfl
  · intro hSuppLeft
    have hAllLeftWord : ∀ l ∈ m.support, l.isLeft := by
      intro l hl
      obtain ⟨u, _, eqn⟩ := Finset.mem_image.mp (hSuppLeft hl)
      rw [cover_primary_eq_inl cover₀ (fun _ => rfl) u] at eqn
      subst l; rfl
    have hAllLeftNode : ∀ k ∈ mNode.support, fine k = false := by
      intro k hk
      cases k with
      | inl _ => rfl
      | inr k₁ =>
        have hBad := hAllLeftWord (encode (.inr k₁)) (hNodeMem (.inr k₁) hk).1
        simp [encode] at hBad
    have hStrictCoarse : gain * state.amplitude ^ par.detLoss <
        |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a))
          (twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visibleA)
          (∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB false / waveB (fine k))) • rf a k (draw k))).det| := by
      let cPow : ℝ := state.amplitude ^ (2 * par.β)
      have hcPos : 0 < cPow := Real.rpow_pos_of_pos state.positive _
      have hcLe1 : cPow ≤ 1 := Real.rpow_le_one state.positive.le state.small.le (by linarith only [par.beta_pos])
      have hVecEq :
          (∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB true / waveB (fine k))) • rf a k (draw k)) =
          cPow • (∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB false / waveB (fine k))) • rf a k (draw k)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hAllLeftNode k hk, smul_smul]
        congr 1
        dsimp only [waveB, cPow]
        simp only [Bool.false_eq_true, ↓reduceIte, div_self (Real.rpow_pos_of_pos state.positive _).ne', mul_one]
        have hdiv : state.amplitude ^ (blockExponent stage + 2 * par.β) / state.amplitude ^ blockExponent stage =
            state.amplitude ^ (2 * par.β) := by
          rw [← Real.rpow_sub state.positive]; congr 1; ring
        rw [hdiv, mul_comm]
      have hDetScale :
          |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a))
            (twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visibleA)
            (∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB true / waveB (fine k))) • rf a k (draw k))).det| ≤
          |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a))
            (twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visibleA)
            (∑ k ∈ mNode.support, ((mNode k : ℝ) * (waveB false / waveB (fine k))) • rf a k (draw k))).det| := by
        rw [hVecEq, materialGridCenterMatrix_smul_det, abs_mul, abs_pow, abs_of_pos hcPos]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hcPos.le hcLe1)
      exact hDetStrict.trans_le hDetScale
    refine hMakeCarrier false ?_ (fun l hl => (hWordCoarse hAllLeftWord l hl).1) hStrictCoarse
    intro k hk
    rw [hAllLeftNode k hk]

/-- **End-to-End Two-Partition Carrier Oracle from Joint-LLL Packets (Enlarged 1-Hop / 2-Hop Windows)**:
Convenience existential wrapper around `twoPartition_carrier_from_joint_packets_of_covers` that builds
`(src₀, src₁, cover₀, cover₁, layout₀, layout₁)` internally via `charged_sitewise_native_velocities_with_center_radius`. -/
theorem twoPartition_carrier_from_joint_packets
    {n : ℕ} {M : Type u} {L : Type v} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {mM : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ₀ : ℝ}
    {Cm : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {Bf : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z mM ρ sf θ d ds ε δ₀ Cm code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) Bf}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} {windows : MixedPriceGeometry atlas}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {basis₀ : Basis (Fin n) ℝ (E n)}
    {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart met eb
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code weight
          (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code weight
          (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r}
    (rp : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk rp).Anchors δ₁ δpos δhalf)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ (E n))
    (J stage : ℕ) (orderPos : 1 ≤ J) (par : PhysicalFeedbackParameters n stage)
    (Cdet : {t : ℝ // 0 < t}) (α₀ : {t : ℝ // 0 < t}) (L₀ Rrow Krow value freqFee : ℝ)
    (hVal : 0 ≤ value) (hFreqFee : 0 ≤ freqFee) (hRrow : 0 ≤ Rrow) (hKrow : 0 ≤ Krow)
    (C_cell_0 C_cell_1 : ℝ) (hC0 : 0 ≤ C_cell_0) (hC1 : 0 ≤ C_cell_1) :
    let T : ℝ := atlas.integerPacketTransitionCost windows.window windows.closed windows.inside J
    let Btrans : ℝ := twoPartitionTransitionPrice atlas windows
    let C_hit : ℝ := max ((n : ℝ) + 1) (max C_cell_0 C_cell_1)
    ∃ A : ℝ, 1 ≤ A ∧ ∃ P₀ : ℝ, 0 ≤ P₀ ∧ ∃ gain : ℝ, 0 < gain ∧
      let cost := fun j : ℕ => ∑ l : Fin qFrame, materialTensorPullbackPrice j A * (‖physicalNormalColumnRead j₀ l‖ * Rrow)
      let rates := measuredGridInverseRates α₀ L₀ (cost J) (1 + P₀ * Krow) (((J.factorial : ℝ) * A ^ J) * 2) (value + 1) T J
      let budget := measuredGridKernelCosts (cost 1) (value + 1) T 4
      ∃ entry > 0, entry ≤ 1 ∧
      ∀ (c : L → E n) (s : {u : ℝ // 0 < u}) (small : (s : ℝ) ≤ 1) (blocks : ℕ → TransferBlock)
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
        state.amplitude ≤ entry →
      ∀ (ph : L → (ℕ ⊕ ℕ) → E n → ℝ) (wv : L → (ℕ ⊕ ℕ) → ℝ),
        let site := physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
          stage par.β par.beta_pos.le par.fine_width state ph wv
        ∀ (own₀ own₁ : M → L)
          (R₀ : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (own₀ p) j₀ met
            (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ p)) j₀ g
              (originalCutoffBody atlas chart (own₀ p))) k => (volume : Measure (NativeMarkSource 96 k))))
            (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ p)) j₀ g
              (originalCutoffBody atlas chart (own₀ p))) k => nativeSamplingUnitBall k))
            ((r / 2) * state.amplitude ^ par.β) p)
          (E₀ : ReachedGaussianPartition R₀)
          (trace₀ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₀ p) true)
          (R₁ : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (own₁ p) j₀ met
            (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ p)) j₀ g
              (originalCutoffBody atlas chart (own₁ p))) k => (volume : Measure (NativeMarkSource 96 k))))
            (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ p)) j₀ g
              (originalCutoffBody atlas chart (own₁ p))) k => nativeSamplingUnitBall k))
            ((r / 2) * state.amplitude ^ par.β) p)
          (E₁ : ReachedGaussianPartition R₁)
          (trace₁ : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₁ p) true)
          (order₀ p₀ N₀ sheets₀ degree₀ slots₀ : ℕ) (C₀ : ℝ)
          (order₁ p₁ N₁ sheets₁ degree₁ slots₁ : ℕ) (C₁ : ℝ)
          (step₀ step₁ : {u : ℝ // 0 < u}),
          (step₀ : ℝ) = Real.sqrt (state.amplitude ^ blockExponent stage) * state.amplitude ^ par.β →
          (step₁ : ℝ) = Real.sqrt (state.amplitude ^ (blockExponent stage + 2 * par.β)) * state.amplitude ^ par.β →
        ∀ (w₀ w₁ : {u : ℝ // 0 < u}),
          (w₀ : ℝ) = 33 * state.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128 →
          (w₁ : ℝ) ≤ (w₀ : ℝ) →
          Real.sqrt (state.amplitude ^ blockExponent stage) ≤ (w₀ : ℝ) →
          Real.sqrt (state.amplitude ^ (blockExponent stage + 2 * par.β)) ≤ (w₁ : ℝ) →
          E₀.PhysicalBumps R₀ w₀ → (∀ i : ↥E₀.labels, 8 * (w₀ : ℝ) ≤ E₀.width i.val) →
          E₁.PhysicalBumps R₁ w₁ →
          (coarseWin₁ : ∀ j : ↥E₁.labels,
            Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
            (site.chart (own₁ j.val)).symm '' Metric.closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆
              site.window (own₁ j.val)) →
          (∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀) →
          (∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁) →
          (∀ i : ↥E₀.labels, (R₀ i.val).ground.cut = physicalGroundCutoff n) →
          (∀ i : ↥E₁.labels, (R₁ i.val).ground.cut = physicalGroundCutoff n) →
          ∀ (rate₀ rate₁ : ℝ), 0 < rate₀ → 0 < rate₁ →
          (∀ i : ↥E₀.labels, (R₀ i.val).packet.PolynomialGaussianBounds ((r / 2) * state.amplitude ^ par.β) rate₀ value) →
          (∀ i : ↥E₁.labels, (R₁ i.val).packet.PolynomialGaussianBounds ((r / 2) * state.amplitude ^ par.β) rate₁ value) →
          (∀ i : ↥E₀.labels, ∀ Z ⊆ (R₀ i.val).packet.window, (R₀ i.val).packet.JointCoefficientPrice 1 w₀ Z freqFee) →
          (∀ i : ↥E₁.labels, ∀ Z ⊆ (R₁ i.val).packet.window, (R₁ i.val).packet.JointCoefficientPrice 1 w₀ Z freqFee) →
          (∀ i : ↥E₀.labels, PurchasedNormalRowBounds (R₀ i.val).normal met J (R₀ i.val).packet.window w₀ Rrow Krow) →
          (∀ i : ↥E₁.labels, PurchasedNormalRowBounds (R₁ i.val).normal met J (R₁ i.val).packet.window w₀ Rrow Krow) →
          (∀ i a, E₀.admitsBand R₀ order₀ par (blockExponent stage) state.amplitude i a) →
          (∀ i a, E₁.admitsBand R₁ order₁ par (blockExponent stage + 2 * par.β) state.amplitude i a) →
          (∀ o : L, tsupport (atlas.part o) ⊆ windows.window o) →
        ∀ (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
          (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
          (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
          (shape₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1),
          let Sites₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀
          let Sites₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁
          let Bank₀ := Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀ × Fin slots₀
          let Bank₁ := Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁ × Fin slots₁
          let Node := Bank₀ ⊕ Bank₁
          let centers : Node → E n := Sum.elim
            (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
            (fun k => physicalLatticeSite (step₁ : ℝ) k.2.1.2.val)
          let owner : Node → L := Sum.elim (fun a => own₀ a.1.val) (fun k => own₁ k.1.val)
          let anchorM : Node → M := Sum.elim (fun a => a.1.val) (fun k => k.1.val)
          let roomOf : ∀ a : Node, OriginalSpatialSiteRoom (h := qFrame) site (owner a) j₀ met
            (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (owner a)) j₀ g
              (originalCutoffBody atlas chart (owner a))) k => (volume : Measure (NativeMarkSource 96 k))))
            (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε δ₀ Cm code
              weight (fun _ _ => 1) Bf parameter (fun a x => (fields.2.1 a x).2) (chart (owner a)) j₀ g
              (originalCutoffBody atlas chart (owner a))) k => nativeSamplingUnitBall k))
            ((r / 2) * state.amplitude ^ par.β) (anchorM a) :=
            fun a => match a with | .inl a => R₀ a.1.val | .inr b => R₁ b.1.val
          let traceOf : ∀ a : Node, OriginalRadialRoomTrace (δ₁ := δ₁) bank (roomOf a) true :=
            fun a => match a with | .inl a => trace₀ a.1.val | .inr b => trace₁ b.1.val
          let ticketOf : ∀ a : Node, Fin (roomOf a).packet.count :=
            fun a => match a with | .inl a => a.2.1.1 | .inr b => b.2.1.1
          let arityOf : ∀ a : Node, Fin (roomOf a).packet.count → ℕ :=
            fun a => match a with | .inl a => arity₀ a.1 | .inr b => arity₁ b.1
          let shapeOf : ∀ a : Node, (roomOf a).packet.arity = fun j => arityOf a j + 1 :=
            fun a => match a with | .inl a => shape₀ a.1 | .inr b => shape₁ b.1
          let ref := fun a k : Node => (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
          let reading := fun a : Node => (traceOf a).registered_sheet (anchors := bank) (ticketOf a)
          let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
          let coord : Node → Node → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n) :=
            fun a k => twoPartitionCoordPullback site (owner a) (owner k) (centers a)
          let chartRead := fun a k => if a = k then idv else
            if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ Btrans then coord a k else idv
          let rf := fun a k => if ref a k ∈ (roomOf k).packet.window then
            fun t : radialMomentBody (arityOf k) => chartRead a k
              (twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) t)
            else fun _ => 0
          let fine : Node → Bool := Sum.elim (fun _ => false) (fun _ => true)
          let waveB := fun t : Bool => if t then state.amplitude ^ (blockExponent stage + 2 * par.β)
            else state.amplitude ^ blockExponent stage
          let cmpA := (original_charged_chart_displacement_near atlas windows).choose_spec.2.choose
          let halo := twoPartitionEnlargedSpan n cmpA C_hit *
            state.amplitude ^ (blockExponent stage / 2 - par.β)
          let R_hit := C_hit * state.amplitude ^ (blockExponent stage / 2 - par.β)
          let zone := chargedVisibleClusterZone site.chart owner centers (fun a => (roomOf a).packet.window) halo
          ∀ (packets₀ : ∀ v : Sites₀, RadialFixedMomentPacket (arity₀ v.1) degree₀ slots₀)
            (packets₁ : ∀ v : Sites₁, RadialFixedMomentPacket (arity₁ v.1) degree₁ slots₁),
            let draw : ∀ a : Node, radialMomentBody (arityOf a) := fun a => match a with
              | .inl a => (packets₀ ⟨a.1, a.2.1⟩).rule.node a.2.2
              | .inr b => (packets₁ ⟨b.1, b.2.1⟩).rule.node b.2.2
            (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
              (some sg, letters) ∈ registeredClusterTests zone →
              let word := quarticOccurrenceWord sg letters
              ∃ a ∈ word.support, ∃ visible : ref a a ∈ (roomOf a).packet.window,
                let frame := twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visible
                gain * state.amplitude ^ par.detLoss <
                  |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a)) frame
                    (∑ k ∈ word.support, ((word k : ℝ) * (waveB true / waveB (fine k))) • rf a k (draw k))).det|) →
            ∀ (other : (ℕ ⊕ ℕ) → M → ℝ) (later : (ℕ ⊕ ℕ) → ℝ),
              let d₀ : {u : ℝ // 0 < u} := ⟨Real.sqrt (state.amplitude ^ blockExponent stage),
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
              let d₁ : {u : ℝ // 0 < u} := ⟨Real.sqrt (state.amplitude ^ (blockExponent stage + 2 * par.β)),
                Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
              let index₀ := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R₀ i step₀)).symm
              let index₁ := fun i : ↥E₁.labels => (Fintype.equivFin (E₁.chargedGridIndex R₁ i step₁)).symm
              let atoms₀ := fun i l => E₀.radialSiteMomentAtoms R₀ order₀ i (arity₀ i) (shape₀ i) (packets₀ ⟨i, index₀ i l⟩)
              let atoms₁ := fun i l => E₁.radialSiteMomentAtoms R₁ order₁ i (arity₁ i) (shape₁ i) (packets₁ ⟨i, index₁ i l⟩)
              let prim₀ := fun i => E₀.chargedGridPrimary R₀ order₀ p₀ C₀ par (Or.inl rfl) i d₀ step₀
              let prim₁ := fun i => E₁.chargedGridPrimary R₁ order₁ p₁ C₁ par (Or.inr rfl) i d₁ step₁
              let U₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨originalSiteLatticeWeight atoms₀ prim₀ (fun _ => (d₀ : ℝ) ^ 2), sampledPrimaryLabel⟩
              let P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨originalSiteLatticeWeight atoms₁ prim₁ (fun _ => (d₁ : ℝ) ^ 2),
                fun k => Finsupp.single (.inr k.val) 1⟩
              ∃ (phase : (ℕ ⊕ ℕ) → M → ℝ),
                let waves := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
                let installed := site.withMaterialPhases phase waves
                ∃ (cover₀ : MixedPrimaryCover installed U₀) (cover₁ : MixedPrimaryCover installed P₀),
                  ∀ (origins : L → E n) (o : L) (idx : Fin n → ℤ),
                    (physicalGridSourceBody atlas c s origins d₀ o idx).Nonempty →
                    2 * materialGridRadius n d₀ ≤ atlas.radius →
                    let pal₀ := fourierCellPrimaryPalette installed U₀ cover₀ o (twoPartitionEnlargedWindow site origins d₀ o idx R_hit)
                    let pal₁ := fourierCellPrimaryPalette installed P₀ cover₁ o (twoPartitionEnlargedWindow site origins d₀ o idx R_hit)
                    let center := nativeGridCenter (origins o) d₀ idx
                    ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
                      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
                      let Δ := state.amplitude ^ par.detLoss / (Cdet : ℝ)
                      Nonempty (MaterialGridCarrierSource installed j₀ dual basis rates budget J o m center
                        (materialGridRadius n d₀) (blockExponent stage + 2 * par.β) Δ) ∧
                      (m.support ⊆ pal₀ →
                        Nonempty (MaterialGridCarrierSource installed j₀ dual basis rates budget J o m center
                          (materialGridRadius n d₀) (blockExponent stage) Δ)) := by
  classical
  intro T Btrans C_hit
  obtain ⟨A, hA, P₀, hP, gain, hGain, entry, hEpos, hEone, hCore⟩ :=
    twoPartition_carrier_from_joint_packets_of_covers rp bank dual basis J stage orderPos par
      Cdet α₀ L₀ Rrow Krow value freqFee hVal hFreqFee hRrow hKrow C_cell_0 C_cell_1 hC0 hC1
  refine ⟨A, hA, P₀, hP, gain, hGain, entry, hEpos, hEone, ?_⟩
  intro c s small blocks g₁ F regular μ low hμ one state source std exp hAmp ph wv site
    own₀ own₁ R₀ E₀ trace₀ R₁ E₁ trace₁ order₀ p₀ N₀ sheets₀ degree₀ slots₀ C₀
    order₁ p₁ N₁ sheets₁ degree₁ slots₁ C₁ step₀ step₁ spacing₀ spacing₁
    w₀ w₁ width₀ hwLe within₀ within₁ bumps₀ wide₀ bumps₁ coarseWin₁
    count₀ count₁ cut₀ cut₁ rate₀ rate₁ hRate₀ hRate₁ early₀ early₁ joint₀ joint₁
    rowBd₀ rowBd₁ adm₀ adm₁ carried arity₀ shape₀ arity₁ shape₁
    Sites₀ Sites₁ Bank₀ Bank₁ Node centers owner anchorM roomOf traceOf ticketOf arityOf shapeOf
    ref reading idv coord chartRead rf fine waveB cmpA halo R_hit zone
    packets₀ packets₁ draw hAvoid other later d₀ d₁ index₀ index₁ atoms₀ atoms₁ prim₀ prim₁ U₀ P₀
  have hAmp1 : state.amplitude ≤ 1 := hAmp.trans hEone
  obtain ⟨rawCov₀, _, _, src₀, layoutRaw₀, smallBody₀, rows₀⟩ :=
    E₀.charged_sitewise_native_velocities_with_center_radius R₀ order₀ p₀ N₀ sheets₀ slots₀ C₀ par
      (Or.inl rfl) hAmp1 step₀ spacing₀ w₀ within₀ bumps₀ small count₀ cut₀ rate₀ value hRate₀
      early₀ adm₀ atoms₀ (fun _ _ => le_rfl) other later
  obtain ⟨rawCov₁, _, _, src₁, layoutRaw₁, smallBody₁, rows₁⟩ :=
    E₁.charged_sitewise_native_velocities_with_center_radius R₁ order₁ p₁ N₁ sheets₁ slots₁ C₁ par
      (Or.inr rfl) hAmp1 step₁ spacing₁ w₁ within₁ bumps₁ small count₁ cut₁ rate₁ value hRate₁
      early₁ adm₁ atoms₁ (fun _ _ => le_rfl) other later
  let lay₀ := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))), Fin 1 × Fin slots₀
  let lay₁ := Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))), Fin 1 × Fin slots₁
  let room₀ := fun l : Fin U₀.weight.count => ((Fintype.equivFin lay₀).symm l).1.1
  let room₁ := fun l : Fin P₀.weight.count => ((Fintype.equivFin lay₁).symm l).1.1
  have hSrc₁ : ∀ k, (src₁ k).source = own₁ (room₁ k).val := fun k => (layoutRaw₁.2 k).1
  let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ coarseWin₁ hSrc₁
  let phase := twoPartitionPhaseRegister src₀ phase₁ other
  let waves := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
  let installed := site.withMaterialPhases phase waves
  let cover₀ : MixedPrimaryCover installed U₀ :=
    ⟨rawCov₀.source, rawCov₀.body, rawCov₀.primary, rawCov₀.closed, rawCov₀.realBody, rawCov₀.imagBody,
      rawCov₀.label, rawCov₀.countRate, rawCov₀.loss, rawCov₀.count⟩
  let cover₁ : MixedPrimaryCover installed P₀ :=
    ⟨rawCov₁.source, rawCov₁.body, fun k => .inr k.val, rawCov₁.closed, rawCov₁.realBody, rawCov₁.imagBody,
      fun _ => Or.inl rfl, rawCov₁.countRate, rawCov₁.loss, rawCov₁.count⟩
  refine ⟨phase, cover₀, cover₁, ?_⟩
  have hSmall₀ (u : Fin U₀.weight.count) :
      cover₀.body u ⊆ Metric.closedBall (src₀ u).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / state.amplitude ^ par.β))) := by
    rw [(rows₀ u).2.2.1]; exact smallBody₀ u
  have hSmall₁ (k : Fin P₀.weight.count) :
      cover₁.body k ⊆ Metric.closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / state.amplitude ^ par.β))) := by
    rw [(rows₁ k).2.2.1]; exact smallBody₁ k
  exact hCore c s small blocks g₁ F regular μ low hμ one state source std exp hAmp ph wv
    own₀ own₁ R₀ E₀ trace₀ R₁ E₁ trace₁ order₀ p₀ degree₀ slots₀ C₀ order₁ p₁ degree₁ slots₁ C₁
    step₀ step₁ w₀ w₁ width₀ hwLe bumps₀ wide₀ bumps₁ coarseWin₁ rate₀ rate₁ early₀ early₁
    joint₀ joint₁ rowBd₀ rowBd₁ carried arity₀ shape₀ arity₁ shape₁ packets₀ packets₁ hAvoid
    other later src₀ src₁ hSrc₁ cover₀ cover₁ layoutRaw₀ layoutRaw₁ hSmall₀ hSmall₁
    (fun u => ⟨(rows₀ u).2.2.1, (rows₀ u).2.2.2.2.1⟩)
    (fun k => ⟨(rows₁ k).2.2.1, (rows₁ k).2.2.2.2.1⟩)

/-- **Simultaneous Four-Stage Carrier Corollary**:
Given a coarse Band-0 carrier oracle (`exp₀` at arbitrary high order `J₀`, e.g. `max order_t (J₂ + 3 + depth)`)
and a uniform fine carrier oracle (`exp₀ + 2 * β` at order `J₁`, covering ALL words in `pal₀ ∪ pal₁`
including pure-left words in Stage 2!), simultaneously supplies `MaterialGridCarrierSource` for ALL FOUR
two-scale quartic stages:
- Stage `0` (`selectedReturnWordSet pal₀ 2 mask f₀`) at **`exp₀`**,
- Stage `1` (`selectedReturnWordSet pal₀ 3 mask f₁`) at **`exp₀`**,
- Cross-stage `R` (`selectedReturnWordSet (pal₀ ∪ pal₁) 3 mask fR`) at **`exp₀ + 2 * β`**,
- Stage `2` `U_4` (`selectedReturnWordSet (pal₀ ∪ pal₁) 4 mask f₂`) at **`exp₀ + 2 * β`**!
Polymorphic in `pal₀, pal₁` so it supports both standard `nativeGridPaletteWindow` and enlarged 1-hop / 2-hop palettes. -/
theorem twoPartition_all_four_stages_carrier_sources
    {n q : ℕ} {L M : Type*} {S : Type} {BIdx F₁ : Type*}
    [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (installed : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Basis BIdx ℝ F₁)
    (rates₀ rates₁ : MixedInverseRates) (budget₀ budget₁ : MaterialGridKernelCosts) (J₀ J₁ : ℕ)
    (o : L) (center : E n) (rad exp₀ β Δ₀ Δ₁ : ℝ)
    (pal₀ pal₁ : Finset (ℕ ⊕ ℕ)) (mask : Set (E n))
    (oracleCoarse : ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ →
      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₀ budget₀ J₀ o m center rad exp₀ Δ₀))
    (oracleFine : ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₁ budget₁ J₁ o m center rad (exp₀ + 2 * β) Δ₁))
    (f₀ f₁ fR f₂ : E n → E n → E n → ((ℕ ⊕ ℕ) →₀ ℤ) →₀ ℂ) :
    (∀ m ∈ selectedReturnWordSet pal₀ 2 mask f₀, 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₀ budget₀ J₀ o m center rad exp₀ Δ₀)) ∧
    (∀ m ∈ selectedReturnWordSet pal₀ 3 mask f₁, 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₀ budget₀ J₀ o m center rad exp₀ Δ₀)) ∧
    (∀ m ∈ selectedReturnWordSet (pal₀ ∪ pal₁) 3 mask fR, 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₁ budget₁ J₁ o m center rad (exp₀ + 2 * β) Δ₁)) ∧
    (∀ m ∈ selectedReturnWordSet (pal₀ ∪ pal₁) 4 mask f₂, 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) installed j₀ dual basis rates₁ budget₁ J₁ o m center rad (exp₀ + 2 * β) Δ₁)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm h2
    obtain ⟨_, hS, hM, _⟩ := selectedReturnWordSet_spec hm
    exact oracleCoarse m hS (hM.trans (by norm_num)) h2
  · intro m hm h2
    obtain ⟨_, hS, hM, _⟩ := selectedReturnWordSet_spec hm
    exact oracleCoarse m hS (hM.trans (by norm_num)) h2
  · intro m hm h2
    obtain ⟨_, hS, hM, _⟩ := selectedReturnWordSet_spec hm
    exact oracleFine m hS (hM.trans (by norm_num)) h2
  · intro m hm h2
    obtain ⟨_, hS, hM, _⟩ := selectedReturnWordSet_spec hm
    exact oracleFine m hS (hM.trans (by norm_num)) h2

/-- **Driven-Closure Four-Stage Carrier Dispatcher (`live_L` + `live_both`, Order Ladder `J₀/J₁/J_R/J₂ ≤ J_max`,
Kernel-Stabilized `rawRates`)**:
Turns ONE `(oracleCoarse, oracleFine)` pair at `(rates, budget, J_max)` directly into the exact four
stage-specific carrier oracles consumed by `Neon2TwoBandDrivenClosure.physicalQuarticPacketSolve_of_twoBand_enlarged_driven`:
- `hstable`: `MaterialGridKernelCosts.rates basis rawRates = rawRates`,
- Stage `0` (`G₀`): `live_L`, `rawRates`, `budget`, order `J₀`, exponent `exp₀`, degree `2`,
- Stage `1` (`G₁`): `live_L`, `rawRates`, `budget`, order `J₁`, exponent `exp₀`, degree `3`,
- Cross-Stage (`A_R`): `live_both`, `rawRates`, `budget`, order `J_R`, exponent `exp₀ + 2 * β`, degree `3`,
- Stage `2` (`G₂`): `live_both`, `rawRates`, `budget`, order `J₂`, exponent `exp₀ + 2 * β`, degree `4`! -/
theorem twoPartition_four_stage_driven_oracles
    {n q : ℕ} {L M : Type*} {S : Type} {BIdx F₁ : Type*}
    [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (φ_L φ_both : (ℕ ⊕ ℕ) → M → ℝ) (w_L w_both : (ℕ ⊕ ℕ) → ℝ)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Basis BIdx ℝ F₁)
    (rates : MixedInverseRates) (budget : MaterialGridKernelCosts)
    (J_max J₀ J₁ J_R J₂ : ℕ) (hJ₀ : J₀ ≤ J_max) (hJ₁ : J₁ ≤ J_max) (hJ_R : J_R ≤ J_max) (hJ₂ : J₂ ≤ J_max)
    (o : L) (center : E n) (rad exp₀ β Δ : ℝ)
    (pal₀ pal₁ : Finset (ℕ ⊕ ℕ))
    (hLeftAgree : ∀ l ∈ pal₀, φ_both l = φ_L l ∧ w_both l = w_L l)
    (oracleCoarse : ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ →
      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ_both w_both)
        j₀ dual basis rates budget J_max o m center rad exp₀ Δ))
    (oracleFine : ∀ (m : (ℕ ⊕ ℕ) →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ_both w_both)
        j₀ dual basis rates budget J_max o m center rad (exp₀ + 2 * β) Δ)) :
    let rawRates := MaterialGridKernelCosts.rates basis rates
    let live_L := site.withMaterialPhases φ_L w_L
    let live_both := site.withMaterialPhases φ_both w_both
    MaterialGridKernelCosts.rates basis rawRates = rawRates ∧
    (∀ m : (ℕ ⊕ ℕ) →₀ ℤ, m.support ⊆ pal₀ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 2 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) live_L j₀ dual basis rawRates budget J₀ o m center rad exp₀ Δ)) ∧
    (∀ m : (ℕ ⊕ ℕ) →₀ ℤ, m.support ⊆ pal₀ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 3 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) live_L j₀ dual basis rawRates budget J₁ o m center rad exp₀ Δ)) ∧
    (∀ m : (ℕ ⊕ ℕ) →₀ ℤ, m.support ⊆ pal₀ ∪ pal₁ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 3 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) live_both j₀ dual basis rawRates budget J_R o m center rad (exp₀ + 2 * β) Δ)) ∧
    (∀ m : (ℕ ⊕ ℕ) →₀ ℤ, m.support ⊆ pal₀ ∪ pal₁ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) live_both j₀ dual basis rawRates budget J₂ o m center rad (exp₀ + 2 * β) Δ)) := by
  refine ⟨materialGridKernelCosts_rates_idempotent basis rates, ?_, ?_, ?_, ?_⟩
  · intro m hS hM h2
    obtain ⟨src⟩ := oracleCoarse m hS (hM.trans (by norm_num)) h2
    exact ⟨materialGridCarrierSource_congr_support (fun l hl => hLeftAgree l (hS hl))
      (materialGridCarrierSource_lower_order hJ₀ (materialGridCarrierSource_kernelRates src))⟩
  · intro m hS hM h2
    obtain ⟨src⟩ := oracleCoarse m hS (hM.trans (by norm_num)) h2
    exact ⟨materialGridCarrierSource_congr_support (fun l hl => hLeftAgree l (hS hl))
      (materialGridCarrierSource_lower_order hJ₁ (materialGridCarrierSource_kernelRates src))⟩
  · intro m hS hM h2
    obtain ⟨src⟩ := oracleFine m hS (hM.trans (by norm_num)) h2
    exact ⟨materialGridCarrierSource_lower_order hJ_R (materialGridCarrierSource_kernelRates src)⟩
  · intro m hS hM h2
    obtain ⟨src⟩ := oracleFine m hS hM h2
    exact ⟨materialGridCarrierSource_lower_order hJ₂ (materialGridCarrierSource_kernelRates src)⟩

end FourStageCarrierOracle

#print axioms wideGaussianLocalPhase_live_phase_jet
#print axioms wideGaussianLocalPhase_congr_on_body
#print axioms twoPartition_left_enlarged_support_anchor
#print axioms twoPartition_left_enlarged_lattice_letter_at
#print axioms twoPartition_right_letter_support_anchor
#print axioms twoPartition_right_lattice_letter_at
#print axioms twoPartition_closed_ball_phase_jets
#print axioms twoPartition_word_band_and_coeff
#print axioms twoPartition_material_grid_source
#print axioms twoPartition_grid_carrier_from_paid_rows
#print axioms twoPartition_reference_jacobians
#print axioms twoPartition_grid_det_from_first_center
#print axioms exists_enlarged_lattice_reference_entry_with_span
#print axioms twoPartition_enlarged_palette_inclusions
#print axioms mem_fourierCellPrimaryPalette_enlarged_of_hit
#print axioms twoPartition_visible_radial_cell_words_of_covers
#print axioms twoPartition_visible_radial_cell_words
#print axioms materialGridKernelCosts_rates_idempotent
#print axioms materialGridCarrierSource_kernelRates
#print axioms materialGridCarrierSource_lower_order
#print axioms materialGridCarrierSource_congr_support
#print axioms twoPartition_carrier_from_joint_packets_of_covers
#print axioms twoPartition_carrier_from_joint_packets
#print axioms twoPartition_all_four_stages_carrier_sources
#print axioms twoPartition_four_stage_driven_oracles

end CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
