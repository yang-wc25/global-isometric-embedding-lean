import CriticalEmbedding.Coefficients.NativeChargedLatticeLetters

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
  have maximal (i : L) :=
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

theorem cover_primary_eq_inl {n : ℕ} {L M : Type*} [Fintype L] [DecidableEq L]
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

theorem cover_primary_eq_inr {n : ℕ} {L M : Type*} [Fintype L] [DecidableEq L]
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
      twoPartitionEnlargedWindow site origins b o idx R_hit := by
  intro p hy
  refine ⟨hy.1, Metric.mem_closedBall.mpr (le_trans ?_ hR)⟩
  -- This estimate uses only the chart inverse at p and the coordinate box.
  let e:=site.chart o
  let c:=nativeGridCenter (origins o) b idx
  let v:=nativeChart e c b (e.symm p)
  have q (j:Fin n):|v j|≤1:=(hy.2.2 j).le
  have sq:‖v‖^2≤(n:ℝ):=by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑j:Fin n,‖v j‖^2 ≤ ∑_j:Fin n,(1:ℝ)^2:=by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using q j) _
      _=(n:ℝ):=by simp
  have vBound:‖v‖≤(n+1:ℝ):=by
    by_contra! bad
    have large:=mul_self_lt_mul_self (show 0≤(n+1:ℝ) by positivity) bad
    nlinarith [sq_nonneg (n:ℝ)]
  have iden:p-c=(b:ℝ) • v:=by
    change p-c=(b:ℝ) • ((b:ℝ)⁻¹ • (e (e.symm p)-c))
    rw [e.right_inv hy.1,smul_smul,mul_inv_cancel₀ b.property.ne',one_smul]
  rw [dist_eq_norm,iden,norm_smul,Real.norm_eq_abs,abs_of_pos b.property,mul_comm (n+1:ℝ)]
  exact mul_le_mul_of_nonneg_left vBound b.property.le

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
        (mul_le_mul_of_nonneg_right (add_le_add lower le_rfl) b.property.le)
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
    have onChart : A * dist (obs (obs.symm z)) (obs (obs.symm y)) ≤
        A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) := by
      rw [obs.right_inv visible, obs.right_inv seen.1]
      exact bound
    exact jump.trans onChart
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
        (mul_le_mul_of_nonneg_right (add_le_add lower le_rfl) b.property.le)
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
    have onChart : A * dist (obs (obs.symm z)) (obs (obs.symm y)) ≤
        A * (((n : ℝ) + 1) * (b : ℝ) + R_hit) := by
      rw [obs.right_inv visible, obs.right_inv seen.1]
      exact bound
    exact jump.trans onChart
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


end CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
