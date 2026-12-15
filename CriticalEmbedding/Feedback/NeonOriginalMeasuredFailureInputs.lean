import CriticalEmbedding.Feedback.NeonOriginalMeasuredBridge
import CriticalEmbedding.Feedback.FailedGridSecondForcing
import CriticalEmbedding.Feedback.PhysicalTaylorMetricValue
import CriticalEmbedding.Feedback.RecordedPacketWidth
import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly

/-!
# Same-installation failure-state analytic observables from an original metric

Connect `original_metric_same_state_radial_failure_dichotomy` directly to every
prepaid downstream analytic observable at the **very same** least failed positive
state `(r, p)` on the **very same** installation `(atlas, collar, blocks, Fstar, s, μ)`:

1. `collar : MaterialPhaseCollar atlas (spatialObservedPriceGeometry atlas).window`
   is elected on `atlas` BEFORE `guard`, `blocks`, `request`, and `Fstar`.
2. Gating `request r` against `demandValueEntry atlas r (ε r)` BEFORE `Fstar` and `s`
   ensures `p.amplitude ≤ demandValueEntry atlas r (ε r)` at the failed state `(r, p)`.
3. Running at the maximal purchase exponent `maxPurchaseExponent r = blockExponent r / 8192`
   delivers simultaneously on the right branch (`¬ ∃ F, PrescribedMetricWitness g F`):
   - `¬ PhysicalQuarticPacketSolve ... r (maxPurchaseExponent r) p` with least-failure
     minimality AND `packet_failure_at_all_purchase_exponents` AND
     `packet_observation_blocked_at_all_widths` for all `2 * β ≤ blockExponent r / 4096`;
   - `GridSecondForcingAt` (Taylor window point, strict demand lower bound, nonzero
     diagonal direction and weighted half-split) at `(r, p)`;
   - `physical_metric_value_of_packet_failure` (exact physical point, nonzero tangent
     direction, lower and upper relative metric bounds) at `(r, p)`;
   - slope-independent constant-`3` `ForcingJet (order r)` on the full smoothing
     buffer `b` (including `fderiv ℝ Hessian` and centered segment differences).
-/

noncomputable section

open Set Manifold Bundle Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Endpoint

open Convergence Installation Correction.Phase1 Convergence.Smoothing Reference

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance neonFailFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs
    (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

@[reducible] private local instance neonFailFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs
    (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

private abbrev neonFailMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonFailMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonFailMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] neonFailMapNorm neonFailMapSeminorm neonFailMapSpace

private abbrev neonFailMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev neonFailMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := neonFailMapNorm A B
  infer_instance

attribute [local instance 2300] neonFailMapOpNorm neonFailMapTopology

private abbrev neonFailLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E q)

attribute [local instance 2450] neonFailLinearSeminorm

private abbrev neonFailSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] neonFailSecondSeminorm

universe u v

variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

/-- Maximal admissible run exponent at block `r`, matching
`packet_failure_at_all_purchase_exponents` and `packet_observation_blocked_at_all_widths`. -/
abbrev maxPurchaseExponent (r : ℕ) : ℝ := blockExponent r / 8192

theorem maxPurchaseExponent_nonneg (r : ℕ) : 0 ≤ maxPurchaseExponent r :=
  div_nonneg (blockExponent_pos r).le (by norm_num)

theorem maxPurchaseExponent_fine (r : ℕ) :
    2 * maxPurchaseExponent r ≤ blockExponent r / 4096 := by
  unfold maxPurchaseExponent
  linarith

/-- Canonical material window family whose geometry is literally
`spatialObservedPriceGeometry atlas`, matching any `MaterialPhaseCollar`
elected on `(spatialObservedPriceGeometry atlas).window`. -/
def observedFeedbackMaterialWindows [Fintype idx] (atlas : BufferedScalarAtlas idx n M) :
    FeedbackMaterialWindows atlas (ℕ ⊕ ℕ) where
  geometry := spatialObservedPriceGeometry atlas
  phase := fun _ _ _ ↦ 0
  wavelength := fun _ _ ↦ 0

/-- Pure scalar gating: intersect a positive request schedule with an
independent positive entry gate before choosing blocks or installations. -/
private theorem gated_request_schedule (request gate : ℕ → ℝ)
    (req : ∀ r, 0 < request r) (hgate : ∀ r, 0 < gate r) :
    let gated : ℕ → ℝ := fun r ↦ min (request r) (gate r)
    (∀ r, 0 < gated r) ∧ (∀ r, gated r ≤ request r) ∧ (∀ r, gated r ≤ gate r) :=
  ⟨fun r ↦ lt_min (req r) (hgate r), fun _ ↦ min_le_left _ _, fun _ ↦ min_le_right _ _⟩

omit [T2Space M] [CompactSpace M] in
/-- The native first-grid budget itself is always an admissible tail schedule. -/
private theorem paid_admissible_tail [Fintype idx]
    (atlas : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks atlas)
    (request common : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (guard : ℝ) (hg : 0 < guard) :
    let paid := nativeFirstGridBudget atlas blocks request common guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    (∀ r, 0 < paid r ∧ paid r ≤ paid r) ∧ h ≤ paid 0 ∧ h ≤ paid 1 := by
  intro paid h
  have hbounds := nativeFirstGridBudget_bounds atlas blocks request common req pos guard hg
  have hspec := nativeFirstGridBudget_entrance atlas blocks request common req pos guard hg
  refine ⟨fun r ↦ ⟨(hbounds r).1, le_rfl⟩, ?_, ?_⟩
  · exact hspec.2.2.1.trans ((finiteExitCap_le_uniform atlas blocks paid guard hg 0).trans (min_le_left _ _))
  · exact hspec.2.2.2.1.trans ((finiteExitCap_le_uniform atlas blocks paid guard hg 1).trans (min_le_left _ _))

omit [CompactSpace M] in
/-- Atomic single-state observable extractor: at one failed state `(r, p)`,
derive both the `GridSecondForcingAt` witness (uniformly across all `DecidableEq`
instances on `idx`) and the `physical_metric_value_of_packet_failure` witness. -/
private theorem failure_state_analytic_observables [Fintype idx]
    {atlas : BufferedScalarAtlas idx n M} (cut : ∀ i z, |atlas.cutoff i z| ≤ 1)
    {blocks : PhysicalTransferBlocks atlas}
    (K fee : ℕ → Fin 4 → ℝ≥0)
    (prices : QuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
        (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)))
    {g : Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
    (smooth : ContMDiff IM IY ∞ Fstar)
    {c : idx → CriticalEmbedding.E n} {s : Pos} {hs : (s : ℝ) ≤ 1}
    {μ guard : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard) {budget : ℕ → ℝ}
    {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)}
    (std : PhysicalIterationStandard atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) r p)
    (entry : p.amplitude ≤ finiteExitCap atlas blocks budget guard hg r)
    (βr : ℝ) (nonneg : 0 ≤ βr) (fine : 2 * βr ≤ blockExponent r / 4096)
    (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ))
    (εr : Pos) (small : p.amplitude ≤ (demandValueEntry atlas r εr : ℝ))
    (slot : (εr : ℝ) ≤ (fee r 1 : ℝ))
    (missing : ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) r βr p) :
    (let site := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar
      smooth μ hμ hμ₁ r βr nonneg fine p windows.phase windows.wavelength
     let B := (demandValueAllowance atlas r εr : ℝ) * p.amplitude ^ (9 / 8 : ℝ)
     ∃ i z, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧
       B < ‖chartTensorField (site.chart i) site.demand.val z‖ ∧
       ∀ [DecidableEq idx], GridSecondForcingAt atlas c s site.demand i z B) ∧
    (let P := physicalTaylorMetricBounds atlas g
     let A := (originalDemandValueAllowance atlas r εr : ℝ) * p.amplitude ^ (17 / 8 : ℝ)
     let Fn := installedPosition Fstar p.position ((s : ℝ) * μ)
     ∃ i z v, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧ v ≠ 0 ∧
       A * ‖v‖ ^ 2 < |chartHistoryTensor g ((s : ℝ) * μ) Fn (atlas.nativeCharts c s i) z v v| ∧
       let y := c i + (s : ℝ) • z
       let x := (atlas.chart i).symm y
       let u := inverseChartTangent (atlas.chart i) y v
       let error := |originalResidual g Fn x u u| / g.inner x u u
       y ∈ tsupport (atlas.cutoff i) ∧ (atlas.nativeCharts c s i).symm z = x ∧
         u ≠ 0 ∧ 0 < g.inner x u u ∧
         μ ^ 2 * (A / (P.1 : ℝ) ^ 2) < error ∧ error ≤ ((P.2 : ℝ) ^ 2)⁻¹ * μ ^ 2 * p.amplitude) := by
  constructor
  · intro site B
    obtain ⟨i, z, inside, heavy⟩ :=
      PhysicalIterationStandard.taylor_value_of_packet_failure
        (ag := atlas) (blocks := blocks) (budget := budget) (hg := hg)
        K fee prices smooth hμ hμ₁ std entry βr nonneg fine windows εr small slot missing
    have nonnegB : 0 ≤ B :=
      mul_nonneg (demandValueAllowance atlas r εr).property.le (Real.rpow_nonneg p.positive.le _)
    refine ⟨i, z, inside, heavy, ?_⟩
    intro _
    exact grid_second_forcing_of_taylor_value atlas c s hs site.demand i z inside nonnegB heavy
  · exact PhysicalIterationStandard.physical_metric_value_of_packet_failure
      (ag := atlas) (blocks := blocks) (budget := budget) (hg := hg)
      cut K fee prices smooth hμ hμ₁ std entry βr nonneg fine windows εr small slot missing

omit [CompactSpace M] in
/-- Atomic single-state upgrade at the maximal run exponent `blockExponent r / 8192`:
from `¬ PhysicalQuarticPacketSolve ... r (maxPurchaseExponent r) p`, block every
purchase exponent `2 * β' ≤ blockExponent r / 4096` and every packet family's
observations across all widths, and obtain `GridSecondForcingAt` at every
admissible purchase exponent together with `physical_metric_value_of_packet_failure`. -/
private theorem max_exponent_failure_observables [Fintype idx]
    {atlas : BufferedScalarAtlas idx n M} (cut : ∀ i z, |atlas.cutoff i z| ≤ 1)
    {blocks : PhysicalTransferBlocks atlas}
    (K fee : ℕ → Fin 4 → ℝ≥0)
    (prices : QuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
        (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)))
    {g : Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
    (smooth : ContMDiff IM IY ∞ Fstar)
    {c : idx → CriticalEmbedding.E n} {s : Pos} {hs : (s : ℝ) ≤ 1}
    {μ guard : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard) {budget : ℕ → ℝ}
    {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)}
    (std : PhysicalIterationStandard atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) r p)
    (entry : p.amplitude ≤ finiteExitCap atlas blocks budget guard hg r)
    (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ))
    (εr : Pos) (small : p.amplitude ≤ (demandValueEntry atlas r εr : ℝ))
    (slot : (εr : ℝ) ≤ (fee r 1 : ℝ))
    (missing : ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s : ℝ) * μ)
      r (maxPurchaseExponent r) p) :
    (∀ β' : ℝ, 2 * β' ≤ blockExponent r / 4096 →
      ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) r β' p) ∧
    (∀ Q : QuarticPacketFamily n M,
      let ta := TransferAtlas.ofBufferedScalarAtlas atlas c s hs
      let d := originalTransferDemand g (installedPosition Fstar p.position ((s : ℝ) * μ))
        ((s : ℝ) * μ) p.amplitude
      let pair := smoothedCorrectionPair (blocks.block r).grade
        (p.width * p.amplitude ^ (blocks.block r).ε) ta.part ta.chart ta.cutoff p.position d
      ∃ i z, z ∈ atlas.observationSet c s i ∧
        ∀ β' : ℝ, 2 * β' ≤ blockExponent r / 4096 →
          ¬ Nonempty (QuarticPacketPrices Q pair.2
            (installedPosition Fstar pair.1 ((s : ℝ) * μ)) (ta.chart i) z (blocks.block r)
            (blocks.block (r + 1)).grade (Real.sqrt p.amplitude) ((s : ℝ) * μ) p.amplitude
            (p.amplitude ^ (blockExponent r + 2 * β')))) ∧
    (∀ (β' : ℝ) (hβ' : 0 ≤ β') (hf' : 2 * β' ≤ blockExponent r / 4096),
      let site := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar
        smooth μ hμ hμ₁ r β' hβ' hf' p windows.phase windows.wavelength
      let B := (demandValueAllowance atlas r εr : ℝ) * p.amplitude ^ (9 / 8 : ℝ)
      ∃ i z, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧
        B < ‖chartTensorField (site.chart i) site.demand.val z‖ ∧
        ∀ [DecidableEq idx], GridSecondForcingAt atlas c s site.demand i z B) ∧
    (let P := physicalTaylorMetricBounds atlas g
     let A := (originalDemandValueAllowance atlas r εr : ℝ) * p.amplitude ^ (17 / 8 : ℝ)
     let Fn := installedPosition Fstar p.position ((s : ℝ) * μ)
     ∃ i z v, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧ v ≠ 0 ∧
       A * ‖v‖ ^ 2 < |chartHistoryTensor g ((s : ℝ) * μ) Fn (atlas.nativeCharts c s i) z v v| ∧
       let y := c i + (s : ℝ) • z
       let x := (atlas.chart i).symm y
       let u := inverseChartTangent (atlas.chart i) y v
       let error := |originalResidual g Fn x u u| / g.inner x u u
       y ∈ tsupport (atlas.cutoff i) ∧ (atlas.nativeCharts c s i).symm z = x ∧
         u ≠ 0 ∧ 0 < g.inner x u u ∧
         μ ^ 2 * (A / (P.1 : ℝ) ^ 2) < error ∧ error ≤ ((P.2 : ℝ) ^ 2)⁻¹ * μ ^ 2 * p.amplitude) := by
  have allExp : ∀ β' : ℝ, 2 * β' ≤ blockExponent r / 4096 →
      ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar ((s : ℝ) * μ) r β' p :=
    fun β' hf' ↦ packet_failure_at_all_purchase_exponents missing β' hf'
  have metricObs :=
    (failure_state_analytic_observables cut K fee prices smooth hμ hμ₁ hg std entry
      (maxPurchaseExponent r) (maxPurchaseExponent_nonneg r) (maxPurchaseExponent_fine r)
      windows εr small slot missing).2
  refine ⟨allExp, fun Q ↦ packet_observation_blocked_at_all_widths missing Q, ?_, metricObs⟩
  intro β' hβ' hf'
  exact (failure_state_analytic_observables cut K fee prices smooth hμ hμ₁ hg std entry
    β' hβ' hf' windows εr small slot (allExp β' hf')).1

/-- Main Round 2 bridge (all purchase exponents blocked, all chart centers `c`,
all material windows `windows`, all admissible tails `tail`):
starting directly from `hn : 8 ≤ n` and `g : Draft.Metric n M`, elect a unit
buffered scalar atlas `atlas` and its `MaterialPhaseCollar` on
`(spatialObservedPriceGeometry atlas).window` BEFORE `guard`, `blocks`,
`request`, and `Fstar`; gate `request` by `demandValueEntry atlas r (ε r)`
BEFORE `Fstar` and `s`; and obtain either `∃ F, PrescribedMetricWitness g F`
or, at a single least failed positive state `(r, p)` on the same installation:
- `packet_failure_at_all_purchase_exponents` & `packet_observation_blocked_at_all_widths`,
- `GridSecondForcingAt` (for every admissible purchase exponent),
- `physical_metric_value_of_packet_failure`, and
- slope-independent constant-`3` `ForcingJet (order r)` on the full smoothing buffer `b`. -/
theorem original_metric_measured_failure_inputs_all_exponents
    (hn : 8 ≤ n) (g : Draft.Metric n M) :
    ∃ (I : Finset M) (atlas : BufferedScalarAtlas I n M),
      (∀ i z, |atlas.cutoff i z| ≤ 1) ∧
    ∃ (_collar : MaterialPhaseCollar atlas (spatialObservedPriceGeometry atlas).window)
      (reserve : ℝ), 0 < reserve ∧
    ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
    ∀ (order sourceOrder : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0) (ε : ℕ → Pos),
      (∀ r, (ε r : ℝ) ≤ (fee r 1 : ℝ)) →
    ∃ blocks : PhysicalTransferBlocks atlas,
      QuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
          (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
      (∀ r, CorrectionSourceObservation atlas (blocks.block r)
        (max (sourceOrder r) (blocks.block (r + 1)).grade)) ∧
    ∀ (request common : ℕ → ℝ), (∀ r, 0 < request r) → (∀ r, 0 < common r) →
    ∃ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r),
      (∀ r, request' r ≤ request r) ∧
      (∀ r, request' r ≤ (demandValueEntry atlas r (ε r) : ℝ)) ∧
      (∀ r, common' r ≤ common r) ∧
    ∀ (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (upper : ℝ), 0 < upper →
    ∃ (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar)
      (s : Pos), (s : ℝ) ≤ upper ∧ (s : ℝ) ≤ 1 ∧
      ((∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) ∨
       let β := maxPurchaseExponent
       let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
       let h := installedQuarticAmplitude atlas blocks paid guard hg
       let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
       let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
       let σ := (s : ℝ) * μ
       ∀ (c : I → CriticalEmbedding.E n), ∃ hs : (s : ℝ) ≤ 1,
       ∀ (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ)),
         let packet := ExecutedPacketFamily atlas c s hs blocks.block g Fstar σ β
         let weights := ExecutedQuarticWeights atlas c s hs blocks.block g Fstar σ K fee β
         ∃ (first : PhysicalIterationState (n := n) (M := M)) (W : Fin 4 → QuarticWeight n M),
           PricedQuarticWeights atlas c s hs blocks.block g Fstar σ 0 (β 0) start (K 0) (fee 0) W ∧
           PricedPacketFamily atlas c s hs blocks.block g Fstar σ 0 (β 0) start
             (QuarticPacketFamily.ofWeights W) ∧
           start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt h) ∧
           ∀ (tail : ℕ → ℝ), (∀ r, 0 < tail r ∧ tail r ≤ paid r) → h ≤ tail 0 → h ≤ tail 1 →
             ∃ adjusted : ℕ → ℝ, (∀ r, 0 < adjusted r ∧ adjusted r ≤ tail r) ∧
             (∀ r, r ≤ 1 → adjusted r = tail r) ∧
             let clipped := fun r ↦ min (min (adjusted r) (common' r)) h
             let cap := finiteExitCap atlas blocks clipped guard hg
             let sys := finiteExitSystem atlas c s hs blocks.block g Fstar σ β cap guard
             let trace := prescribedFirstEdge packet start first
             let eligible := fun r (p : PhysicalIterationState (n := n) (M := M)) ↦
               sys.Reached trace start r p ∧ sys.standard r p ∧
               p.amplitude ≤ h ^ (65 / 32 : ℝ) ∧ p.amplitude ≤ cap r ∧ ‖p.low atlas c s‖ < guard
             sys.raw 0 start first ∧
             passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) first ∧
             sys.Reached weights start 1 first ∧
             ∃ r p, 0 < r ∧ eligible r p ∧ sys.Reached packet start r p ∧
               (finiteExitSystem atlas c s hs blocks.block g Fstar σ β
                 (finiteExitCap atlas blocks adjusted guard hg) guard).Reached packet start r p ∧
               p.amplitude ≤ request r ∧ p.amplitude ≤ (demandValueEntry atlas r (ε r) : ℝ) ∧
               p.amplitude ≤ common r ∧ p.amplitude ≤ h ∧
               ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ r (β r) p ∧
               (∀ i, 0 < i → i < r → ∀ x, eligible i x →
                 PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ i (β i) x) ∧
               (∀ β' : ℝ, 2 * β' ≤ blockExponent r / 4096 →
                 ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ r β' p) ∧
               (∀ Q : QuarticPacketFamily n M,
                 let ta := TransferAtlas.ofBufferedScalarAtlas atlas c s hs
                 let d := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
                 let pair := smoothedCorrectionPair (blocks.block r).grade
                   (p.width * p.amplitude ^ (blocks.block r).ε) ta.part ta.chart ta.cutoff p.position d
                 ∃ i z, z ∈ atlas.observationSet c s i ∧
                   ∀ β' : ℝ, 2 * β' ≤ blockExponent r / 4096 →
                     ¬ Nonempty (QuarticPacketPrices Q pair.2
                       (installedPosition Fstar pair.1 σ) (ta.chart i) z (blocks.block r)
                       (blocks.block (r + 1)).grade (Real.sqrt p.amplitude) σ p.amplitude
                       (p.amplitude ^ (blockExponent r + 2 * β')))) ∧
               (∀ (β' : ℝ) (hβ' : 0 ≤ β') (hf' : 2 * β' ≤ blockExponent r / 4096),
                 let site' := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar
                   smooth μ hμ hμ₁ r β' hβ' hf' p windows.phase windows.wavelength
                 let B := (demandValueAllowance atlas r (ε r) : ℝ) * p.amplitude ^ (9 / 8 : ℝ)
                 ∃ i z, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧
                   B < ‖chartTensorField (site'.chart i) site'.demand.val z‖ ∧
                   ∀ [DecidableEq I], GridSecondForcingAt atlas c s site'.demand i z B) ∧
               (let P := physicalTaylorMetricBounds atlas g
                let A := (originalDemandValueAllowance atlas r (ε r) : ℝ) * p.amplitude ^ (17 / 8 : ℝ)
                let Fn := installedPosition Fstar p.position σ
                ∃ i z v, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧
                  v ≠ 0 ∧
                  A * ‖v‖ ^ 2 < |chartHistoryTensor g σ Fn (atlas.nativeCharts c s i) z v v| ∧
                  let y := c i + (s : ℝ) • z
                  let x := (atlas.chart i).symm y
                  let u := inverseChartTangent (atlas.chart i) y v
                  let error := |originalResidual g Fn x u u| / g.inner x u u
                  y ∈ tsupport (atlas.cutoff i) ∧ (atlas.nativeCharts c s i).symm z = x ∧
                    u ≠ 0 ∧ 0 < g.inner x u u ∧
                    μ ^ 2 * (A / (P.1 : ℝ) ^ 2) < error ∧
                    error ≤ ((P.2 : ℝ) ^ 2)⁻¹ * μ ^ 2 * p.amplitude) ∧
               let d := 33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640)
               let b := p.width * p.amplitude ^ (blocks.block r).ε
               Real.sqrt (p.amplitude ^ (blockExponent r)) ≤ d ∧ d ≤ b ∧ b ≤ 1 ∧
               let site := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar
                 smooth μ hμ hμ₁ r (β r) (maxPurchaseExponent_nonneg r) (maxPurchaseExponent_fine r)
                 p windows.phase windows.wavelength
               ∀ i : I, ∀ ell : Pos, (ell : ℝ) ≤ b →
                 let current := (site.scale : ℝ)⁻¹ •
                   (site.reference ∘ ((site.chart i).symm : CriticalEmbedding.E n → M))
                 let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
                 ForcingJet (order r) ell (site.chart i).target (site.obs i) Hessian 3 ∧
                 ∀ j, j + 1 ≤ order r →
                   ForcingJet j ell (site.chart i).target (site.obs i) (fderiv ℝ Hessian) 3 ∧
                   ∀ (center : CriticalEmbedding.E n) (body : Set (CriticalEmbedding.E n))
                     (radius : ℝ), (ell : ℝ) ≤ radius →
                     (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
                     (∀ y ∈ body, ‖y - center‖ ≤ radius) →
                     ForcingJet (j + 1) ell (site.chart i).target body
                       (Hessian - fun _ ↦ Hessian center) (3 * radius)) := by
  obtain ⟨I, atlas, cut, reserve, hres, atGuard⟩ :=
    original_metric_same_state_radial_failure_dichotomy hn g
  obtain ⟨collar⟩ := exists_materialPhaseCollar atlas
    (spatialObservedPriceGeometry atlas).window
    (spatialObservedPriceGeometry atlas).closed
    (spatialObservedPriceGeometry atlas).inside
  refine ⟨I, atlas, cut, collar, reserve, hres, ?_⟩
  intro guard hg inside order sourceOrder K fee ε hslot
  have hfee0 : 0 < (fee 0 1 : ℝ) := (ε 0).property.trans_le (hslot 0)
  obtain ⟨blocks, prices, sourceObs, atSchedules⟩ :=
    atGuard guard hg inside order sourceOrder K fee hfee0
  refine ⟨blocks, prices, sourceObs, ?_⟩
  intro request common req pos
  obtain ⟨hgatedPos, hgatedReq, hgatedEntry⟩ :=
    gated_request_schedule request (fun r ↦ (demandValueEntry atlas r (ε r) : ℝ))
      req (fun r ↦ (demandValueEntry atlas r (ε r)).property)
  let gated : ℕ → ℝ := fun r ↦ min (request r) (demandValueEntry atlas r (ε r) : ℝ)
  obtain ⟨request', common', req', pos', hreq'_le, hcomm'_le, atSlope⟩ :=
    atSchedules gated common hgatedPos pos
  refine ⟨request', common', req', pos',
    fun r ↦ (hreq'_le r).trans (hgatedReq r),
    fun r ↦ (hreq'_le r).trans (hgatedEntry r),
    hcomm'_le, ?_⟩
  intro μ hμ hμ₁ upper hupper
  obtain ⟨Fstar, smooth, s, hs_upper, hs₁, atBeta⟩ := atSlope μ hμ hμ₁ upper hupper
  refine ⟨Fstar, smooth, s, hs_upper, hs₁, ?_⟩
  rcases atBeta maxPurchaseExponent maxPurchaseExponent_nonneg maxPurchaseExponent_fine with
    hWitness | hFail
  · exact Or.inl hWitness
  · right
    intro β paid h spec start σ c
    obtain ⟨hs, atWin⟩ := hFail c
    refine ⟨hs, ?_⟩
    intro windows packet weights
    obtain ⟨first, W, hW, hP, hMove, atTail⟩ := atWin windows
    refine ⟨first, W, hW, hP, hMove, ?_⟩
    intro tail htail ht0 ht1
    obtain ⟨adjusted, hadj, hret, hraw, hpass, hreachW, r, p, hrpos, helig, hreachP, hreachAdj,
      hampGated, hampComm, hampH, hnoSolve, hmin, hd1, hd2, hb1, hjets⟩ :=
      atTail tail htail ht0 ht1
    refine ⟨adjusted, hadj, hret, ?_⟩
    intro clipped cap sys trace eligible
    have hampReq : p.amplitude ≤ request r := hampGated.trans (hgatedReq r)
    have hampEntry : p.amplitude ≤ (demandValueEntry atlas r (ε r) : ℝ) :=
      hampGated.trans (hgatedEntry r)
    obtain ⟨hAllExp, hAllWidths, hGridForcing, hMetricVal⟩ :=
      max_exponent_failure_observables cut K fee prices smooth hμ hμ₁ hg helig.2.1
        helig.2.2.2.1 windows (ε r) hampEntry (hslot r) hnoSolve
    exact ⟨hraw, hpass, hreachW, r, p, hrpos, helig, hreachP, hreachAdj,
      hampReq, hampEntry, hampComm, hampH, hnoSolve, hmin,
      hAllExp, hAllWidths, hGridForcing, hMetricVal, hd1, hd2, hb1, hjets⟩

/-- Arbitrary-schedule companion bridge: identical legal quantifier order
(`atlas` and `collar` before `blocks`; `demandValueEntry` gate before `Fstar`
and `s`), retaining an arbitrary caller-supplied admissible exponent schedule
`β : ℕ → ℝ` (`0 ≤ β r`, `2 * β r ≤ blockExponent r / 4096`) and blocking every
smaller purchase exponent `β' ≤ β r` alongside `GridSecondForcingAt`,
`physical_metric_value_of_packet_failure`, and constant-`3` `ForcingJet (order r)`. -/
theorem original_metric_measured_failure_inputs_at_schedule
    (hn : 8 ≤ n) (g : Draft.Metric n M) :
    ∃ (I : Finset M) (atlas : BufferedScalarAtlas I n M),
      (∀ i z, |atlas.cutoff i z| ≤ 1) ∧
    ∃ (_collar : MaterialPhaseCollar atlas (spatialObservedPriceGeometry atlas).window)
      (reserve : ℝ), 0 < reserve ∧
    ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
    ∀ (order sourceOrder : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0) (ε : ℕ → Pos),
      (∀ r, (ε r : ℝ) ≤ (fee r 1 : ℝ)) →
    ∃ blocks : PhysicalTransferBlocks atlas,
      QuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
          (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
      (∀ r, CorrectionSourceObservation atlas (blocks.block r)
        (max (sourceOrder r) (blocks.block (r + 1)).grade)) ∧
    ∀ (request common : ℕ → ℝ), (∀ r, 0 < request r) → (∀ r, 0 < common r) →
    ∃ (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r),
      (∀ r, request' r ≤ request r) ∧
      (∀ r, request' r ≤ (demandValueEntry atlas r (ε r) : ℝ)) ∧
      (∀ r, common' r ≤ common r) ∧
    ∀ (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (upper : ℝ), 0 < upper →
    ∃ (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar)
      (s : Pos), (s : ℝ) ≤ upper ∧ (s : ℝ) ≤ 1 ∧
    ∀ (β : ℕ → ℝ) (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2 * β r ≤ blockExponent r / 4096),
      (∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) ∨
      let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
      let h := installedQuarticAmplitude atlas blocks paid guard hg
      let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
      let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
      let σ := (s : ℝ) * μ
      ∀ (c : I → CriticalEmbedding.E n), ∃ hs : (s : ℝ) ≤ 1,
      ∀ (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ)),
        let packet := ExecutedPacketFamily atlas c s hs blocks.block g Fstar σ β
        let weights := ExecutedQuarticWeights atlas c s hs blocks.block g Fstar σ K fee β
        ∃ (first : PhysicalIterationState (n := n) (M := M)) (W : Fin 4 → QuarticWeight n M),
          PricedQuarticWeights atlas c s hs blocks.block g Fstar σ 0 (β 0) start (K 0) (fee 0) W ∧
          PricedPacketFamily atlas c s hs blocks.block g Fstar σ 0 (β 0) start
            (QuarticPacketFamily.ofWeights W) ∧
          start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt h) ∧
          ∀ (tail : ℕ → ℝ), (∀ r, 0 < tail r ∧ tail r ≤ paid r) → h ≤ tail 0 → h ≤ tail 1 →
            ∃ adjusted : ℕ → ℝ, (∀ r, 0 < adjusted r ∧ adjusted r ≤ tail r) ∧
            (∀ r, r ≤ 1 → adjusted r = tail r) ∧
            let clipped := fun r ↦ min (min (adjusted r) (common' r)) h
            let cap := finiteExitCap atlas blocks clipped guard hg
            let sys := finiteExitSystem atlas c s hs blocks.block g Fstar σ β cap guard
            let trace := prescribedFirstEdge packet start first
            let eligible := fun r (p : PhysicalIterationState (n := n) (M := M)) ↦
              sys.Reached trace start r p ∧ sys.standard r p ∧
              p.amplitude ≤ h ^ (65 / 32 : ℝ) ∧ p.amplitude ≤ cap r ∧ ‖p.low atlas c s‖ < guard
            sys.raw 0 start first ∧
            passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) first ∧
            sys.Reached weights start 1 first ∧
            ∃ r p, 0 < r ∧ eligible r p ∧ sys.Reached packet start r p ∧
              (finiteExitSystem atlas c s hs blocks.block g Fstar σ β
                (finiteExitCap atlas blocks adjusted guard hg) guard).Reached packet start r p ∧
              p.amplitude ≤ request r ∧ p.amplitude ≤ (demandValueEntry atlas r (ε r) : ℝ) ∧
              p.amplitude ≤ common r ∧ p.amplitude ≤ h ∧
              ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ r (β r) p ∧
              (∀ β' : ℝ, β' ≤ β r →
                ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ r β' p) ∧
              (∀ i, 0 < i → i < r → ∀ x, eligible i x →
                PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ i (β i) x) ∧
              let site := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar
                smooth μ hμ hμ₁ r (β r) (nonneg r) (fine r) p windows.phase windows.wavelength
              (let B := (demandValueAllowance atlas r (ε r) : ℝ) * p.amplitude ^ (9 / 8 : ℝ)
               ∃ i z, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧
                 B < ‖chartTensorField (site.chart i) site.demand.val z‖ ∧
                 ∀ [DecidableEq I], GridSecondForcingAt atlas c s site.demand i z B) ∧
              (let P := physicalTaylorMetricBounds atlas g
               let A := (originalDemandValueAllowance atlas r (ε r) : ℝ) * p.amplitude ^ (17 / 8 : ℝ)
               let Fn := installedPosition Fstar p.position σ
               ∃ i z v, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧
                 v ≠ 0 ∧
                 A * ‖v‖ ^ 2 < |chartHistoryTensor g σ Fn (atlas.nativeCharts c s i) z v v| ∧
                 let y := c i + (s : ℝ) • z
                 let x := (atlas.chart i).symm y
                 let u := inverseChartTangent (atlas.chart i) y v
                 let error := |originalResidual g Fn x u u| / g.inner x u u
                 y ∈ tsupport (atlas.cutoff i) ∧ (atlas.nativeCharts c s i).symm z = x ∧
                   u ≠ 0 ∧ 0 < g.inner x u u ∧
                   μ ^ 2 * (A / (P.1 : ℝ) ^ 2) < error ∧
                   error ≤ ((P.2 : ℝ) ^ 2)⁻¹ * μ ^ 2 * p.amplitude) ∧
              let d := 33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640)
              let b := p.width * p.amplitude ^ (blocks.block r).ε
              Real.sqrt (p.amplitude ^ (blockExponent r)) ≤ d ∧ d ≤ b ∧ b ≤ 1 ∧
              ∀ i : I, ∀ ell : Pos, (ell : ℝ) ≤ b →
                let current := (site.scale : ℝ)⁻¹ •
                  (site.reference ∘ ((site.chart i).symm : CriticalEmbedding.E n → M))
                let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
                ForcingJet (order r) ell (site.chart i).target (site.obs i) Hessian 3 ∧
                ∀ j, j + 1 ≤ order r →
                  ForcingJet j ell (site.chart i).target (site.obs i) (fderiv ℝ Hessian) 3 ∧
                  ∀ (center : CriticalEmbedding.E n) (body : Set (CriticalEmbedding.E n))
                    (radius : ℝ), (ell : ℝ) ≤ radius →
                    (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
                    (∀ y ∈ body, ‖y - center‖ ≤ radius) →
                    ForcingJet (j + 1) ell (site.chart i).target body
                      (Hessian - fun _ ↦ Hessian center) (3 * radius) := by
  obtain ⟨I, atlas, cut, reserve, hres, atGuard⟩ :=
    original_metric_same_state_radial_failure_dichotomy hn g
  obtain ⟨collar⟩ := exists_materialPhaseCollar atlas
    (spatialObservedPriceGeometry atlas).window
    (spatialObservedPriceGeometry atlas).closed
    (spatialObservedPriceGeometry atlas).inside
  refine ⟨I, atlas, cut, collar, reserve, hres, ?_⟩
  intro guard hg inside order sourceOrder K fee ε hslot
  have hfee0 : 0 < (fee 0 1 : ℝ) := (ε 0).property.trans_le (hslot 0)
  obtain ⟨blocks, prices, sourceObs, atSchedules⟩ :=
    atGuard guard hg inside order sourceOrder K fee hfee0
  refine ⟨blocks, prices, sourceObs, ?_⟩
  intro request common req pos
  obtain ⟨hgatedPos, hgatedReq, hgatedEntry⟩ :=
    gated_request_schedule request (fun r ↦ (demandValueEntry atlas r (ε r) : ℝ))
      req (fun r ↦ (demandValueEntry atlas r (ε r)).property)
  let gated : ℕ → ℝ := fun r ↦ min (request r) (demandValueEntry atlas r (ε r) : ℝ)
  obtain ⟨request', common', req', pos', hreq'_le, hcomm'_le, atSlope⟩ :=
    atSchedules gated common hgatedPos pos
  refine ⟨request', common', req', pos',
    fun r ↦ (hreq'_le r).trans (hgatedReq r),
    fun r ↦ (hreq'_le r).trans (hgatedEntry r),
    hcomm'_le, ?_⟩
  intro μ hμ hμ₁ upper hupper
  obtain ⟨Fstar, smooth, s, hs_upper, hs₁, atBeta⟩ := atSlope μ hμ hμ₁ upper hupper
  refine ⟨Fstar, smooth, s, hs_upper, hs₁, ?_⟩
  intro β nonneg fine
  rcases atBeta β nonneg fine with hWitness | hFail
  · exact Or.inl hWitness
  · right
    intro paid h spec start σ c
    obtain ⟨hs, atWin⟩ := hFail c
    refine ⟨hs, ?_⟩
    intro windows packet weights
    obtain ⟨first, W, hW, hP, hMove, atTail⟩ := atWin windows
    refine ⟨first, W, hW, hP, hMove, ?_⟩
    intro tail htail ht0 ht1
    obtain ⟨adjusted, hadj, hret, hraw, hpass, hreachW, r, p, hrpos, helig, hreachP, hreachAdj,
      hampGated, hampComm, hampH, hnoSolve, hmin, hd1, hd2, hb1, hjets⟩ :=
      atTail tail htail ht0 ht1
    refine ⟨adjusted, hadj, hret, ?_⟩
    intro clipped cap sys trace eligible
    have hampReq : p.amplitude ≤ request r := hampGated.trans (hgatedReq r)
    have hampEntry : p.amplitude ≤ (demandValueEntry atlas r (ε r) : ℝ) :=
      hampGated.trans (hgatedEntry r)
    have hSmaller : ∀ β' : ℝ, β' ≤ β r →
        ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ r β' p := by
      rintro β' hle ⟨Q, hQ⟩
      have hQ' : PricedPacketFamily atlas c s hs blocks.block g Fstar σ r β' p Q := hQ
      exact hnoSolve ⟨Q, hQ'.at_larger_exponent hle⟩
    obtain ⟨hGridForcing, hMetricVal⟩ :=
      failure_state_analytic_observables cut K fee prices smooth hμ hμ₁ hg helig.2.1
        helig.2.2.2.1 (β r) (nonneg r) (fine r) windows (ε r) hampEntry (hslot r) hnoSolve
    exact ⟨hraw, hpass, hreachW, r, p, hrpos, helig, hreachP, hreachAdj,
      hampReq, hampEntry, hampComm, hampH, hnoSolve, hSmaller, hmin,
      hGridForcing, hMetricVal, hd1, hd2, hb1, hjets⟩

/-- One-shot instantiated Round 2 dichotomy (fixing `guard = reserve`, `μ = 1`,
`upper = 1`, `c = 0`, `windows = observedFeedbackMaterialWindows atlas` whose
geometry is literally `spatialObservedPriceGeometry atlas` matching `collar`,
`tail = paid`, and `β = maxPurchaseExponent`):
for every pre-chosen `(order, sourceOrder, K, fee, ε, request, common)`, either
`∃ F, PrescribedMetricWitness g F`, or there exists a concrete least failed
positive state `(r, p)` on the same installation carrying all five downstream
analytic observables `(a)–(e)` simultaneously. -/
theorem original_metric_instantiated_failure_inputs_dichotomy
    (hn : 8 ≤ n) (g : Draft.Metric n M) :
    ∃ (I : Finset M) (atlas : BufferedScalarAtlas I n M),
      (∀ i z, |atlas.cutoff i z| ≤ 1) ∧
    ∃ (_collar : MaterialPhaseCollar atlas (spatialObservedPriceGeometry atlas).window)
      (guard : ℝ) (hg : 0 < guard),
    ∀ (order sourceOrder : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0) (ε : ℕ → Pos),
      (∀ r, (ε r : ℝ) ≤ (fee r 1 : ℝ)) →
    ∀ (request common : ℕ → ℝ), (∀ r, 0 < request r) → (∀ r, 0 < common r) →
      (∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) ∨
      ∃ (blocks : PhysicalTransferBlocks atlas)
        (request' common' : ℕ → ℝ) (req' : ∀ r, 0 < request' r) (pos' : ∀ r, 0 < common' r)
        (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar)
        (s : Pos) (hs : (s : ℝ) ≤ 1),
        QuarticBlockPrices blocks
          (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
            (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        (∀ r, CorrectionSourceObservation atlas (blocks.block r)
          (max (sourceOrder r) (blocks.block (r + 1)).grade)) ∧
        let β := maxPurchaseExponent
        let c : I → CriticalEmbedding.E n := fun _ ↦ 0
        let windows := observedFeedbackMaterialWindows atlas
        let paid := nativeFirstGridBudget atlas blocks request' common' guard hg
        let h := installedQuarticAmplitude atlas blocks paid guard hg
        let spec := nativeFirstGridBudget_entrance atlas blocks request' common' req' pos' guard hg
        let start := PhysicalIterationState.first (n := n) (M := M) h spec.1 spec.2.1
        let σ := (s : ℝ) * 1
        let packet := ExecutedPacketFamily atlas c s hs blocks.block g Fstar σ β
        ∃ (first : PhysicalIterationState (n := n) (M := M)) (W : Fin 4 → QuarticWeight n M)
          (adjusted : ℕ → ℝ),
          (∀ r, 0 < adjusted r ∧ adjusted r ≤ paid r) ∧
          (∀ r, r ≤ 1 → adjusted r = paid r) ∧
          PricedQuarticWeights atlas c s hs blocks.block g Fstar σ 0 (β 0) start (K 0) (fee 0) W ∧
          PricedPacketFamily atlas c s hs blocks.block g Fstar σ 0 (β 0) start
            (QuarticPacketFamily.ofWeights W) ∧
          start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt h) ∧
          let clipped := fun r ↦ min (min (adjusted r) (common' r)) h
          let cap := finiteExitCap atlas blocks clipped guard hg
          let sys := finiteExitSystem atlas c s hs blocks.block g Fstar σ β cap guard
          let trace := prescribedFirstEdge packet start first
          let eligible := fun r (p : PhysicalIterationState (n := n) (M := M)) ↦
            sys.Reached trace start r p ∧ sys.standard r p ∧
            p.amplitude ≤ h ^ (65 / 32 : ℝ) ∧ p.amplitude ≤ cap r ∧ ‖p.low atlas c s‖ < guard
          ∃ r p, 0 < r ∧ eligible r p ∧ sys.Reached packet start r p ∧
            (finiteExitSystem atlas c s hs blocks.block g Fstar σ β
              (finiteExitCap atlas blocks adjusted guard hg) guard).Reached packet start r p ∧
            p.amplitude ≤ request r ∧ p.amplitude ≤ (demandValueEntry atlas r (ε r) : ℝ) ∧
            p.amplitude ≤ common r ∧ p.amplitude ≤ h ∧
            ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ r (β r) p ∧
            (∀ i, 0 < i → i < r → ∀ x, eligible i x →
              PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ i (β i) x) ∧
            (∀ β' : ℝ, 2 * β' ≤ blockExponent r / 4096 →
              ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ r β' p) ∧
            (∀ Q : QuarticPacketFamily n M,
              let ta := TransferAtlas.ofBufferedScalarAtlas atlas c s hs
              let d := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
              let pair := smoothedCorrectionPair (blocks.block r).grade
                (p.width * p.amplitude ^ (blocks.block r).ε) ta.part ta.chart ta.cutoff p.position d
              ∃ i z, z ∈ atlas.observationSet c s i ∧
                ∀ β' : ℝ, 2 * β' ≤ blockExponent r / 4096 →
                  ¬ Nonempty (QuarticPacketPrices Q pair.2
                    (installedPosition Fstar pair.1 σ) (ta.chart i) z (blocks.block r)
                    (blocks.block (r + 1)).grade (Real.sqrt p.amplitude) σ p.amplitude
                    (p.amplitude ^ (blockExponent r + 2 * β')))) ∧
            (∀ (β' : ℝ) (hβ' : 0 ≤ β') (hf' : 2 * β' ≤ blockExponent r / 4096),
              let site' := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar
                smooth 1 zero_lt_one le_rfl r β' hβ' hf' p windows.phase windows.wavelength
              let B := (demandValueAllowance atlas r (ε r) : ℝ) * p.amplitude ^ (9 / 8 : ℝ)
              ∃ i z, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧
                B < ‖chartTensorField (site'.chart i) site'.demand.val z‖ ∧
                ∀ [DecidableEq I], GridSecondForcingAt atlas c s site'.demand i z B) ∧
            (let P := physicalTaylorMetricBounds atlas g
             let A := (originalDemandValueAllowance atlas r (ε r) : ℝ) * p.amplitude ^ (17 / 8 : ℝ)
             let Fn := installedPosition Fstar p.position σ
             ∃ i z v, z ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧
               v ≠ 0 ∧
               A * ‖v‖ ^ 2 < |chartHistoryTensor g σ Fn (atlas.nativeCharts c s i) z v v| ∧
               let y := c i + (s : ℝ) • z
               let x := (atlas.chart i).symm y
               let u := inverseChartTangent (atlas.chart i) y v
               let error := |originalResidual g Fn x u u| / g.inner x u u
               y ∈ tsupport (atlas.cutoff i) ∧ (atlas.nativeCharts c s i).symm z = x ∧
                 u ≠ 0 ∧ 0 < g.inner x u u ∧
                 1 ^ 2 * (A / (P.1 : ℝ) ^ 2) < error ∧
                 error ≤ ((P.2 : ℝ) ^ 2)⁻¹ * 1 ^ 2 * p.amplitude) ∧
            let d := 33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640)
            let b := p.width * p.amplitude ^ (blocks.block r).ε
            Real.sqrt (p.amplitude ^ (blockExponent r)) ≤ d ∧ d ≤ b ∧ b ≤ 1 ∧
            let site := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar
              smooth 1 zero_lt_one le_rfl r (β r) (maxPurchaseExponent_nonneg r)
              (maxPurchaseExponent_fine r) p windows.phase windows.wavelength
            ∀ i : I, ∀ ell : Pos, (ell : ℝ) ≤ b →
              let current := (site.scale : ℝ)⁻¹ •
                (site.reference ∘ ((site.chart i).symm : CriticalEmbedding.E n → M))
              let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
              ForcingJet (order r) ell (site.chart i).target (site.obs i) Hessian 3 ∧
              ∀ j, j + 1 ≤ order r →
                ForcingJet j ell (site.chart i).target (site.obs i) (fderiv ℝ Hessian) 3 ∧
                ∀ (center : CriticalEmbedding.E n) (body : Set (CriticalEmbedding.E n))
                  (radius : ℝ), (ell : ℝ) ≤ radius →
                  (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
                  (∀ y ∈ body, ‖y - center‖ ≤ radius) →
                  ForcingJet (j + 1) ell (site.chart i).target body
                    (Hessian - fun _ ↦ Hessian center) (3 * radius) := by
  obtain ⟨I, atlas, cut, collar, reserve, hres, atGuard⟩ :=
    original_metric_measured_failure_inputs_all_exponents hn g
  refine ⟨I, atlas, cut, collar, reserve, hres, ?_⟩
  intro order sourceOrder K fee ε hslot request common req pos
  obtain ⟨blocks, prices, sourceObs, atSchedules⟩ :=
    atGuard reserve hres le_rfl order sourceOrder K fee ε hslot
  obtain ⟨request', common', req', pos', _, _, _, atSlope⟩ := atSchedules request common req pos
  obtain ⟨Fstar, smooth, s, _, _, hDich⟩ := atSlope 1 zero_lt_one le_rfl 1 zero_lt_one
  rcases hDich with hWitness | hFail
  · exact Or.inl hWitness
  · right
    obtain ⟨hs, atWin⟩ := hFail (fun _ ↦ 0)
    obtain ⟨first, W, hW, hP, hMove, atTail⟩ := atWin (observedFeedbackMaterialWindows atlas)
    obtain ⟨htail, ht0, ht1⟩ :=
      paid_admissible_tail atlas blocks request' common' req' pos' reserve hres
    obtain ⟨adjusted, hadj, hret, _, _, _, r, p, hrpos, helig, hreachP, hreachAdj,
      hampReq, hampEntry, hampComm, hampH, hnoSolve, hmin,
      hAllExp, hAllWidths, hGridForcing, hMetricVal, hd1, hd2, hb1, hjets⟩ :=
      atTail _ htail ht0 ht1
    exact ⟨blocks, request', common', req', pos', Fstar, smooth, s, hs, prices, sourceObs,
      first, W, adjusted, hadj, hret, hW, hP, hMove, r, p, hrpos, helig, hreachP, hreachAdj,
      hampReq, hampEntry, hampComm, hampH, hnoSolve, hmin,
      hAllExp, hAllWidths, hGridForcing, hMetricVal, hd1, hd2, hb1, hjets⟩

#print axioms maxPurchaseExponent
#print axioms maxPurchaseExponent_nonneg
#print axioms maxPurchaseExponent_fine
#print axioms observedFeedbackMaterialWindows
#print axioms original_metric_measured_failure_inputs_all_exponents
#print axioms original_metric_measured_failure_inputs_at_schedule
#print axioms original_metric_instantiated_failure_inputs_dichotomy

end CriticalEmbedding.Endpoint
end
