import CriticalEmbedding.Coefficients.NativePrepaidFeedbackSeries
import CriticalEmbedding.Endpoint.NativePrescribedBlockRun
import CriticalEmbedding.Endpoint.NativeTightenedEntrance
import CriticalEmbedding.Endpoint.ImmersedWeightEndpoint

/-!
# The measured graph on the actual finite exit system

Choose a common height allowance before selecting blocks, and pay the
first common grid before measuring the initial amplitude.  The terminal
run may then use a strictly tighter analytic sequence, including at zero.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing
  Installation Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {«ι» : Type*} [Fintype «ι»]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

variable {A : BufferedScalarAtlas «ι» n M} {g : Draft.Metric n M}
  {h₇ : 7 ≤ n} {cb db : ℝ}

/-- Both the recorded evaluator and the continuation on prescribed
blocks are paid before choosing the first block. -/
def nativeCommonHeightGuard (g : Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
    (cut : ∀ i z, |A.cutoff i z| ≤ 1) (h₇ : 7 ≤ n) {cb db : ℝ}
    (hcb : 0 < cb) (hdb : 0 < db) (radius : ℝ) : ℝ :=
  let project := criticalHeightReadout n h₇
  let recorded := (exists_uniform_waveform_priced_evaluator g g A cut).choose_spec.2
    project (half_pos hcb) (half_pos hdb)
  let ordinary := (exists_native_prescribed_block_run g g A cut).choose_spec.2
    project (half_pos hcb) (half_pos hdb)
  min radius (min recorded.choose ordinary.choose)

theorem nativeCommonHeightGuard_spec (g : Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
    (cut : ∀ i z, |A.cutoff i z| ≤ 1) (h₇ : 7 ≤ n) {cb db : ℝ}
    (hcb : 0 < cb) (hdb : 0 < db) {radius : ℝ} (hr : 0 < radius) :
    let project := criticalHeightReadout n h₇
    let recorded := (exists_uniform_waveform_priced_evaluator g g A cut).choose_spec.2
      project (half_pos hcb) (half_pos hdb)
    let ordinary := (exists_native_prescribed_block_run g g A cut).choose_spec.2
      project (half_pos hcb) (half_pos hdb)
    let guard := nativeCommonHeightGuard g A cut h₇ hcb hdb radius
    0 < guard ∧ guard ≤ radius ∧ guard ≤ recorded.choose ∧ guard ≤ ordinary.choose := by
  intro project recorded ordinary guard
  exact ⟨lt_min hr (lt_min recorded.choose_spec.1 ordinary.choose_spec.1),min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩

/-- Only the first grid has to be known when ordering the original chart
measurement. Other requests are unchanged, even if the first one shrinks. -/
def nativeGridRequest (request : ℕ → ℝ) (first : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then min (request r) first else request r

theorem nativeGridRequest_pos {request : ℕ → ℝ} {first : ℝ}
    (req : ∀ r, 0 < request r) (paid : 0 < first) :
    ∀ r, 0 < nativeGridRequest request first r := by
  intro r
  dsimp only [nativeGridRequest]
  split
  · exact lt_min (req r) paid
  · exact req r

/-- The first grid can be paid before either the measured graph or its
future refinement is supplied. Positivity of the grid alone would not
bound an amplitude measured using an unrelated request. -/
theorem installedAmplitude_le_preordered_grid (A : BufferedScalarAtlas «ι» n M)
    (B : PhysicalTransferBlocks A) (guard : ℝ) (hg : 0 < guard)
    (request : ℕ → ℝ) (first metric : ℝ) :
    let initial := weightInitialAllowance (nativeGridRequest request first) metric
    installedQuarticAmplitude A B initial guard hg ≤ first := by
  intro initial
  have paid := (installedQuarticAmplitude_tighter_iff A B initial initial guard hg le_rfl).mp rfl
  have top : nativeGridRequest request first 0 = min (request 0) first := if_pos rfl
  have metricBound : initial 0 ≤ nativeGridRequest request first 0 := min_le_left _ _
  exact (paid.trans metricBound).trans (top.le.trans (min_le_right _ _))

/-- Execute the continuation of the actual measured graph. The new cap
only has to admit the measured amplitude. In particular its zeroth slot
need not equal the original request or the original metric allowance. -/
theorem EmbeddedMetricStart.prescribed_block_result
    {B : PhysicalTransferBlocks A} {guard μ : ℝ} {hg : 0 < guard}
    {initial : ℕ → ℝ} {positive : ∀ r, 0 < initial r}
    {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)}
    {F : M → CriticalEmbedding.E (criticalDim n)} {s : {r : ℝ // 0 < r}}
    {comparison velocity : ℕ → ℝ≥0}
    (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=initial)
      (hα:=positive) (guard:=guard) (hg:=hg) height cb db F s μ)
    (cut : ∀ i z, |A.cutoff i z| ≤ 1) (hcb : 0 < cb) (hdb : 0 < db)
    (within : guard ≤ ((exists_native_prescribed_block_run g g A cut).choose_spec.2
      (criticalHeightReadout n h₇) (half_pos hcb) (half_pos hdb)).choose)
    (observed : ObservedQuarticBlockPrices B comparison velocity)
    (c : «ι» → CriticalEmbedding.E n) (hs : (s : ℝ) ≤ 1) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (analytic β : ℕ → ℝ) (paid : ∀ r, 0 < analytic r)
    (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (entry : installedQuarticAmplitude A B initial guard hg ≤ finiteExitCap A B analytic guard hg 0)
    (returns : QuarticReturnAvailable A c s hs B.block g F ((s : ℝ)*μ) β
      (finiteExitCap A B analytic guard hg) guard) :
    let h := installedQuarticAmplitude A B initial guard hg
    let spec := installedQuarticAmplitude_spec A B initial positive guard hg
    FixedScaleQuarticResult A B.block g F c s hs μ β
      (finiteExitCap A B analytic guard hg) guard h spec.1 spec.2.1 := by
  intro h spec
  have start := installed.entrance_at_amplitude c hs spec.1 spec.2.1 le_rfl entry
  have run := ((exists_native_prescribed_block_run g g A cut).choose_spec.2
    (criticalHeightReadout n h₇) (half_pos hcb) (half_pos hdb)).choose_spec.2.2.2
  exact run B (fun r ↦ (observed.prices r).1) (fun r ↦ (observed.prices r).2.1)
    guard hg within analytic β paid nonneg fine F installed.1 c s hs (observed.observe c s hs)
    μ hμ hμ₁ h spec.1 spec.2.1 start.1 entry returns installed.2.2.1

#print axioms nativeCommonHeightGuard_spec
#print axioms nativeGridRequest_pos
#print axioms installedAmplitude_le_preordered_grid
#print axioms EmbeddedMetricStart.prescribed_block_result

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
