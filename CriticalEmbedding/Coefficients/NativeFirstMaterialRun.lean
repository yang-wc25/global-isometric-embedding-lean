import CriticalEmbedding.Coefficients.NativeInstalledBlockRun
import CriticalEmbedding.Coefficients.NativeTerminalWeightPrices
import CriticalEmbedding.Convergence.NativeRadialGridPurchase
import CriticalEmbedding.Endpoint.NativeFirstPassRun
import CriticalEmbedding.Feedback.FirstInstallationAccuracy

/-!
# The first paid exit of the installed material run

The height guard works for every subsequent grid. The metric allowance,
two early material entries and price of the next analytic entrance are
fixed before the measured installation. A failure after that exit
excludes all three physical purchases at one and the same positive block.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing
  Installation Correction.Phase1 Convergence.TerminalMaterialBlockPrices

variable {κ «ι» J S V M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

/-- Intersect the unmodified metric allowance with all the material
entries and pay the first advance. Passing this request through the
installed metric minimum again preserves the entire sequence. -/
theorem native_first_paid_allowance
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (request common : ℕ → ℝ) (req : ∀ k, 0 < request k) (pos : ∀ k, 0 < common k)
    (metric guard : ℝ) (mpos : 0 < metric) (hg : 0 < guard) :
    let paid := nativeFirstGridBudget A B (weightInitialAllowance request metric) common guard hg
    weightInitialAllowance paid metric = paid ∧
      ∀ k, 0 < paid k ∧ paid k ≤ request k ∧ paid k ≤ metric ∧ paid k ≤ common k := by
  intro paid
  have bounded := nativeFirstGridBudget_bounds A B (weightInitialAllowance request metric) common
    (weightInitialAllowance_pos req mpos) pos guard hg
  have fit (k : ℕ) : paid k ≤ metric := (bounded k).2.1.trans (min_le_right _ _)
  refine ⟨funext (fun k ↦ min_eq_left (fit k)), ?_⟩
  exact fun k ↦ ⟨(bounded k).1, (bounded k).2.1.trans (min_le_left _ _), fit k, (bounded k).2.2⟩

variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (u : Module.Basis J ℝ V) (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)

private theorem early_error_covers_mean (R : MixedInverseRates) (rates : MixedStageRates)
    (m depth degree : ℕ) (price : ℝ≥0) :
    (rates.meanError : ℝ) ≤
      (earlyMixedPrice (κ:=κ) (q:=q) j β u A windows R rates m depth degree price).2 := by
  let reduced := {rates with meanError := 0}
  have nonneg := (earlyMixedPrice_nonneg (κ:=κ) (q:=q) j β u A windows R reduced
    m depth degree price.property).2
  have split : (earlyMixedPrice (κ:=κ) (q:=q) j β u A windows R rates m depth degree price).2 =
      (rates.meanError : ℝ) +
        (earlyMixedPrice (κ:=κ) (q:=q) j β u A windows R reduced m depth degree price).2 := by
    simp only [earlyMixedPrice, reduced, NNReal.coe_zero, zero_add]
  rw [split]
  exact le_add_of_nonneg_right nonneg

/-- In particular the mean error reserved for the first non-primary
slot belongs to the actual four-entry comparison bill. -/
theorem native_weight_error_covers_mean (r : ℕ) (T : TerminalMaterialBlockPrices) (i : Fin 3) :
    (T.bills.meanError i : ℝ) ≤
      (nativeWeightError (κ:=κ) (q:=q) j β u A windows r T i.succ : ℝ) :=
  early_error_covers_mean (κ:=κ) (q:=q) j β u A windows (nativeRates u T i).buffered
    (nativeStageRates (κ:=κ) (q:=q) j β u A windows r T i)
    (quarticFeedbackBase (T.nativeOrder r) (nativeGridFeedbackDepth n r) i)
    (nativeGridFeedbackDepth n r) (i.val+2) T.bills.primaryCount.coefficient

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {B : PhysicalTransferBlocks A} {c : «ι» → CriticalEmbedding.E n} {s : {a : ℝ // 0 < a}} {hs : (s : ℝ) ≤ 1}
  {g : Draft.Metric n M} {F : M → CriticalEmbedding.E (criticalDim n)} {μ : ℝ}
  {p : PhysicalIterationState (n:=n) (M:=M)}

/-- Materials read on the terminal geometry, on the factory's actual
mesh, or on the purchased radial mesh with its own finite stencil. -/
def FirstRunMaterialReadings
    (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
    (r : ℕ) (T : TerminalMaterialBlockPrices)
    (exp : (B.block r).ε = blockExponent r / 2048)
    (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F) (hμ : 0 < μ) (unit : μ ≤ 1)
    (std : PhysicalIterationStandard A c s hs B.block g F ((s:ℝ)*μ) r p)
    (small : p.amplitude ≤ nativeCommonCap (κ:=κ) (q:=q) j β u A windows r T) : Prop :=
  let par := nativeSampling (κ:=κ) (q:=q) j β u A windows r T
  let base := physicalMixedSite A windows c s hs (B.block r) g F smooth μ hμ unit
    r par.β par.beta_pos.le par.fine_width p
    (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
  (PhysicalIterationStandard.TerminalFourthSourceSupply (κ:=κ) (q:=q) (j:=j) (β:=β) (u:=u)
    (inverse:=T.inverse) (kernel:=T.kernel) (cost:=T.bills) (terminalRow:=T.row)
    (base:=base) (m:=T.nativeOrder r) std rfl exp small rfl carry
    (Convergence.Checks.outputGrade (blockExponent (r+1))) T.primaryMove T.primaryError ∨
  PhysicalIterationStandard.MaterialFactorySupply (κ:=κ) (q:=q) (j:=j) (β:=β) (u:=u)
    (inverse:=T.inverse) (kernel:=T.kernel) (cost:=T.bills) (terminalRow:=T.row)
    (base:=base) (m:=T.nativeOrder r) std
    (Convergence.Checks.outputGrade (blockExponent (r+1))) T.primaryMove T.primaryError) ∨
  ∃ (phase : κ → M → ℝ) (wave : κ → ℝ) (origin : «ι» → X),
    let b := base.nativeRadialMesh r
    let box := (exists_gridStencil_truncation A c s origin b).choose
    MaterialFactoryRunReadings (q:=q) j β u (fun i ↦ (T.nativeRows i).1)
      (fun i ↦ (T.nativeRows i).2) T.bills base phase wave r (T.nativeOrder r) origin b box
      (Convergence.Checks.outputGrade (blockExponent (r+1))) T.primaryMove T.primaryError

theorem first_run_priced_weights
    (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
    (r : ℕ) (T : TerminalMaterialBlockPrices)
    (exp : (B.block r).ε = blockExponent r / 2048)
    (grade : (B.block (r+1)).grade = Convergence.Checks.outputGrade (blockExponent (r+1)))
    (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F) (hμ : 0 < μ) (unit : μ ≤ 1)
    (std : PhysicalIterationStandard A c s hs B.block g F ((s:ℝ)*μ) r p)
    (small : p.amplitude ≤ nativeCommonCap (κ:=κ) (q:=q) j β u A windows r T)
    (read : FirstRunMaterialReadings (κ:=κ) (q:=q) j β u A windows (B:=B)
      (c:=c) (s:=s) (hs:=hs) (g:=g) (F:=F) (μ:=μ) (p:=p)
      carry r T exp smooth hμ unit std small) :
    ∃ W, PricedQuarticWeights A c s hs B.block g F ((s:ℝ)*μ) r
      (nativeSampling (κ:=κ) (q:=q) j β u A windows r T).β p
      (nativeWeightMove (κ:=κ) (q:=q) j β u A windows r T)
      (nativeWeightError (κ:=κ) (q:=q) j β u A windows r T) W := by
  let par := nativeSampling (κ:=κ) (q:=q) j β u A windows r T
  let base := physicalMixedSite A windows c s hs (B.block r) g F smooth μ hμ unit
    r par.β par.beta_pos.le par.fine_width p
    (fun (_ : «ι») (_ : κ) (_ : X) ↦ 0) (fun _ _ ↦ 1)
  rcases read with material | radial
  · exact nativeWeightsOfTerminalMaterial (κ:=κ) (q:=q) j β u A windows (B:=B)
      (c:=c) (s:=s) (hs:=hs) (g:=g) (F:=F) (μ:=μ) (p:=p)
      carry r T exp grade smooth hμ unit std small material
  · obtain ⟨phase,wave,U,second,third,fourth,_,primary⟩ :=
      PhysicalIterationStandard.native_radial_paid (κ:=κ) (q:=q)
        (j:=j) (β:=β) (u:=u) (inverse:=fun i ↦ (T.nativeRows i).1)
        (kernel:=fun i ↦ (T.nativeRows i).2) (cost:=T.bills)
        (base:=base) (m:=T.nativeOrder r)
        (out:=Convergence.Checks.outputGrade (blockExponent (r+1)))
        (K:=T.primaryMove) (E₀:=T.primaryError) std rfl exp small rfl carry radial
    exact ⟨![U.weight,second.output.weight,third.output.weight,fourth.output.weight],
      nativeStageWeightPrices (κ:=κ) (q:=q) j β u A windows (B:=B)
        (c:=c) (s:=s) (hs:=hs) (g:=g) (F:=F) (μ:=μ) (p:=p)
        r T grade smooth hμ unit phase wave U second third fourth primary⟩

section FirstAccuracy

private local instance (priority := 2100) firstRunFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

/-- Erase the second application of the metric cap in the installation
receipt. The positivity witnesses travel with the very same request. -/
theorem EmbeddedMetricStart.transport_request
    {h₇ : 7 ≤ n} {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)}
    {cb db guard : ℝ} {hg : 0 < guard} {outer fine : ℕ → ℝ}
    {outerPos : ∀ k, 0 < outer k} {finePos : ∀ k, 0 < fine k}
    (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=outer)
      (hα:=outerPos) (guard:=guard) (hg:=hg) height cb db F s μ)
    (same : outer = fine) :
    EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=fine)
      (hα:=finePos) (guard:=guard) (hg:=hg) height cb db F s μ := by
  subst outer
  exact installed

/-- Read the measured installation at its intended first amplitude.
The embedded map, collars, scale and physical projection are unchanged.
The smaller original residual is retained in every normalized chart jet. -/
theorem EmbeddedMetricStart.replay_first_grid
    {h₇ : 7 ≤ n} {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)}
    {cb db guard : ℝ} {hg : 0 < guard} {fine paid : ℕ → ℝ} {finePos : ∀ k, 0 < fine k}
    (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=fine)
      (hα:=finePos) (guard:=guard) (hg:=hg) height cb db F s μ)
    (paidPos : ∀ k, 0 < paid k)
    (closer : installedQuarticAmplitude A B fine guard hg ≤ installedQuarticAmplitude A B paid guard hg) :
    EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=paid)
      (hα:=paidPos) (guard:=guard) (hg:=hg) height cb db F s μ ∧
    let t := installedQuarticAmplitude A B fine guard hg
    let h := installedQuarticAmplitude A B paid guard hg
    ∀ c i y, y ∈ A.observationSet c s i → ∀ k ≤ (B.block 0).grade,
      ‖iteratedFDeriv ℝ k (chartTensorField (A.nativeCharts c s i)
        (originalTransferDemand g F ((s:ℝ)*μ) h).val) y‖ ≤ t/h := by
  let h := installedQuarticAmplitude A B paid guard hg
  have spec := installedQuarticAmplitude_spec A B paid paidPos guard hg
  constructor
  · refine ⟨installed.1,installed.2.1,installed.2.2.1,installed.2.2.2.1,?_⟩
    intro c
    obtain ⟨hs,jets,_,elliptic,_,low⟩ := installed.2.2.2.2 c
    have start := (first_entrance_at_outer_accuracy (atlas:=A) (blocks:=B) (c:=c)
      (g:=g) (μ:=μ) (initial:=paid) hs installed.1 paidPos hg closer jets).1
    refine ⟨hs,fun i y hy k hk ↦ (jets i y hy k hk).trans closer,start,elliptic,
      PhysicalIterationState.first_low A c s h spec.1 spec.2.1,?_⟩
    -- Both initial positions are the zero map, independent of amplitude.
    exact low
  · intro t hOuter c
    obtain ⟨hs,jets,_⟩ := installed.2.2.2.2 c
    exact (first_entrance_at_outer_accuracy (atlas:=A) (blocks:=B) (c:=c)
      (g:=g) (μ:=μ) (initial:=paid) hs installed.1 paidPos hg closer jets).2

/-- Pay the height reserve before the price book and the blocks.
The incoming first step and its own four prices are data of the
installation. The failure alternative concerns a strictly later
recorded state of that installation, with the same source and rows. -/
theorem exists_native_first_material_run
    (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
    (g : Draft.Metric n M) (cut : ∀ i z, |A.cutoff i z| ≤ 1)
    (h₇ : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    {cb db radius : ℝ} (hcb : 0 < cb) (hdb : 0 < db) (hr : 0 < radius) :
    let price := nativeInstalledReferencePrice g A
    ∃ (guard : ℝ) (hg : 0 < guard),
      guard ≤ nativeCommonHeightGuard g A cut h₇ hcb hdb radius ∧
      ∀ plan : ℕ → TerminalMaterialBlockPrices,
      let par := fun r ↦ nativeSampling (κ:=κ) (q:=q) j β u A windows r (plan r)
      let common := fun r ↦ nativeCommonCap (κ:=κ) (q:=q) j β u A windows r (plan r)
      let pos := fun r ↦ nativeCommonCap_pos (κ:=κ) (q:=q) j β u A windows r (plan r)
      let total := fun r ↦ nativeTotals (κ:=κ) (q:=q) j β u A windows r (plan r)
      let K := fun r ↦ nativeWeightMove (κ:=κ) (q:=q) j β u A windows r (plan r)
      let fee := fun r ↦ nativeWeightError (κ:=κ) (q:=q) j β u A windows r (plan r)
      (1 ≤ ((plan 0).bills.meanError 0 : ℝ) → 1 ≤ (fee 0 1 : ℝ)) ∧
      ∀ (B : PhysicalTransferBlocks A)
        (ticket : ObservedQuarticBlockPrices B (nativeMaterialComparison total) (nativeMaterialVelocity total))
        (metric : ℝ) (mpos : 0 < metric) (request : ℕ → ℝ) (req : ∀ k, 0 < request k),
      let ask := weightInitialAllowance request metric
      let positive := weightInitialAllowance_pos req mpos
      let paid := nativeFirstGridBudget A B ask common guard hg
      let paidPos := fun k ↦ (nativeFirstGridBudget_bounds A B ask common positive pos guard hg k).1
      let h := installedQuarticAmplitude A B paid guard hg
      let spec := nativeFirstGridBudget_entrance A B ask common positive pos guard hg
      let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
      weightInitialAllowance paid metric = paid ∧
      ∀ δ : {a : ℝ // 0 < a}, ∃ (fine : ℕ → ℝ) (finePos : ∀ k, 0 < fine k),
      let t := installedQuarticAmplitude A B fine guard hg
      (∀ k, fine k ≤ paid k) ∧ (∀ k, 0 < k → fine k = paid k) ∧
      weightInitialAllowance fine metric = fine ∧ t ≤ h ∧ t/h ≤ (δ:ℝ) ∧
      ∀ (F : M → Y) (s : {a : ℝ // 0 < a}) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
        (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=fine)
          (hα:=finePos) (guard:=guard) (hg:=hg) height cb db F s μ),
      EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=paid)
        (hα:=paidPos) (guard:=guard) (hg:=hg) height cb db F s μ ∧
      ∀ (c : «ι» → X) (hs : (s:ℝ) ≤ 1),
      (∀ i y, y ∈ A.observationSet c s i → ∀ k ≤ (B.block 0).grade,
        ‖iteratedFDeriv ℝ k (chartTensorField (A.nativeCharts c s i)
          (originalTransferDemand g F ((s:ℝ)*μ) h).val) y‖ ≤ (δ:ℝ)) ∧
      ∀ G : ℕ, max 1 (B.block 1).grade ≤ G →
        (∀ i, ∀ y ∈ A.observationSet c s i, ∀ k : ℕ, 1 ≤ k → k ≤ G →
          ‖iteratedFDeriv ℝ (k+1) (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) y‖ ≤ 1/2) →
      ∀ (L α : ℝ) (tail : ℕ → ℝ),
        (∀ r, 0 < tail r ∧ tail r ≤ paid r) → h ≤ tail 0 → h ≤ tail 1 →
        EndpointReferenceTable A B c s F tail guard hg →
        EndpointCorrectionOrderReader A B (allQuarticOrders B (nativeGridFeedbackDepth n)) c s hs
          g F μ L α h tail guard hg →
      let clipped := fun r ↦ min (min (tail r) (common r)) h
      let cap := finiteExitCap A B clipped guard hg
      let σ := (s:ℝ)*μ
      let width := fun r ↦ (par r).β
      let «D» := finiteExitSystem A c s hs B.block g F σ width cap guard
      let record := ExecutedQuarticWeights A c s hs B.block g F σ K fee width
      installedQuarticAmplitude A B tail guard hg = h ∧
      installedQuarticAmplitude A B clipped guard hg = h ∧ cap 0 = h ∧ cap 1 = h ∧
      (∀ k, finiteExitCap A B tail guard hg k ≤ request k ∧
        finiteExitCap A B tail guard hg k ≤ common k) ∧
      ∀ (previous : ℕ → ℝ) (first : State),
        PhysicalFiniteStep A c s hs B.block g F σ width previous guard 0 start first →
        record 0 start first → «D».residual 0 first ≤ 1 → «D».placement 0 first ≤ 1 →
        (∃ H : AttainedLocalRun «D» cap guard start, H.entry 1 = 1 ∧ H.state 1 = first ∧
          (∀ k, record (stageIndex H.entry k) (H.state k) (H.state (k+1))) ∧
          PrescribedMetricWitness g (installedQuarticSeries F H.state s μ)) ∨
        ∃ (r : ℕ) (p : State) (std : «D».standard r p) (small : p.amplitude ≤ common r),
          0 < r ∧ «D».Reached (prescribedFirstEdge record start first) start r p ∧
          «D».Reached record start r p ∧
          (finiteExitSystem A c s hs B.block g F σ width (finiteExitCap A B tail guard hg) guard).Reached
            record start r p ∧
          p.amplitude ≤ h^(65/32 : ℝ) ∧ p.amplitude ≤ h ∧ p.amplitude ≤ cap r ∧
          p.amplitude ≤ finiteExitCap A B tail guard hg r ∧ p.amplitude ≤ request r ∧
          p.amplitude ≤ metric ∧ ‖p.low A c s‖ < guard ∧
          PhysicalCorrectionOrderAt A c s B.block g F μ L α guard r
            (allQuarticOrders B (nativeGridFeedbackDepth n) r) p ∧
          QuarticFeedbackPassRows A B (nativeGridFeedbackDepth n) c s hs g F μ guard r p ∧
          IncomingReferenceRows A B.block c s F (fun _ _ ↦ price) (fun _ _ ↦ price) r p ∧
          FirstBlockFeedbackHessianAt A B (allQuarticOrders B (nativeGridFeedbackDepth n)) c s F r p ∧
          (¬ ∃ W, PricedQuarticWeights A c s hs B.block g F σ r (width r) p (K r) (fee r) W) ∧
          (¬ ∃ actual : FeedbackMaterialWindows A κ, Nonempty (FeedbackComponentWeights
            (reachedMixedPhysicalSite A B c s hs g F installed.1 μ hμ unit r (par r) p actual)
            (B.block (r+1)).grade (K r) (fee r))) ∧
          ¬ FirstRunMaterialReadings (κ:=κ) (q:=q) j β u A windows (B:=B)
            (c:=c) (s:=s) (hs:=hs) (g:=g) (F:=F) (μ:=μ) (p:=p)
            carry r (plan r) (ticket.prices r).2.1 installed.1 hμ unit std small := by
  intro price
  obtain ⟨_,_,heights⟩ := exists_native_first_grid_run_or_failure g g A cut
  obtain ⟨reserve, hrsv, _, _, run⟩ := heights (criticalHeightReadout n h₇) (half_pos hcb) (half_pos hdb)
  let guard := min (nativeCommonHeightGuard g A cut h₇ hcb hdb radius) reserve
  have hg : 0 < guard := lt_min (nativeCommonHeightGuard_spec g A cut h₇ hcb hdb hr).1 hrsv
  refine ⟨guard,hg,min_le_left _ _,?_⟩
  intro plan par common pos total K fee
  refine ⟨fun unit ↦ unit.trans (native_weight_error_covers_mean (κ:=κ) (q:=q)
    j β u A windows 0 (plan 0) 0),?_⟩
  intro B ticket metric mpos request req ask positive paid paidPos h spec start
  obtain ⟨keep, bounds⟩ := native_first_paid_allowance A B request common req pos metric guard mpos hg
  refine ⟨keep,?_⟩
  intro δ
  obtain ⟨fine,finePos,below,later,closer,ratio⟩ :=
    first_installation_request A B paid paidPos guard hg δ
  have fineMetric : weightInitialAllowance fine metric = fine :=
    funext (fun k ↦ min_eq_left ((below k).trans (bounds k).2.2.1))
  refine ⟨fine,finePos,below,later,fineMetric,closer,ratio,?_⟩
  intro F s μ hμ unit installed
  obtain ⟨replay,normalized⟩ := EmbeddedMetricStart.replay_first_grid (A:=A) (B:=B)
    (g:=g) (F:=F) (s:=s) (μ:=μ) (fine:=fine) (paid:=paid)
    (finePos:=finePos) (guard:=guard) (hg:=hg) installed paidPos closer
  refine ⟨replay,?_⟩
  intro c hs
  refine ⟨fun i y hy k hk ↦ (normalized c i y hy k hk).trans ratio,?_⟩
  intro G cover rows L α tail under firstSlot nextSlot reference reader clipped cap σ width «D» record
  have sameTail : installedQuarticAmplitude A B tail guard hg = h :=
    (installedQuarticAmplitude_tighter_iff A B tail paid guard hg (under 0).2).mpr firstSlot
  obtain ⟨_,_,_,sameClip,zero,one,_⟩ :=
    nativeFirstGridBudget_clip A B ask common positive pos guard hg tail under firstSlot nextSlot
  refine ⟨sameTail,sameClip,zero,one,?_,?_⟩
  · intro k
    have limit : finiteExitCap A B tail guard hg k ≤ paid k :=
      ((finiteExitCap_le_uniform A B tail guard hg k).trans (min_le_left _ _)).trans (under k).2
    exact ⟨limit.trans (bounds k).2.1,limit.trans (bounds k).2.2.2⟩
  intro previous first edge logged residual placement
  obtain ⟨_,_,_,elliptic,_⟩ := replay.2.2.2.2 c
  have measured := (nativeInstalledReferencePrice_spec g A).2 F replay.1 elliptic.relative
    B.block c s G cover rows h spec.1.le spec.2.1.le
  have shape := nativeWeightBlockPrices (κ:=κ) (q:=q) j β u A windows plan B ticket
  have result := run κ K fee par (nativeGridFeedbackDepth n) B shape guard hg (min_le_right _ _)
    ask common positive pos F installed.1 c s hs (ticket.observe c s hs)
    μ hμ unit L α price tail under firstSlot nextSlot reference measured reader
    previous first edge logged residual placement replay.2.2.1
  rcases result with success | failure
  · exact Or.inl success
  obtain ⟨r,p,strict,path,seen,original,std,limit,advanced,initial,small,requested,onGrid,low,
    correction,pass,incoming,hessian,unpriced,noComponents⟩ := failure
  refine Or.inr ⟨r,p,std,onGrid,strict,path,seen,original,advanced,initial,small,limit,
    requested.trans (min_le_left _ _),requested.trans (min_le_right _ _),low,
    correction,pass,incoming,hessian,unpriced,noComponents,?_⟩
  intro materials
  exact unpriced (first_run_priced_weights (κ:=κ) (q:=q) j β u A windows (B:=B)
    (c:=c) (s:=s) (hs:=hs) (g:=g) (F:=F) (μ:=μ) (p:=p) carry r (plan r)
    (ticket.prices r).2.1 (ticket.prices (r+1)).1 installed.1 hμ unit std onGrid materials)

end FirstAccuracy

#print axioms EmbeddedMetricStart.transport_request
#print axioms EmbeddedMetricStart.replay_first_grid
#print axioms native_first_paid_allowance
#print axioms native_weight_error_covers_mean
#print axioms first_run_priced_weights
#print axioms exists_native_first_material_run

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
