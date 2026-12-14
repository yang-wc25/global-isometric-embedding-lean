import CriticalEmbedding.Coefficients.NativeProtectedFirstRun
import CriticalEmbedding.Endpoint.NativeFirstMetricExecution

/-!
# Execute the first edge on the protected installation

The accuracy is chosen for the fixed outer amplitude before the map.
The actual high metric samples construct the first recorded four weights.
The positive position rows buy the two protected tables on that same map.
Late amplitude and width prices are then used only from block two onward.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff NNReal BigOperators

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

variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (u : Module.Basis J ℝ V) (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2100) executedFirstRunFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

/-- The original metric samples construct one first edge and its paid
record before any later cap is supplied. Every continuation uses this
same edge and therefore the same recorded first four weights. -/
theorem exists_native_executed_first_run_before_tail
    (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
    (g : Draft.Metric n M) (cut : ∀ i z, |A.cutoff i z| ≤ 1)
    (h₇ : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (requested : ℕ) {cb db radius : ℝ} (hcb : 0 < cb) (hdb : 0 < db) (hr : 0 < radius) :
    let order := nativeProtectedOrder n requested
    let price := nativeInstalledReferencePrice g A
    ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧ guard ≤ radius ∧
      guard ≤ nativeCommonHeightGuard g A cut h₇ hcb hdb radius ∧
      ∀ plan : ℕ → TerminalMaterialBlockPrices,
      let par := fun r ↦ nativeSampling (κ:=κ) (q:=q) j β u A windows r (plan r)
      let common := fun r ↦ nativeCommonCap (κ:=κ) (q:=q) j β u A windows r (plan r)
      let pos := fun r ↦ nativeCommonCap_pos (κ:=κ) (q:=q) j β u A windows r (plan r)
      let total := fun r ↦ nativeTotals (κ:=κ) (q:=q) j β u A windows r (plan r)
      let K := fun r ↦ nativeWeightMove (κ:=κ) (q:=q) j β u A windows r (plan r)
      let fee := fun r ↦ nativeWeightError (κ:=κ) (q:=q) j β u A windows r (plan r)
      ∀ (initial : 1 ≤ ((plan 0).bills.meanError 0 : ℝ)),
      1 ≤ (fee 0 1 : ℝ) ∧
      ∀ (B : PhysicalTransferBlocks A)
        (ticket : ObservedQuarticBlockPrices B (nativeMaterialComparison total) (nativeMaterialVelocity total))
        (observe : ∀ r, CorrectionSourceObservation A (B.block r)
          (allQuarticOrders B (nativeGridFeedbackDepth n) r)),
      let G := max (order+1) (max 2 (max (B.block 0).grade (B.block 1).grade))
      (4:ℝ)*1 ≤ (quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent 1))
        (K 0) (fee 0):ℝ) ∧
      (4:ℝ)*1 ≤ ((B.block 0).comparisonPrice:ℝ) ∧
      max 1 (B.block 1).grade ≤ G ∧
      ∃ (limit : ℝ) (hlim : 0 < limit), limit ≤ 1 ∧
      ∀ (metric : ℝ) (mpos : 0 < metric) (request : ℕ → ℝ) (req : ∀ k, 0 < request k),
      let accepted := weightInitialAllowance request limit
      let acceptPos := weightInitialAllowance_pos req hlim
      let ask := weightInitialAllowance accepted metric
      let positive := weightInitialAllowance_pos acceptPos mpos
      let paid := nativeFirstGridBudget A B ask common guard hg
      let paidPos := fun k ↦ (nativeFirstGridBudget_bounds A B ask common positive pos guard hg k).1
      let h := installedQuarticAmplitude A B paid guard hg
      let spec := nativeFirstGridBudget_entrance A B ask common positive pos guard hg
      let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
      weightInitialAllowance paid metric = paid ∧
      let δ := nativeFirstMetricPrice A (B.block 1).grade ⟨1,zero_lt_one⟩ ⟨h,spec.1⟩
      ∃ (fine : ℕ → ℝ) (finePos : ∀ k, 0 < fine k),
      let t := installedQuarticAmplitude A B fine guard hg
      (∀ k, fine k ≤ paid k) ∧ (∀ k, 0 < k → fine k = paid k) ∧
      weightInitialAllowance fine metric = fine ∧ t ≤ h ∧ t/h ≤ (δ:ℝ) ∧
      ∀ (F : M → Y) (s : {a : ℝ // 0 < a}) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
        (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B)
          (analytic:=weightInitialAllowance fine metric) (hα:=weightInitialAllowance_pos finePos mpos)
          (guard:=guard) (hg:=hg) height cb db F s μ),
      EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=paid)
        (hα:=paidPos) (guard:=guard) (hg:=hg) height cb db F s μ ∧
      ∀ (c : «ι» → X) (hs : (s:ℝ) ≤ 1),
      (∀ i y, y ∈ A.observationSet c s i → ∀ k ≤ (B.block 0).grade,
        ‖iteratedFDeriv ℝ k (chartTensorField (A.nativeCharts c s i)
          (originalTransferDemand g F ((s:ℝ)*μ) h).val) y‖ ≤ (δ:ℝ)) ∧
      ∀ (_ : ∀ i y, y ∈ A.observationSet c s i → ∀ k ≤ G,
          ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s:ℝ)*μ) F
            (A.nativeCharts c s i)) y‖ ≤ t)
        (_ : ∀ i, ∀ y ∈ A.observationSet c s i, ∀ k : ℕ, 1 ≤ k → k ≤ G →
          ‖iteratedFDeriv ℝ (k+1) (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) y‖ ≤ 1/2),
      let σ := (s:ℝ)*μ
      let width := fun r ↦ (par r).β
      let record := ExecutedQuarticWeights A c s hs B.block g F σ K fee width
      ∃ first : State, first.position = 0 ∧ first.amplitude = h^(65/32:ℝ) ∧
        PhysicalFiniteStep A c s hs B.block g F σ width
          (finiteExitCap A B paid guard hg) guard 0 start first ∧
        record 0 start first ∧
      ∀ (lateCap lateWidth : ℕ → ℝ) (_ : ∀ r, 2 ≤ r → 0 < lateCap r ∧ 0 < lateWidth r),
      FeedbackReferenceTables A c s F h (B.block 0).ε (allQuarticOrders B (nativeGridFeedbackDepth n) 0) ∧
      ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧
        tail 0 = paid 0 ∧ tail 1 = paid 1 ∧ h ≤ tail 0 ∧ h ≤ tail 1 ∧
        EndpointReferenceTable A B c s F tail guard hg ∧
        EndpointCorrectionOrderReader A B (allQuarticOrders B (nativeGridFeedbackDepth n)) c s hs
          g F μ L α h tail guard hg ∧
        (∀ r, 2 ≤ r → tail r ≤ lateCap r ∧
          tail r ≤ lateWidth r ^ ((blockExponent r / (65/32:ℝ))⁻¹)) ∧
      let clipped := fun r ↦ min (min (tail r) (common r)) h
      let cap := finiteExitCap A B clipped guard hg
      let «D» := finiteExitSystem A c s hs B.block g F σ width cap guard
      installedQuarticAmplitude A B tail guard hg = h ∧
      installedQuarticAmplitude A B clipped guard hg = h ∧ cap 0 = h ∧ cap 1 = h ∧
      (∀ k, finiteExitCap A B tail guard hg k ≤ accepted k ∧
        finiteExitCap A B tail guard hg k ≤ common k) ∧
      ((∃ H : AttainedLocalRun «D» cap guard start, H.entry 1 = 1 ∧ H.state 1 = first ∧
          (∀ k, record (stageIndex H.entry k) (H.state k) (H.state (k+1))) ∧
          PrescribedMetricWitness g (installedQuarticSeries F H.state s μ)) ∨
        ∃ (r : ℕ) (p : State) (std : «D».standard r p) (small : p.amplitude ≤ common r),
          0 < r ∧ «D».Reached (prescribedFirstEdge record start first) start r p ∧
          «D».Reached record start r p ∧
          (finiteExitSystem A c s hs B.block g F σ width (finiteExitCap A B tail guard hg) guard).Reached
            record start r p ∧
          p.width ≤ p.amplitude ^ (blockExponent r / (65/32:ℝ)) ∧
          (2 ≤ r → p.amplitude ≤ lateCap r ∧ p.width ≤ lateWidth r ∧
            p.width * p.amplitude ^ (B.block r).ε ≤ lateWidth r) ∧
          p.amplitude ≤ h^(65/32 : ℝ) ∧ p.amplitude ≤ h ∧ p.amplitude ≤ cap r ∧
          p.amplitude ≤ finiteExitCap A B tail guard hg r ∧ p.amplitude ≤ accepted r ∧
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
            carry r (plan r) (ticket.prices r).2.1 installed.1 hμ unit std small) := by
  intro order price
  obtain ⟨L,α,guard,hg,hL,hα,outer,original,execute⟩ :=
    exists_native_protected_first_run_with_width (κ:=κ) (q:=q) j β u A windows
      carry g cut h₇ height requested hcb hdb hr
  refine ⟨L,α,guard,hg,hL,hα,outer,original,?_⟩
  intro plan par common pos total K fee initial
  obtain ⟨firstFee,run⟩ := execute plan
  have second : 1 ≤ (fee 0 1:ℝ) := firstFee initial
  refine ⟨second,?_⟩
  intro B ticket observe G
  obtain ⟨comparison,coverage,limit,hlim,one,buy⟩ := run B ticket observe
  obtain ⟨chargePaid,comparisonPaid⟩ := comparison initial
  refine ⟨chargePaid,comparisonPaid,coverage,limit,hlim,one,?_⟩
  intro metric mpos request req accepted acceptPos ask positive paid paidPos h spec start
  obtain ⟨keep,elect⟩ := buy metric mpos request req
  refine ⟨keep,?_⟩
  intro δ
  obtain ⟨fine,finePos,under,later,same,closer,ratio,read⟩ := elect δ
  refine ⟨fine,finePos,under,later,same,closer,ratio,?_⟩
  intro F s μ hμ unit installed
  obtain ⟨replay,atCenters⟩ := read F s μ hμ unit installed
  refine ⟨replay,?_⟩
  intro c hs
  obtain ⟨normalized,advance⟩ := atCenters c hs
  refine ⟨normalized,?_⟩
  intro measured rows σ width record
  have current : (B.block 0).grade ≤ G :=
    (Nat.le_max_left (B.block 0).grade (B.block 1).grade).trans
      ((Nat.le_max_right 2 _).trans (Nat.le_max_right (order+1) _))
  have next : (B.block 1).grade ≤ G := (Nat.le_max_right 1 _).trans coverage
  have prices := nativeWeightBlockPrices (κ:=κ) (q:=q) j β u A windows plan B ticket
  obtain ⟨first,edge,entry,zero,amp,residual,placement,_,_⟩ :=
    native_first_metric_execution_of_samples A B ask common positive pos guard hg g cut
      prices (fun r ↦ (par r).β) (par 0).beta_pos.le (par 0).fine_width windows G current next
      ⟨1,zero_lt_one⟩ K fee second comparisonPaid
      (installedQuarticAmplitude A B fine guard hg) closer ratio
      F installed.1 c s hs μ hμ unit measured
  refine ⟨first,zero,amp,edge,entry,?_⟩
  intro lateCap lateWidth quota
  obtain ⟨hessian,tail,below,z,o,firstCap,secondCap,reference,reader,limits,continue⟩ :=
    advance rows lateCap lateWidth quota
  refine ⟨hessian,tail,below,z,o,firstCap,secondCap,reference,reader,limits,?_⟩
  intro clipped cap «D»
  obtain ⟨sameTail,sameClip,cz,co,bounds,go⟩ := continue
  exact ⟨sameTail,sameClip,cz,co,bounds,
    go (finiteExitCap A B paid guard hg) first edge entry residual placement⟩

/-- The original high metric rows produce the first physical edge and
its paid record. The continuation uses this very edge, with the two
protected budgets and every later width cap fixed before its failure. -/
theorem exists_native_executed_first_run
    (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
    (g : Draft.Metric n M) (cut : ∀ i z, |A.cutoff i z| ≤ 1)
    (h₇ : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (requested : ℕ) {cb db radius : ℝ} (hcb : 0 < cb) (hdb : 0 < db) (hr : 0 < radius) :
    let order := nativeProtectedOrder n requested
    let price := nativeInstalledReferencePrice g A
    ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧ guard ≤ radius ∧
      guard ≤ nativeCommonHeightGuard g A cut h₇ hcb hdb radius ∧
      ∀ plan : ℕ → TerminalMaterialBlockPrices,
      let par := fun r ↦ nativeSampling (κ:=κ) (q:=q) j β u A windows r (plan r)
      let common := fun r ↦ nativeCommonCap (κ:=κ) (q:=q) j β u A windows r (plan r)
      let pos := fun r ↦ nativeCommonCap_pos (κ:=κ) (q:=q) j β u A windows r (plan r)
      let total := fun r ↦ nativeTotals (κ:=κ) (q:=q) j β u A windows r (plan r)
      let K := fun r ↦ nativeWeightMove (κ:=κ) (q:=q) j β u A windows r (plan r)
      let fee := fun r ↦ nativeWeightError (κ:=κ) (q:=q) j β u A windows r (plan r)
      ∀ (initial : 1 ≤ ((plan 0).bills.meanError 0 : ℝ)),
      1 ≤ (fee 0 1 : ℝ) ∧
      ∀ (B : PhysicalTransferBlocks A)
        (ticket : ObservedQuarticBlockPrices B (nativeMaterialComparison total) (nativeMaterialVelocity total))
        (observe : ∀ r, CorrectionSourceObservation A (B.block r)
          (allQuarticOrders B (nativeGridFeedbackDepth n) r)),
      let G := max (order+1) (max 2 (max (B.block 0).grade (B.block 1).grade))
      (4:ℝ)*1 ≤ (quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent 1))
        (K 0) (fee 0):ℝ) ∧
      (4:ℝ)*1 ≤ ((B.block 0).comparisonPrice:ℝ) ∧
      max 1 (B.block 1).grade ≤ G ∧
      ∃ (limit : ℝ) (hlim : 0 < limit), limit ≤ 1 ∧
      ∀ (metric : ℝ) (mpos : 0 < metric) (request : ℕ → ℝ) (req : ∀ k, 0 < request k),
      let accepted := weightInitialAllowance request limit
      let acceptPos := weightInitialAllowance_pos req hlim
      let ask := weightInitialAllowance accepted metric
      let positive := weightInitialAllowance_pos acceptPos mpos
      let paid := nativeFirstGridBudget A B ask common guard hg
      let paidPos := fun k ↦ (nativeFirstGridBudget_bounds A B ask common positive pos guard hg k).1
      let h := installedQuarticAmplitude A B paid guard hg
      let spec := nativeFirstGridBudget_entrance A B ask common positive pos guard hg
      let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
      weightInitialAllowance paid metric = paid ∧
      let δ := nativeFirstMetricPrice A (B.block 1).grade ⟨1,zero_lt_one⟩ ⟨h,spec.1⟩
      ∃ (fine : ℕ → ℝ) (finePos : ∀ k, 0 < fine k),
      let t := installedQuarticAmplitude A B fine guard hg
      (∀ k, fine k ≤ paid k) ∧ (∀ k, 0 < k → fine k = paid k) ∧
      weightInitialAllowance fine metric = fine ∧ t ≤ h ∧ t/h ≤ (δ:ℝ) ∧
      ∀ (F : M → Y) (s : {a : ℝ // 0 < a}) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
        (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B)
          (analytic:=weightInitialAllowance fine metric) (hα:=weightInitialAllowance_pos finePos mpos)
          (guard:=guard) (hg:=hg) height cb db F s μ),
      EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=paid)
        (hα:=paidPos) (guard:=guard) (hg:=hg) height cb db F s μ ∧
      ∀ (c : «ι» → X) (hs : (s:ℝ) ≤ 1),
      (∀ i y, y ∈ A.observationSet c s i → ∀ k ≤ (B.block 0).grade,
        ‖iteratedFDeriv ℝ k (chartTensorField (A.nativeCharts c s i)
          (originalTransferDemand g F ((s:ℝ)*μ) h).val) y‖ ≤ (δ:ℝ)) ∧
      ∀ (_ : ∀ i y, y ∈ A.observationSet c s i → ∀ k ≤ G,
          ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s:ℝ)*μ) F
            (A.nativeCharts c s i)) y‖ ≤ t)
        (_ : ∀ i, ∀ y ∈ A.observationSet c s i, ∀ k : ℕ, 1 ≤ k → k ≤ G →
          ‖iteratedFDeriv ℝ (k+1) (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) y‖ ≤ 1/2),
      ∀ (lateCap lateWidth : ℕ → ℝ) (_ : ∀ r, 2 ≤ r → 0 < lateCap r ∧ 0 < lateWidth r),
      FeedbackReferenceTables A c s F h (B.block 0).ε (allQuarticOrders B (nativeGridFeedbackDepth n) 0) ∧
      ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧
        tail 0 = paid 0 ∧ tail 1 = paid 1 ∧ h ≤ tail 0 ∧ h ≤ tail 1 ∧
        EndpointReferenceTable A B c s F tail guard hg ∧
        EndpointCorrectionOrderReader A B (allQuarticOrders B (nativeGridFeedbackDepth n)) c s hs
          g F μ L α h tail guard hg ∧
        (∀ r, 2 ≤ r → tail r ≤ lateCap r ∧
          tail r ≤ lateWidth r ^ ((blockExponent r / (65/32:ℝ))⁻¹)) ∧
      let clipped := fun r ↦ min (min (tail r) (common r)) h
      let cap := finiteExitCap A B clipped guard hg
      let σ := (s:ℝ)*μ
      let width := fun r ↦ (par r).β
      let «D» := finiteExitSystem A c s hs B.block g F σ width cap guard
      let record := ExecutedQuarticWeights A c s hs B.block g F σ K fee width
      installedQuarticAmplitude A B tail guard hg = h ∧
      installedQuarticAmplitude A B clipped guard hg = h ∧ cap 0 = h ∧ cap 1 = h ∧
      (∀ k, finiteExitCap A B tail guard hg k ≤ accepted k ∧
        finiteExitCap A B tail guard hg k ≤ common k) ∧
      ∃ first : State, first.position = 0 ∧ first.amplitude = h^(65/32:ℝ) ∧
        PhysicalFiniteStep A c s hs B.block g F σ width
          (finiteExitCap A B paid guard hg) guard 0 start first ∧
        record 0 start first ∧
        ((∃ H : AttainedLocalRun «D» cap guard start, H.entry 1 = 1 ∧ H.state 1 = first ∧
          (∀ k, record (stageIndex H.entry k) (H.state k) (H.state (k+1))) ∧
          PrescribedMetricWitness g (installedQuarticSeries F H.state s μ)) ∨
        ∃ (r : ℕ) (p : State) (std : «D».standard r p) (small : p.amplitude ≤ common r),
          0 < r ∧ «D».Reached (prescribedFirstEdge record start first) start r p ∧
          «D».Reached record start r p ∧
          (finiteExitSystem A c s hs B.block g F σ width (finiteExitCap A B tail guard hg) guard).Reached
            record start r p ∧
          p.width ≤ p.amplitude ^ (blockExponent r / (65/32:ℝ)) ∧
          (2 ≤ r → p.amplitude ≤ lateCap r ∧ p.width ≤ lateWidth r ∧
            p.width * p.amplitude ^ (B.block r).ε ≤ lateWidth r) ∧
          p.amplitude ≤ h^(65/32 : ℝ) ∧ p.amplitude ≤ h ∧ p.amplitude ≤ cap r ∧
          p.amplitude ≤ finiteExitCap A B tail guard hg r ∧ p.amplitude ≤ accepted r ∧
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
            carry r (plan r) (ticket.prices r).2.1 installed.1 hμ unit std small) := by
  intro order price
  obtain ⟨L,α,guard,hg,hL,hα,outer,original,execute⟩ :=
    exists_native_executed_first_run_before_tail (κ:=κ) (q:=q) j β u A windows
      carry g cut h₇ height requested hcb hdb hr
  refine ⟨L,α,guard,hg,hL,hα,outer,original,?_⟩
  intro plan par common pos total K fee initial
  obtain ⟨second,run⟩ := execute plan initial
  refine ⟨second,?_⟩
  intro B ticket observe G
  obtain ⟨chargePaid,comparisonPaid,coverage,limit,hlim,one,buy⟩ := run B ticket observe
  refine ⟨chargePaid,comparisonPaid,coverage,limit,hlim,one,?_⟩
  intro metric mpos request req accepted acceptPos ask positive paid paidPos h spec start
  obtain ⟨keep,elect⟩ := buy metric mpos request req
  refine ⟨keep,?_⟩
  intro δ
  obtain ⟨fine,finePos,under,later,same,closer,ratio,read⟩ := elect
  refine ⟨fine,finePos,under,later,same,closer,ratio,?_⟩
  intro F s μ hμ unit installed
  obtain ⟨replay,atCenters⟩ := read F s μ hμ unit installed
  refine ⟨replay,?_⟩
  intro c hs
  obtain ⟨normalized,advance⟩ := atCenters c hs
  refine ⟨normalized,?_⟩
  intro measured rows lateCap lateWidth quota
  obtain ⟨first,zero,amp,edge,entry,continuations⟩ := advance measured rows
  obtain ⟨hessian,tail,below,z,o,firstCap,secondCap,reference,reader,limits,continue⟩ :=
    continuations lateCap lateWidth quota
  refine ⟨hessian,tail,below,z,o,firstCap,secondCap,reference,reader,limits,?_⟩
  intro clipped cap σ width «D» record
  obtain ⟨sameTail,sameClip,cz,co,bounds,outcome⟩ := continue
  exact ⟨sameTail,sameClip,cz,co,bounds,first,zero,amp,edge,entry,outcome⟩

#print axioms exists_native_executed_first_run_before_tail
#print axioms exists_native_executed_first_run

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
