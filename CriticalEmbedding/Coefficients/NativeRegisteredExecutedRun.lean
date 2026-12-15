import CriticalEmbedding.Coefficients.NativeRegisteredSpatialBook
import CriticalEmbedding.Coefficients.NativeFirstMaterialRun
import CriticalEmbedding.Coefficients.NativeProtectedMaterialTables
import CriticalEmbedding.Endpoint.NativeFirstMetricExecution
import CriticalEmbedding.Endpoint.NativeReachedWidth
import CriticalEmbedding.Endpoint.NativeReachedMovement

/-!
# Execute the first step at the actual menu prices

Use the four quoted fees with their own transfer blocks. The realized
metric fixes a map and a first packet. Only then can a later amplitude
or width be requested. The same map, fee vector, packet and edge enter
the series, and any actual obstruction is on this same path.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff NNReal BigOperators

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing
  Installation Correction.Phase1 SpatialGridPriceBook

variable {«ι» J S V M : Type*} {n q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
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

private local instance (priority := 2100) registeredRunFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

local notation "Pos" => {t : ℝ // 0 < t}

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The movement and residual coefficients are the four entries actually
fed to the block constructor. In particular the slot at index one has
the original mean charge plus the two paid error terms. -/
theorem registered_first_comparison (plan : SpatialGridPriceBook)
    (B : PhysicalTransferBlocks A)
    (ticket : ObservedQuarticBlockPrices B (registeredBlockComparison plan)
      (registeredBlockVelocity plan)) :
    1 ≤ (registeredMenuError plan 0 1:ℝ) ∧
    (4:ℝ)*1 ≤ ((B.block 0).comparisonPrice:ℝ) := by
  let fee := registeredMenuError plan 0
  have two : (2:ℝ≥0) ≤ fee 1 := by
    change (2:ℝ≥0) ≤ (plan.seed 0).meanError 0 + 2
    exact le_add_of_nonneg_left bot_le
  have first : 1 ≤ (fee 1:ℝ) := by
    have h : (2:ℝ) ≤ (fee 1:ℝ) := by exact_mod_cast two
    exact (by norm_num : (1:ℝ) ≤ 2).trans h
  have single : fee 1 ≤ ∑ i, fee i :=
    Finset.single_le_sum (f:=fee) (fun _ _ ↦ bot_le) (Finset.mem_univ _)
  have paid : (4:ℝ≥0)*fee 1 ≤ registeredBlockComparison plan 0 := by
    unfold registeredBlockComparison quarticBlockComparisonPrice
    exact (mul_le_mul_of_nonneg_left single (by positivity)).trans (le_add_of_nonneg_right bot_le)
  refine ⟨first,?_⟩
  rw [(ticket.prices 0).2.2.1]
  exact (mul_le_mul_of_nonneg_left first (by norm_num : (0:ℝ) ≤ 4)).trans
    (by exact_mod_cast paid)

/-- Restriction preserves both readings at any purchased order sequence.
No tails or fields are re-elected. The two protected entries are unchanged. -/
theorem registered_restrict_after_first (orders : ℕ → ℕ)
    (B : PhysicalTransferBlocks A) (c : «ι» → CriticalEmbedding.E n) (s : {a : ℝ // 0 < a}) (hs : (s:ℝ) ≤ 1)
    (g : Draft.Metric n M) (F : M → CriticalEmbedding.E (criticalDim n)) (μ L α h guard : ℝ) (hg : 0 < guard)
    (paid base : ℕ → ℝ) (below : ∀ r, 0 < base r ∧ base r ≤ paid r)
    (z : base 0 = paid 0) (o : base 1 = paid 1) (head : h ≤ base 0) (succ : h ≤ base 1)
    (ref : EndpointReferenceTable A B c s F base guard hg)
    (readBase : EndpointCorrectionOrderReader A B orders
      c s hs g F μ L α h base guard hg)
    (lateCap lateWidth : ℕ → ℝ) (quota : ∀ r, 2 ≤ r → 0 < lateCap r ∧ 0 < lateWidth r) :
    ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧ (∀ r, tail r ≤ base r) ∧
      tail 0 = paid 0 ∧ tail 1 = paid 1 ∧ h ≤ tail 0 ∧ h ≤ tail 1 ∧
      EndpointReferenceTable A B c s F tail guard hg ∧
      EndpointCorrectionOrderReader A B orders
        c s hs g F μ L α h tail guard hg ∧
      ∀ r, 2 ≤ r → tail r ≤ lateCap r ∧
        tail r ≤ lateWidth r ^ ((blockExponent r / (65/32:ℝ))⁻¹) := by
  let reserve (r : ℕ) := lateWidth r ^ ((blockExponent r / (65/32:ℝ))⁻¹)
  let tail (r : ℕ) := if r < 2 then base r else min (base r) (min (lateCap r) (reserve r))
  have narrow (r : ℕ) : 0 < tail r ∧ tail r ≤ base r := by
    unfold tail
    split
    · exact ⟨(below r).1,le_rfl⟩
    · rename_i hr
      obtain ⟨hp,hw⟩ := quota r (Nat.not_lt.mp hr)
      exact ⟨lt_min (below r).1 (lt_min hp (Real.rpow_pos_of_pos hw _)),min_le_left _ _⟩
  have zero : tail 0 = base 0 := rfl
  have one : tail 1 = base 1 := rfl
  have mono := finiteExitCap_mono A B tail base guard hg (fun r ↦ (narrow r).2)
  refine ⟨tail,fun r ↦ ⟨(narrow r).1,(narrow r).2.trans (below r).2⟩,
    fun r ↦ (narrow r).2,zero.trans z,one.trans o,
    head.trans zero.ge,succ.trans one.ge,?_,?_,?_⟩
  · intro r t v ht bound
    exact ref r t v ht (bound.trans (mono (r+1)))
  · intro r p std underH bound low
    exact readBase r p std underH (bound.trans (mono r)) low
  · intro r late
    have saved : tail r ≤ min (lateCap r) (reserve r) := by
      unfold tail
      rw [if_neg (Nat.not_lt.mpr late)]
      exact min_le_right _ _
    exact ⟨saved.trans (min_le_left _ _),saved.trans (min_le_right _ _)⟩

universe uTag

/-- Choose all orders before the geometry request. The selected menu
index supplies both the first comparison bound and every subsequent
sampling and return request. The same four fields of the first move
are fixed before any of the later amplitude and width tests. -/
theorem exists_registered_executed_run {Test : Type*} [Fintype Test]
    (collar : MaterialPhaseCollar A windows.window)
    (carry : ∀ a, tsupport (A.part a) ⊆ windows.window a)
    (g : Draft.Metric n M) (cut : ∀ i z, |A.cutoff i z| ≤ 1)
    (h₇ : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    {cb db radius : ℝ} (hcb : 0 < cb) (hdb : 0 < db) (hr : 0 < radius)
    (loss : ℕ → SamplingLosses Test) (floor : ℕ → ℝ)
    (raw : ℕ → Pos) (conversion : Pos) :
    let minimum := fun i ↦ max 1 (floor i)
    ∃ orders : ℕ → SamplingOrders,
    ∀ requested : ℕ,
    let order := nativeProtectedOrder n requested
    let price := nativeInstalledReferencePrice g A
    ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧ guard ≤ radius ∧
      guard ≤ nativeCommonHeightGuard g A cut h₇ hcb hdb radius ∧
    ∀ {Tag : Type uTag} [Fintype Tag] (menu : HistoryMenu Tag Test) (required : HistoryFloor),
    let allowed := QuotedModeEntry (q:=q) j β u A windows collar orders loss minimum raw conversion
    let billed := HistoryModeEntry (q:=q) j β u A windows collar orders loss minimum raw conversion
      (HistoryMenu.tariff menu) required
    let receipt := MenuReceipt (q:=q) j β u A windows collar orders loss minimum raw conversion
      menu required
    ∃ plan : SpatialGridPriceBook, plan.InitialMeanPaid ∧ (∀ i, allowed i plan) ∧
      (∀ i, billed i plan) ∧ ∃ index : ℕ → ℕ, (∀ i, receipt i (index i) plan) ∧
      (∀ i (other : SpatialGridPriceBook), (∀ t ≤ i, other.AgreesAt plan t) →
        receipt i (index i) other) ∧
      (∀ r, samplingAt (q:=q) j β u A windows plan r =
        earlySampling (q:=q) j β u A windows r (loss r)) ∧
      ∃ B : PhysicalTransferBlocks A,
        ObservedQuarticBlockPrices B (registeredBlockComparison plan) (registeredBlockVelocity plan) ∧
        (∀ r, CorrectionSourceObservation A (B.block r)
          (quarticFeedbackOrder (B.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      let par := samplingAt (q:=q) j β u A windows plan
      let K := registeredMenuMove plan
      let fee := registeredMenuError plan
      let G := max (order+1) (max 2 (max (B.block 0).grade (B.block 1).grade))
      1 ≤ (fee 0 1:ℝ) ∧ (4:ℝ)*1 ≤ ((B.block 0).comparisonPrice:ℝ) ∧
      max 1 (B.block 1).grade ≤ G ∧
      ∃ (limit : ℝ) (hlim : 0 < limit), limit ≤ 1 ∧
      ∀ (packet : ℕ → Fin 3 → ℝ≥0) (owner : ℕ → Fin 2 → ℝ≥0)
        (gap : ℕ → Fin 3 → Pos) (request : ℕ → Pos),
      let common := fun r ↦ registeredReceiverCap (q:=q) j β u A windows collar
        plan r (packet r) (owner r) (gap r)
      let pos := fun r ↦ (registered_receiver_cap_spec (q:=q) j β u A windows collar
        plan r (packet r) (owner r) (gap r)).1
      let submit := fun r ↦ min (request r : ℝ) (common r)
      let req := fun r ↦ lt_min (request r).property (pos r)
      ∀ (metric : ℝ) (mpos : 0 < metric),
      let accepted := weightInitialAllowance submit limit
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
      ∃ W : Fin 4 → QuarticWeight n M,
        PricedQuarticWeights A c s hs B.block g F σ 0 (width 0) start (K 0) (fee 0) W ∧
        start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt start.amplitude) ∧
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
      (∀ r p, «D».Reached record start r p → ‖p.low A c s‖ < guard/4) ∧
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
          (¬ ∃ actual : FeedbackMaterialWindows A (ℕ ⊕ ℕ), Nonempty (FeedbackComponentWeights
            (reachedMixedPhysicalSite A B c s hs g F installed.1 μ hμ unit r (par r) p actual)
            (B.block (r+1)).grade (K r) (fee r))) ∧
          registeredSpatialReading (q:=q) j β u A windows plan B c s hs g F installed.1 μ hμ unit
            r p collar loss menu (index r) (packet r) (owner r) (gap r) ∧
          ∀ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (tag : Tag),
            let base := registeredBookSite (q:=q) j β u A windows plan B c s hs g F
              installed.1 μ hμ unit r p
            registeredTaggedReceiver (q:=q) j β u plan r base phase wave
              (packet r) (owner r) (gap r) (loss r) (menu r (plan.quoteHistory r) (index r) tag)) := by
  intro minimum
  obtain ⟨orders, books⟩ := exists_registered_spatial_book (q:=q) j β u A windows
    collar carry loss floor raw conversion
  refine ⟨orders, ?_⟩
  intro requested order price
  obtain ⟨L,α,room,hL,hα,hroom,_,tables⟩ := exists_native_protected_material_tables A cut g requested
  obtain ⟨_,_,heights⟩ := exists_native_first_grid_run_or_failure g g A cut
  obtain ⟨reserve,hrsv,_,_,run⟩ :=
    heights (criticalHeightReadout n h₇) (half_pos hcb) (half_pos hdb)
  let guard := min (nativeCommonHeightGuard g A cut h₇ hcb hdb radius) (min room reserve)
  have size := nativeCommonHeightGuard_spec g A cut h₇ hcb hdb hr
  have hg : 0 < guard := lt_min size.1 (lt_min hroom hrsv)
  have original : guard ≤ nativeCommonHeightGuard g A cut h₇ hcb hdb radius := min_le_left _ _
  have fits : guard ≤ room := (min_le_right _ _).trans (min_le_left _ _)
  have within : guard ≤ reserve := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨L,α,guard,hg,hL,hα,original.trans size.2.1,original,?_⟩
  intro Tag finite menu required allowed billed receipt
  obtain ⟨plan,initial,possible,marked,index,receipts,stable,early,B,ticket,source,receive⟩ :=
    books menu required
  refine ⟨plan,initial,possible,marked,index,receipts,stable,early,B,ticket,source,?_⟩
  intro par K fee G
  obtain ⟨second,comparison⟩ := registered_first_comparison A plan B ticket
  obtain ⟨coverage,limit,hlim,one,buy⟩ := tables guard hg fits B (registeredBlockComparison plan)
    (registeredBlockVelocity plan) ticket source
  refine ⟨second,comparison,coverage,limit,hlim,one,?_⟩
  intro packet owner gap request common pos submit req metric mpos accepted acceptPos ask
    positive paid paidPos h spec start
  have under : ∀ r, accepted r ≤ submit r := fun _ ↦ min_le_left _ _
  have atPoint := (receive packet owner gap request).2 accepted under
  obtain ⟨keep,bounds⟩ := native_first_paid_allowance A B accepted common acceptPos pos metric guard mpos hg
  refine ⟨keep,?_⟩
  intro δ
  obtain ⟨fine,finePos,below,later,closer,ratio⟩ :=
    first_installation_request A B paid paidPos guard hg δ
  have fineMetric : weightInitialAllowance fine metric = fine :=
    funext (fun k ↦ min_eq_left ((below k).trans (bounds k).2.2.1))
  refine ⟨fine,finePos,below,later,fineMetric,closer,ratio,?_⟩
  intro F s μ hμ unit installed
  have received := EmbeddedMetricStart.transport_request (finePos:=finePos) installed fineMetric
  obtain ⟨replay,normalized⟩ := EmbeddedMetricStart.replay_first_grid (A:=A) (B:=B)
    (g:=g) (F:=F) (s:=s) (μ:=μ) (fine:=fine) (paid:=paid)
    (finePos:=finePos) (guard:=guard) (hg:=hg) received paidPos closer
  refine ⟨replay,?_⟩
  intro c hs
  refine ⟨fun i y hy k hk ↦ (normalized c i y hy k hk).trans ratio,?_⟩
  intro measured rows σ width record
  have current : (B.block 0).grade ≤ G :=
    (Nat.le_max_left (B.block 0).grade (B.block 1).grade).trans
      ((Nat.le_max_right 2 _).trans (Nat.le_max_right (order+1) _))
  have next : (B.block 1).grade ≤ G := (Nat.le_max_right 1 _).trans coverage
  obtain ⟨first,edge,entry,zero,amp,residual,placement,_,_⟩ :=
    native_first_metric_execution_of_samples A B ask common positive pos guard hg g cut
      ticket.prices width (par 0).beta_pos.le (par 0).fine_width windows G current next
      ⟨1,zero_lt_one⟩ K fee second comparison
      (installedQuarticAmplitude A B fine guard hg) closer ratio
      F installed.1 c s hs μ hμ unit measured
  obtain ⟨W,fees,move⟩ := entry
  have logged : record 0 start first := ⟨W,fees,move⟩
  refine ⟨first,zero,amp,edge,logged,W,fees,move,?_⟩
  intro lateCap lateWidth quota
  obtain ⟨hessian,base,underBase,z,o,head,succ,_,ref,readBase⟩ :=
    buy metric mpos submit common req pos h₇ height cb db F s μ hμ unit replay c hs rows
  obtain ⟨tail,bounded,_,zeroSlot,oneSlot,firstCap,nextCap,reference,reader,limits⟩ :=
    registered_restrict_after_first A (allQuarticOrders B (nativeGridFeedbackDepth n))
      B c s hs g F μ L α h guard hg paid base underBase z o head succ ref readBase
      lateCap lateWidth quota
  refine ⟨hessian,tail,bounded,zeroSlot,oneSlot,firstCap,nextCap,reference,reader,limits,?_⟩
  intro clipped cap «D»
  have sameTail : installedQuarticAmplitude A B tail guard hg = h :=
    (installedQuarticAmplitude_tighter_iff A B tail paid guard hg (bounded 0).2).mpr firstCap
  obtain ⟨valid,_,_,sameClip,cz,co,_⟩ :=
    nativeFirstGridBudget_clip A B ask common positive pos guard hg tail bounded firstCap nextCap
  refine ⟨sameTail,sameClip,cz,co,?_,?_,?_⟩
  · intro k
    have small : finiteExitCap A B tail guard hg k ≤ paid k :=
      ((finiteExitCap_le_uniform A B tail guard hg k).trans (min_le_left _ _)).trans (bounded k).2
    exact ⟨small.trans (bounds k).2.1,small.trans (bounds k).2.2.2⟩
  · exact native_reached_low A B (fun k ↦ (ticket.prices k).1)
      (fun k ↦ (ticket.prices k).2.1) c s hs (ticket.observe c s hs) g F installed.1 σ
      (mul_pos s.property hμ).ne' clipped width (fun k ↦ (valid k).1)
      (fun k ↦ (par k).beta_pos.le) (fun k ↦ (par k).fine_width) guard hg start record
      (PhysicalIterationState.first_low A c s h spec.1 spec.2.1) cz.ge
  obtain ⟨_,_,_,elliptic,_⟩ := replay.2.2.2.2 c
  have referenceRows := (nativeInstalledReferencePrice_spec g A).2 F replay.1 elliptic.relative
    B.block c s G coverage rows h spec.1.le spec.2.1.le
  have result := run (ℕ ⊕ ℕ) K fee par (nativeGridFeedbackDepth n) B ticket.prices guard hg within
    ask common positive pos F installed.1 c s hs (ticket.observe c s hs)
    μ hμ unit L α price tail bounded firstCap nextCap reference referenceRows reader
    (finiteExitCap A B paid guard hg) first edge logged residual placement replay.2.2.1
  rcases result with success | failure
  · exact Or.inl success
  obtain ⟨r,p,strict,path,seen,originalPath,std,atTail,advanced,initialAmp,small,
    entered,onGrid,low,correction,pass,incoming,firstHessian,unpriced,missing⟩ := failure
  have paidEntry : p.amplitude ≤ accepted r := entered.trans (min_le_left _ _)
  have reading := atPoint c s hs g F installed.1 μ hμ unit r p std paidEntry
  have blocked := registered_reading_at_negative_test (q:=q) j β u A windows plan B
    c s hs g F installed.1 μ hμ unit r p collar loss menu (index r) (packet r)
    (owner r) (gap r) reading unpriced
  have nonneg (k : ℕ) : 0 ≤ width k := (par k).beta_pos.le
  refine Or.inr ⟨r,p,std,onGrid,strict,path,seen,originalPath,seen.width_le_power nonneg strict,
    ?_,advanced,initialAmp,small,atTail,paidEntry,entered.trans (min_le_right _ _),low,
    correction,pass,incoming,firstHessian,unpriced,missing,reading,blocked⟩
  intro late
  have stamp : p.amplitude ≤ tail r :=
    atTail.trans ((finiteExitCap_le_uniform A B tail guard hg r).trans (min_le_left _ _))
  exact ⟨stamp.trans (limits r late).1,
    seen.width_le_of_budget nonneg strict (quota r late).2 (stamp.trans (limits r late).2)⟩

#print axioms registered_first_comparison
#print axioms registered_restrict_after_first
#print axioms exists_registered_executed_run

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
