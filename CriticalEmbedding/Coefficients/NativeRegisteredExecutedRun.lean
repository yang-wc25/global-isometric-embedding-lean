import CriticalEmbedding.Coefficients.NativeRegisteredSpatialBook
import CriticalEmbedding.Coefficients.NativeRegisteredMetricStart
import CriticalEmbedding.Coefficients.NativePreterminalProfilePrices
import CriticalEmbedding.Coefficients.NativeRegisteredTerminalPrices
import CriticalEmbedding.Coefficients.NativeFirstMaterialRun
import CriticalEmbedding.Coefficients.NativeProtectedMaterialTables
import CriticalEmbedding.Endpoint.NativeFirstMetricExecution
import CriticalEmbedding.Endpoint.NativeReachedWidth
import CriticalEmbedding.Endpoint.NativeReachedMovement
import CriticalEmbedding.Endpoint.NativeLateNormalizedJets
import CriticalEmbedding.Coefficients.NativeRegisteredComparisonJets
import CriticalEmbedding.Coefficients.NativeRegisteredAffineSlopes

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

/-- The paid outcome at one center. In particular the first four fields
and their common global displacement precede the later width choices. -/
def RegisteredInstalledOutcome {Tag Test : Type*} [Fintype Tag] [Fintype Test]
    (collar : MaterialPhaseCollar A windows.window) (g : Draft.Metric n M)
    (plan : SpatialGridPriceBook) (B : PhysicalTransferBlocks A)
    (loss : ℕ → SamplingLosses Test) (menu : HistoryMenu Tag Test) (index : ℕ → ℕ)
    (packet : ℕ → Fin 3 → ℝ≥0) (owner : ℕ → Fin 2 → ℝ≥0) (gap : ℕ → Fin 3 → Pos)
    (L α guard : ℝ) (hg : 0 < guard) (metric : ℝ)
    (accepted paid common : ℕ → ℝ) (h : ℝ) (start : State)
    (F : M → Y) (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F)
    (s : Pos) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (c : «ι» → X) (hs : (s:ℝ) ≤ 1) : Prop :=
  let price := nativeInstalledReferencePrice g A
  let par := samplingAt (q:=q) j β u A windows plan
  let K := registeredMenuMove plan
  let fee := registeredMenuError plan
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
        (reachedMixedPhysicalSite A B c s hs g F smooth μ hμ unit r (par r) p actual)
        (B.block (r+1)).grade (K r) (fee r))) ∧
      registeredSpatialReading (q:=q) j β u A windows plan B c s hs g F smooth μ hμ unit
        r p collar loss menu (index r) (packet r) (owner r) (gap r) ∧
      ∀ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (tag : Tag),
        let base := registeredBookSite (q:=q) j β u A windows plan B c s hs g F
          smooth μ hμ unit r p
        registeredTaggedReceiver (q:=q) j β u plan r base phase wave
          (packet r) (owner r) (gap r) (loss r) (menu r (plan.quoteHistory r) (index r) tag))


/-- The three rows used at one obstruction, at the smoothing width of
that obstruction. The unweighted slope bound is also retained for
transport on the normal plane. -/
def RegisteredFrozenStage (qFrame : ℕ) (c : «ι» → X) (s : Pos) (hs : (s:ℝ) ≤ 1)
    (g : Draft.Metric n M) (F : M → Y) (μ : ℝ) (b : TransferBlock)
    (r depth : ℕ) (p : State) (par : PhysicalFeedbackParameters n r)
    (α chartPrice slopeCost lowCost highCost : ℝ) : Prop :=
  let w := p.width*p.amplitude^b.ε
  let σ := (s:ℝ)*μ
  let native := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let demand := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  let pair := smoothedCorrectionPair b.grade w native.part native.chart native.cutoff p.position demand
  let Fbar := installedPosition F pair.1 σ
  ∃ wp : 0 < w, w ≤ 1 ∧ 2*w ≤ A.radius ∧
  (∀ i, let K := A.observationSet c s i
    let prior := nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s
    let fn := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
    (∀ k, 0 < k → k ≤ depth → ∀ z ∈ K,
      w^k*‖μ⁻¹ • iteratedFDeriv ℝ (k+2) prior z‖ ≤ chartPrice+2) ∧
    (∀ z ∈ K, ∀ v : X, α*‖v‖ ≤ ‖fderiv ℝ fn z v‖) ∧
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ K (fderiv ℝ fn) slopeCost ∧
    WeightedJetBound depth ⟨w,wp⟩ K (fderiv ℝ fn) slopeCost) ∧
  RegisteredComparisonRows j A qFrame 1 lowCost highCost c s hs g F μ b r depth p par

/-- Pay the slope, all projected rows and the common first derivative
before selecting a Hessian. The resulting single amplitude gate is
chosen before the actual multiplier. Higher width limits can depend
on that multiplier and the installed map, before any later test. -/
theorem registered_frozen_stage_prices (qFrame shape : ℕ) (shapePos : 1 ≤ shape)
    (L α guard chartPrice : ℝ) (ha : 0 < α) (hg : 0 < guard) (hc : 0 < chartPrice) :
    ∃ lowCost > (0:ℝ), ∃ slopeCost highCost : ℕ → ℕ → ℝ,
    (∀ r d, 1 ≤ slopeCost r d ∧ 0 < highCost r d) ∧
    ∀ H : ℝ, 0 < H → ∃ slopeLimit > (0:ℝ),
    ∀ (μ : ℝ), 0 < μ → μ ≤ 1 → μ ≤ slopeLimit →
    ∀ (F : M → Y), ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F →
    ∃ reserve : ℕ → ℕ → ℝ, (∀ r d, 0 < reserve r d) ∧
    ∀ (B : PhysicalTransferBlocks A) (plan : SpatialGridPriceBook),
      ObservedQuarticBlockPrices B (registeredBlockComparison plan) (registeredBlockVelocity plan) →
    ∀ (g : Draft.Metric n M) (c : «ι» → X) (s : Pos) (hs : (s:ℝ) ≤ 1),
      (∀ i z, z ∈ A.observationSet c s i → ∀ k ≤ shape,
        ‖μ⁻¹ • iteratedFDeriv ℝ (k+2)
          (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) z‖ ≤
            chartPrice+1+(if k=0 then H else 1)) →
    ∀ (r depth : ℕ) (p : State) (par : PhysicalFeedbackParameters n r)
      (tail : ℕ → ℝ) (order : ℕ), 0 < r → (r = 1 → depth ≤ shape) →
      PhysicalIterationStandard A c s hs B.block g F ((s:ℝ)*μ) r p →
      p.amplitude ≤ finiteExitCap A B tail guard hg r →
      ‖p.low A c s‖ < guard →
      PhysicalCorrectionOrderAt A c s B.block g F μ L α guard r order p →
      (2 ≤ r → p.width*p.amplitude^(B.block r).ε ≤ reserve r depth) →
        RegisteredFrozenStage j A qFrame c s hs g F μ (B.block r) r depth p par α
          chartPrice (slopeCost r depth) lowCost (highCost r depth) := by
  obtain ⟨lowCost,lowPos,highCost,highPos,first⟩ := exists_registered_comparison_rows
    j A qFrame shape shapePos α L chartPrice guard 1 ha hc.le hg zero_le_one
  choose slopeCost posSlope floor slopes using fun r depth : ℕ ↦
    registered_native_slope_price A (Checks.outputGrade (blockExponent r)) depth L chartPrice guard
  refine ⟨lowCost,lowPos,slopeCost,highCost,
    fun r d ↦ ⟨(le_max_right _ _).trans (floor r d),highPos r d⟩,?_⟩
  intro H hH
  obtain ⟨slopeLimit,posLimit,atSlope⟩ := first H hH.le
  refine ⟨slopeLimit,posLimit,?_⟩
  intro μ hp unit small F smooth
  obtain ⟨room,positive,frozen⟩ := atSlope μ hp small
  choose limit posLimit₁ unitLimit native using fun d ↦ native_late_normalized_jets A F smooth μ hp d
  let reserve := fun r d ↦ min (room r d) (limit d)
  refine ⟨reserve,fun r d ↦ lt_min (positive r d) (posLimit₁ d),?_⟩
  intro B plan book g c s hs original r depth p par tail order strict initial std cap low source late
  have price := book.prices r
  have allowed := cap.trans (finiteExitCap_le_uniform A B tail guard hg r)
  obtain ⟨wp,wu,buffer⟩ := physicalUniformThreshold_buffer A B.block tail guard hg r
    p.positive allowed p.width_pos p.width_le_one
  let w := p.width*p.amplitude^(B.block r).ε
  have prior (i : «ι») (k : ℕ) (pk : 0 < k) (hk : k ≤ depth)
      (z : X) (hz : z ∈ A.observationSet c s i) :
      w^k*‖μ⁻¹ • iteratedFDeriv ℝ (k+2)
        (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) z‖ ≤ chartPrice+2 := by
    by_cases eq : r = 1
    · have used := original i z hz k (hk.trans (initial eq))
      rw [if_neg pk.ne'] at used
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ wp.le wu)).trans
        (used.trans_eq (by ring))
    have bound : w ≤ limit depth := (late (by omega)).trans (min_le_right _ _)
    exact (native depth c s hs w wp.le bound i k pk hk z hz).trans (by linarith only [hc])
  have compare := frozen c s hs B.block g F smooth original r depth p par order tail strict
    price.1 price.2.1 std allowed low source
    (fun later ↦ (late later).trans (min_le_left _ _)) (fun _ ↦ prior)
  refine ⟨wp,wu,buffer,?_,?_⟩
  · intro i K prior₀ fn
    have lower (z : X) (hz : z ∈ K) (v : X) :=
      ((source.native_source hs).2.2 i z hz).1.2 v
    exact ⟨prior i,lower,slopes r depth c s hs B.block g F μ α smooth hp unit r order p
      price.1 low.le source wp wu buffer i (prior i)⟩
  unfold RegisteredComparisonRows
  intro w₀ σ demand atlas pair Fbar i col bound fn ref row z hz
  have full : depth ≤ if r=1 then shape else depth := by
    split
    · exact initial (by assumption)
    · exact le_rfl
  have read := compare i col bound z hz
  exact ⟨read.1,fun k pk hk ↦ read.2 k pk (hk.trans full)⟩

#print axioms RegisteredFrozenStage
#print axioms registered_frozen_stage_prices

section
variable {j A}
open Installation.PolarGap

/-- Restrict the actual tables to a subwindow after a column has been
chosen. The column enters the same smoothed normal row. -/
theorem RegisteredFrozenStage.on_observation_window {qFrame : ℕ} {c : «ι» → X} {s : Pos} {hs : (s:ℝ) ≤ 1}
    {g : Draft.Metric n M} {F : M → Y} {μ : ℝ} {b : TransferBlock}
    {r depth : ℕ} {p : State} {par : PhysicalFeedbackParameters n r}
    {α chartPrice slopeCost lowCost highCost : ℝ}
    (fields : RegisteredFrozenStage j A qFrame c s hs g F μ b r depth p par α
      chartPrice slopeCost lowCost highCost) :
  let w := p.width*p.amplitude^b.ε
  let σ := (s:ℝ)*μ
  let native := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let demand := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  let pair := smoothedCorrectionPair b.grade w native.part native.chart native.cutoff p.position demand
  let Fbar := installedPosition F pair.1 σ
  ∀ (wp : 0 < w) i, let K := A.observationSet c s i
    let fn := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
    ∀ U : CriticalEmbedding.E qFrame →L[ℝ] Y, ‖U‖ ≤ 1 →
    let ref := fun z ↦ (firstJetNormal (fderiv ℝ fn z)).starProjection.comp U
    let row := physicalMaterialShapeRow j μ fn ref
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame))
    ∀ O ⊆ K,
      (∀ z ∈ O, ∀ v : X, α*‖v‖ ≤ ‖fderiv ℝ fn z v‖) ∧
      WeightedJetBound depth ⟨w,wp⟩ O (fderiv ℝ fn) slopeCost ∧
      (∀ z ∈ O, ‖iteratedFDeriv ℝ 1 row z‖ ≤ lowCost ∧
        ∀ k, 0 < k → k ≤ depth → w^k*‖iteratedFDeriv ℝ k row z‖ ≤ highCost) := by
  intro w σ native demand pair Fbar wp i K fn U unit ref row O sub
  obtain ⟨_,_,_,slope,comparison⟩ := fields
  have cost := (slope i).2.2.2
  refine ⟨fun z hz ↦ (slope i).2.1 z (sub hz),
    ⟨cost.1,fun k hk z hz ↦ cost.2 k hk z (sub hz)⟩,?_⟩
  intro z hz
  have actual := comparison i U unit z (sub hz)
  exact ⟨actual.1,fun k pk hk ↦ (actual.2 k pk hk).1⟩

#print axioms RegisteredFrozenStage.on_observation_window
end

/-- Every further depth is chosen after the first edge and before
the obstruction. At stage one it is limited by the purchased shape. -/
def RegisteredMovingOutcome {Tag Test : Type*} [Fintype Tag] [Fintype Test]
    (collar : MaterialPhaseCollar A windows.window) (g : Draft.Metric n M)
    (plan : SpatialGridPriceBook) (B : PhysicalTransferBlocks A)
    (loss : ℕ → SamplingLosses Test) (menu : HistoryMenu Tag Test) (index : ℕ → ℕ)
    (packet : ℕ → Fin 3 → ℝ≥0) (owner : ℕ → Fin 2 → ℝ≥0) (gap : ℕ → Fin 3 → Pos)
    (L α guard : ℝ) (hg : 0 < guard) (metric : ℝ)
    (accepted paid common : ℕ → ℝ) (h : ℝ) (start : State)
    (F : M → Y) (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F)
    (s : Pos) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (c : «ι» → X) (hs : (s:ℝ) ≤ 1)
    (shape : ℕ) (chartPrice lowCost : ℝ) (slopeCost highCost : ℕ → ℕ → ℝ) : Prop :=
  let price := nativeInstalledReferencePrice g A
  let par := samplingAt (q:=q) j β u A windows plan
  let K := registeredMenuMove plan
  let fee := registeredMenuError plan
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
  ∀ (depth : ℕ → ℕ), depth 1 ≤ shape →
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
      RegisteredFrozenStage j A q c s hs g F μ (B.block r) r (depth r) p (par r) α
        chartPrice (slopeCost r (depth r)) lowCost (highCost r (depth r)) ∧
      QuarticFeedbackPassRows A B (nativeGridFeedbackDepth n) c s hs g F μ guard r p ∧
      IncomingReferenceRows A B.block c s F (fun _ _ ↦ price) (fun _ _ ↦ price) r p ∧
      FirstBlockFeedbackHessianAt A B (allQuarticOrders B (nativeGridFeedbackDepth n)) c s F r p ∧
      (¬ ∃ W, PricedQuarticWeights A c s hs B.block g F σ r (width r) p (K r) (fee r) W) ∧
      (¬ ∃ actual : FeedbackMaterialWindows A (ℕ ⊕ ℕ), Nonempty (FeedbackComponentWeights
        (reachedMixedPhysicalSite A B c s hs g F smooth μ hμ unit r (par r) p actual)
        (B.block (r+1)).grade (K r) (fee r))) ∧
      registeredSpatialReading (q:=q) j β u A windows plan B c s hs g F smooth μ hμ unit
        r p collar loss menu (index r) (packet r) (owner r) (gap r) ∧
      ∀ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (tag : Tag),
        let base := registeredBookSite (q:=q) j β u A windows plan B c s hs g F
          smooth μ hμ unit r p
        registeredTaggedReceiver (q:=q) j β u plan r base phase wave
          (packet r) (owner r) (gap r) (loss r) (menu r (plan.quoteHistory r) (index r) tag))

/-- The width used to fund a later derivative is intersected with
the caller's width only after the first packet and its fields are
fixed. The same schedule returns the actually paid failure state. -/
theorem RegisteredInstalledOutcome.with_frozen_rows {Tag Test : Type*} [Fintype Tag] [Fintype Test]
    (collar : MaterialPhaseCollar A windows.window) (g : Draft.Metric n M)
    (plan : SpatialGridPriceBook) (B : PhysicalTransferBlocks A)
    (loss : ℕ → SamplingLosses Test) (menu : HistoryMenu Tag Test) (index : ℕ → ℕ)
    (packet : ℕ → Fin 3 → ℝ≥0) (owner : ℕ → Fin 2 → ℝ≥0) (gap : ℕ → Fin 3 → Pos)
    (L α guard : ℝ) (hg : 0 < guard) (metric : ℝ)
    (accepted paid common : ℕ → ℝ) (h : ℝ) (start : State)
    (F : M → Y) (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F)
    (s : Pos) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (c : «ι» → X) (hs : (s:ℝ) ≤ 1)
    (shape : ℕ) (chartPrice lowCost : ℝ) (slopeCost highCost : ℕ → ℕ → ℝ)
    (outcome : RegisteredInstalledOutcome (q:=q) j β u A windows collar g plan B loss menu index packet owner
      gap L α guard hg metric accepted paid common h start F smooth s μ hμ unit c hs)
    (reserve : ℕ → ℕ → ℝ) (positive : ∀ r d, 0 < reserve r d)
    (rows : ∀ (r depth : ℕ) (p : State) (par : PhysicalFeedbackParameters n r)
      (tail : ℕ → ℝ) (order : ℕ), 0 < r → (r = 1 → depth ≤ shape) →
      PhysicalIterationStandard A c s hs B.block g F ((s:ℝ)*μ) r p →
      p.amplitude ≤ finiteExitCap A B tail guard hg r →
      ‖p.low A c s‖ < guard →
      PhysicalCorrectionOrderAt A c s B.block g F μ L α guard r order p →
      (2 ≤ r → p.width*p.amplitude^(B.block r).ε ≤ reserve r depth) →
        RegisteredFrozenStage j A q c s hs g F μ (B.block r) r depth p par α
          chartPrice (slopeCost r depth) lowCost (highCost r depth)) :
    RegisteredMovingOutcome (q:=q) j β u A windows collar g plan B loss menu index packet owner
      gap L α guard hg metric accepted paid common h start F smooth s μ hμ unit c hs
      shape chartPrice lowCost slopeCost highCost := by
  obtain ⟨first,zero,amp,edge,recorded,W,priced,move,afterFirst⟩ := outcome
  refine ⟨first,zero,amp,edge,recorded,W,priced,move,?_⟩
  intro depth initial lateCap lateWidth quota
  let limit := fun r ↦ min (lateWidth r) (reserve r (depth r))
  have funded (r : ℕ) (later : 2 ≤ r) : 0 < lateCap r ∧ 0 < limit r :=
    ⟨(quota r later).1,lt_min (quota r later).2 (positive r _)⟩
  obtain ⟨tables,tail,bounded,zeroAt,oneAt,head,next,reference,reader,limits,
    installed,same,cap₀,cap₁,allPaid,allLow,execution⟩ := afterFirst lateCap limit funded
  have controls (r : ℕ) (later : 2 ≤ r) :
      tail r ≤ lateCap r ∧ tail r ≤ lateWidth r ^ ((blockExponent r / (65/32:ℝ))⁻¹) := by
    have pos : 0 < blockExponent r := blockExponent_pos r
    exact ⟨(limits r later).1,(limits r later).2.trans
      (Real.rpow_le_rpow (funded r later).2.le (min_le_left _ _) (by positivity))⟩
  refine ⟨tables,tail,bounded,zeroAt,oneAt,head,next,reference,reader,controls,
    installed,same,cap₀,cap₁,allPaid,allLow,?_⟩
  rcases execution with attained | failed
  · exact Or.inl attained
  obtain ⟨r,p,std,small,strict,path,seen,originalPath,width,narrow,advanced,initialAmp,
    atCap,entered,accepted₁,metric₁,low,source,rest⟩ := failed
  have late (hr : 2 ≤ r) : p.width*p.amplitude^(B.block r).ε ≤ reserve r (depth r) :=
    (narrow hr).2.2.trans (min_le_right _ _)
  have money := rows r (depth r) p (samplingAt (q:=q) j β u A windows plan r) tail
    (allQuarticOrders B (nativeGridFeedbackDepth n) r) strict
    (fun eq ↦ by simpa only [eq] using initial) std entered low source late
  refine Or.inr ⟨r,p,std,small,strict,path,seen,originalPath,width,?_,advanced,initialAmp,
    atCap,entered,accepted₁,metric₁,low,source,money,rest⟩
  intro hr
  exact ⟨(narrow hr).1,(narrow hr).2.1.trans (min_le_left _ _),
    (narrow hr).2.2.trans (min_le_left _ _)⟩

#print axioms RegisteredMovingOutcome
#print axioms RegisteredInstalledOutcome.with_frozen_rows

section
variable {j β u A windows}

/-- Forget the width payment without changing the first edge,
the tail, or any of the recorded fields. -/
theorem RegisteredMovingOutcome.drop_rows {Tag Test : Type*} [Fintype Tag] [Fintype Test]
    {collar : MaterialPhaseCollar A windows.window} {g : Draft.Metric n M}
    {plan : SpatialGridPriceBook} {B : PhysicalTransferBlocks A}
    {loss : ℕ → SamplingLosses Test} {menu : HistoryMenu Tag Test} {index : ℕ → ℕ}
    {packet : ℕ → Fin 3 → ℝ≥0} {owner : ℕ → Fin 2 → ℝ≥0} {gap : ℕ → Fin 3 → Pos}
    {L α guard : ℝ} {hg : 0 < guard} {metric : ℝ}
    {accepted paid common : ℕ → ℝ} {h : ℝ} {start : State}
    {F : M → Y} {smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F}
    {s : Pos} {μ : ℝ} {hμ : 0 < μ} {unit : μ ≤ 1}
    {c : «ι» → X} {hs : (s:ℝ) ≤ 1}
    {shape : ℕ} {chartPrice lowCost : ℝ} {slopeCost highCost : ℕ → ℕ → ℝ}
    (result : RegisteredMovingOutcome (q:=q) j β u A windows collar g plan B loss menu index packet owner
      gap L α guard hg metric accepted paid common h start F smooth s μ hμ unit c hs
      shape chartPrice lowCost slopeCost highCost) :
    RegisteredInstalledOutcome (q:=q) j β u A windows collar g plan B loss menu index packet owner
      gap L α guard hg metric accepted paid common h start F smooth s μ hμ unit c hs := by
  obtain ⟨first,zero,amp,edge,recorded,W,priced,move,afterFirst⟩ := result
  refine ⟨first,zero,amp,edge,recorded,W,priced,move,?_⟩
  intro lateCap lateWidth quota
  obtain ⟨tables,tail,bounded,zeroAt,oneAt,head,next,reference,reader,limits,
    installed,same,cap₀,cap₁,allPaid,allLow,execution⟩ :=
    afterFirst (fun _ ↦ 0) (Nat.zero_le _) lateCap lateWidth quota
  refine ⟨tables,tail,bounded,zeroAt,oneAt,head,next,reference,reader,limits,
    installed,same,cap₀,cap₁,allPaid,allLow,?_⟩
  rcases execution with attained | failed
  · exact Or.inl attained
  obtain ⟨r,p,std,small,strict,path,seen,originalPath,width,narrow,advanced,initialAmp,
    atCap,entered,accepted₁,metric₁,low,source,_,rest⟩ := failed
  exact Or.inr ⟨r,p,std,small,strict,path,seen,originalPath,width,narrow,advanced,initialAmp,
    atCap,entered,accepted₁,metric₁,low,source,rest⟩

#print axioms RegisteredMovingOutcome.drop_rows
end

#print axioms RegisteredInstalledOutcome
#print axioms registered_first_comparison
#print axioms registered_restrict_after_first
#print axioms exists_registered_executed_run

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Incidence.ActualCopies DirectedMasterFunding
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance runRelClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance runSquareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance


open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) registeredRunChartFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open Installation.FiniteInstallationFamily

open scoped Manifold
open NativeStress
open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)
variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}

private abbrev registeredRunRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "bCount" => «D».beforePulse
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
local notation "ψ" => originalPaidCopyWeight core copies

open Installation.PolarGap
private local instance registeredNormalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _
variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable [DecidableEq «ι»]
variable {atlas rawSmooth core copies}
open scoped NNReal
local notation:max "ord" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation:max "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation:max "termR" τ:arg t:arg => totalRatio τ t

local notation:max "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held
local notation:max "recipe" held:arg => registeredRunRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := held) (weight := weight) (χ := χ)
local notation:max "col" held:arg v:arg pl:arg => actualGraphColumns (recipe held) f v physicalHeight s (OriginalGraphAt.immersive pl) (OriginalGraphAt.door pl) weak member₄
local notation:max "criticalF" v:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph v height s)

/-- Use the fiber norm of the prescribed metric, just as in OriginalInstalledHeight. -/
private local instance (priority := 2100) registeredRunTangentNorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [h : Bundle.RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology (h.g.continuousAt x) (h.g.isVonNBounded x)
local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

open SpatialGridPriceBook
local notation "Pos" => {t : ℝ // 0 < t}
universe uMenu

variable {RunRow RunColumn BasisIndex : Type*} {qFrame : ℕ}
    [NormedAddCommGroup RunRow] [InnerProductSpace ℝ RunRow] [FiniteDimensional ℝ RunRow]
    [NormedAddCommGroup RunColumn] [NormedSpace ℝ RunColumn]
    [Fintype BasisIndex] [DecidableEq BasisIndex]
    (identify : RunRow ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis BasisIndex ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (axis : Module.Basis BasisIndex ℝ RunColumn)
    (windows : MixedPriceGeometry atlas)


/-- The terminal price is fixed before the menu. The prefix Hessian
price is fixed before choosing a ratio or an amplitude. The measured
map comes from these same prices and supplies the actual first edge. -/
theorem elect_registered_curvature_runs {Test : Type*} [Fintype Test]
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (support : MaterialPhaseCollar atlas windows.window)
    (inside : ∀ i, tsupport (atlas.part i) ⊆ windows.window i)
    (cut : ∀ i z, |atlas.cutoff i z| ≤ 1) (hcb : 0 < cb) (hdb : 0 < db)
    {radius : ℝ} (hr : 0 < radius) (loss : ℕ → SamplingLosses Test)
    (floor : ℕ → ℝ) (rawRate : ℕ → Pos) (conversion : Pos) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
    let minimum := fun i ↦ max 1 (floor i)
    ∃ orders : ℕ → SamplingOrders, ∀ requested : ℕ,
    let order := nativeProtectedOrder n requested
    ∃ collar : PrefixChartCollars atlas bCount, ∃ charge > (0:ℝ),
    ∃ chartPrice > (0:ℝ),
    ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧ guard ≤ radius ∧
      guard ≤ nativeCommonHeightGuard g atlas cut h₇ hcb hdb radius ∧
    ∃ lowCost > (0:ℝ), ∃ slopeCost highCost : ℕ → ℕ → ℝ,
    (∀ r d, 1 ≤ slopeCost r d ∧ 0 < highCost r d) ∧
    ∃ (metric : ℝ) (mpos : 0 < metric), metric ≤ 1/2 ∧ WeightMetricAllowance g atlas metric ∧
    ∀ {Tag : Type uMenu} [Fintype Tag] (menu : HistoryMenu Tag Test) (required : HistoryFloor),
    let allowed := QuotedModeEntry (q:=qFrame) identify dual axis atlas windows support orders loss minimum rawRate conversion
    let billed := HistoryModeEntry (q:=qFrame) identify dual axis atlas windows support orders loss minimum rawRate conversion
      (HistoryMenu.tariff menu) required
    let receipt := MenuReceipt (q:=qFrame) identify dual axis atlas windows support orders loss minimum rawRate conversion
      menu required
    ∃ plan : SpatialGridPriceBook, plan.InitialMeanPaid ∧ (∀ i, allowed i plan) ∧
      (∀ i, billed i plan) ∧ ∃ index : ℕ → ℕ, (∀ i, receipt i (index i) plan) ∧
      (∀ i (other : SpatialGridPriceBook), (∀ t ≤ i, other.AgreesAt plan t) →
        receipt i (index i) other) ∧
      (∀ r, samplingAt (q:=qFrame) identify dual axis atlas windows plan r =
        earlySampling (q:=qFrame) identify dual axis atlas windows r (loss r)) ∧
      ∃ blocks : PhysicalTransferBlocks atlas,
        ObservedQuarticBlockPrices blocks (registeredBlockComparison plan) (registeredBlockVelocity plan) ∧
        (∀ r, CorrectionSourceObservation atlas (blocks.block r)
          (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      let G := max (order+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
      1 ≤ (registeredMenuError plan 0 1:ℝ) ∧ (4:ℝ)*1 ≤ ((blocks.block 0).comparisonPrice:ℝ) ∧
      max 1 (blocks.block 1).grade ≤ G ∧
      ∃ (limit : ℝ) (hlim : 0 < limit), limit ≤ 1 ∧
      ∀ (packet : ℕ → Fin 3 → ℝ≥0) (owner : ℕ → Fin 2 → ℝ≥0)
        (gap : ℕ → Fin 3 → Pos) (request : ℕ → Pos),
      let common := fun r ↦ registeredReceiverCap (q:=qFrame) identify dual axis atlas windows support
        plan r (packet r) (owner r) (gap r)
      let commonPos := fun r ↦ (registered_receiver_cap_spec (q:=qFrame) identify dual axis atlas windows support
        plan r (packet r) (owner r) (gap r)).1
      let submit := fun r ↦ min (request r : ℝ) (common r)
      let req := fun r ↦ lt_min (request r).property (commonPos r)
      let accepted := weightInitialAllowance submit limit
      let acceptPos := weightInitialAllowance_pos req hlim
      let ask := weightInitialAllowance accepted metric
      let positive := weightInitialAllowance_pos acceptPos mpos
      let paid := nativeFirstGridBudget atlas blocks ask common guard hg
      let paidPos := fun k ↦ (nativeFirstGridBudget_bounds atlas blocks ask common positive commonPos guard hg k).1
      let h := installedQuarticAmplitude atlas blocks paid guard hg
      let spec := nativeFirstGridBudget_entrance atlas blocks ask common positive commonPos guard hg
      let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
      weightInitialAllowance paid metric = paid ∧
      let firstTolerance := nativeFirstMetricPrice atlas (blocks.block 1).grade ⟨1,zero_lt_one⟩ ⟨h,spec.1⟩
      ∃ (fine : ℕ → ℝ) (finePos : ∀ k, 0 < fine k),
      let fineAmp := installedQuarticAmplitude atlas blocks fine guard hg
      (∀ k, fine k ≤ paid k) ∧ (∀ k, 0 < k → fine k = paid k) ∧
      weightInitialAllowance fine metric = fine ∧ fineAmp ≤ h ∧ fineAmp/h ≤ (firstTolerance:ℝ) ∧
      let fineRequest := weightInitialAllowance fine metric
      let hp := weightInitialAllowance_pos finePos mpos
      let entrance := installedQuarticAmplitude atlas blocks fineRequest guard hg
    ∃ threshold≥(1:ℝ),∀ held≥threshold,
    ∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
    ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
    ∃ hessian > (0:ℝ), ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
    ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
    ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ maxA≤1 ∧ ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,
      ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
      ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
      let μ := A*(termR τ t)
      ∃ (slopePos : 0 < μ) (unit : μ ≤ 1),
      ∀ bound > (0:ℝ),
      ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
      RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u μ entrance (blocks.block 0).grade base ∧
      ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
        let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
        let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
          (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
        NativePrefixPayment collar (recipe held) bank₀ (criticalF u) (blocks.block 0).grade t τ (entrance/4) A base width p e ∧
        ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
          let last := registeredInstalledTerminal (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (e:ℝ)≤bound ∧ (e:ℝ)≤1 ∧
          ∃ installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=fineRequest) (hα:=hp)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db last e μ,
          (∀ (centers : «ι» → Model) (i : «ι») (y : Model), y∈atlas.observationSet centers e i →
            ∀ j≤G, ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((e:ℝ)*μ) last
              (atlas.nativeCharts centers e i)) y‖ ≤ installedQuarticAmplitude atlas blocks fine guard hg) ∧
          (∀ (centers : «ι» → Model) (i : «ι») (y : Model), y∈atlas.observationSet centers e i →
            ∀ j : ℕ, 1≤j → j≤G → ‖iteratedFDeriv ℝ (j+1)
              (nativePosition (last ∘ ((atlas.chart i).symm : Model → M)) (centers i) e) y‖≤1/2) ∧
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=paid) (hα:=paidPos)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db last e μ ∧
          (∀ centers : «ι» → Model, ∀ i y, y ∈ atlas.observationSet centers e i →
            ∀ k ≤ order, ‖μ⁻¹ • iteratedFDeriv ℝ (k+2)
              (nativePosition (last ∘ ((atlas.chart i).symm : Model → M)) (centers i) e) y‖ ≤
                chartPrice+1+(if k=0 then hessian else 1)) ∧
          (∀ centers : «ι» → Model, ∀ he : (e:ℝ) ≤ 1,
            (∀ i y, y ∈ atlas.observationSet centers e i → ∀ k ≤ (blocks.block 0).grade,
              ‖iteratedFDeriv ℝ k (chartTensorField (atlas.nativeCharts centers e i)
                (originalTransferDemand g last ((e:ℝ)*μ) h).val) y‖ ≤ (firstTolerance:ℝ)) ∧
            RegisteredMovingOutcome (q:=qFrame) identify dual axis atlas windows support g plan
              blocks loss menu index packet owner gap L α guard hg metric accepted paid common h start
              last installed.1 e μ slopePos unit centers he order chartPrice lowCost slopeCost highCost) ∧
          OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
            (analytic:=fineRequest) (hα:=hp) (guard:=guard) (hg:=hg) ∧
          OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
          ∃ err : ℝ,PrefixInitialData collar (recipe held) bank₀ (criticalF u) G A base upper lower initialPrice err ∧
            FixedPrefixChartPrices collar (recipe held) bank₀ (criticalF u) G t τ (entrance/4) A
              base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(entrance/4)/((bCount:ℝ)+2) ∧
            (∀ i,PrefixChartReadings (recipe held) bank₀ (criticalF u) (atlas.chart i) (collar.patch i) G width p
              (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
            ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
              (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
              FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
                (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
                (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
                (U:=collar) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
                i center (starts i center) order (hist i) (fees i) bill := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro distance minimum
  obtain ⟨orders,atOrder⟩ :=
    exists_registered_executed_run (q:=qFrame) identify dual axis atlas windows support inside
      g cut h₇ (fun x => s • height x) hcb hdb hr loss floor rawRate conversion
  refine ⟨orders,?_⟩
  intro requested order
  obtain ⟨collar,charge,chargePos,_,atBlocks⟩ :=
    elect_original_components_before_blocks (atlas:=atlas) (hh:=hh) (seed:=seed)
      (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (fun grade => grade) (fun _ => le_rfl) order refSmooth refImm regular ranged hsf hds hd
      outer layer (@firsts) hn hz solved prices
  obtain ⟨chartPrice,pricePos,chartPrices⟩ := elected_original_atlas_terminal_price_before_history
    («D»:=«D») (seed:=seed) (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (atlas₁:=atlas) (B₁:=B) (spr₁:=spray) (q₁:=q)
    (order+1) collar charge chargePos.le rawSmooth hsf hd hds
  refine ⟨collar,charge,chargePos,chartPrice,pricePos,?_⟩
  obtain ⟨L,α,guard,hg,hL,hα,small,original,atMenu⟩ := atOrder requested
  have firstOrder : 1 ≤ order := le_max_left _ _
  obtain ⟨lowCost,hLow,slopeCost,highCost,positiveCosts,slopeAt⟩ :=
    registered_frozen_stage_prices identify atlas qFrame order firstOrder L α guard chartPrice
      hα hg pricePos
  obtain ⟨metric,mpos,half,geometry,_⟩ := exists_prepaid_weight_geometry g atlas
  refine ⟨L,α,guard,hg,hL,hα,small,original,lowCost,hLow,slopeCost,highCost,positiveCosts,
    metric,mpos,half,geometry,?_⟩
  intro Tag finite menu required allowed billed receipt
  obtain ⟨plan,initial,possible,marked,index,receipts,stable,early,blocks,ticket,observe,
    firstFee,comparison,enough,limit,hlim,limitOne,atPacket⟩ := atMenu menu required
  refine ⟨plan,initial,possible,marked,index,receipts,stable,early,blocks,ticket,observe,?_⟩
  intro G
  have gradeOK : order+1 ≤ G := le_max_left _ _
  have current : (blocks.block 0).grade ≤ G :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have atRequest := atBlocks blocks G current le_rfl
  refine ⟨firstFee,comparison,enough,limit,hlim,limitOne,?_⟩
  intro packet owner gap request common commonPos submit req accepted acceptPos ask positive paid
    paidPos h spec start
  obtain ⟨paidMetric,fine,finePos,below,later,same,closer,ratio,execute⟩ :=
    atPacket packet owner gap request metric mpos
  refine ⟨paidMetric,?_⟩
  intro firstTolerance
  refine ⟨fine,finePos,?_⟩
  intro fineAmp
  refine ⟨below,later,same,closer,ratio,?_⟩
  intro fineRequest hp entrance
  obtain ⟨threshold,large,elect⟩ :=
    atRequest fineRequest hp guard hg metric geometry (min_le_right _ _)
  refine ⟨threshold,large,?_⟩
  intro held high
  obtain ⟨initialPrice,hi,upper,lower,hl,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,atRatio⟩ :=
    elect held high
  have ph := contMDiff_pi_module_iff.mp solved.2.1
  obtain ⟨H,hH,r₁,hr₁,prefixWindow⟩ := original_prefix_window_before_chart_grade collar
    (recipe held) (fun i => ph i.castSucc) (ph (Fin.last bCount)) order upper lower
    initialPrice stages hl ((by norm_num : (0:ℝ) ≤ 2).trans hi) hs.le
  obtain ⟨r₂,hr₂,s₂,hs₂,terminal⟩ := chartPrices hist
  obtain ⟨slopeLimit,slopePositive,atSlope⟩ := slopeAt H hH
  refine ⟨initialPrice,hi,upper,lower,hl,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,H,hH,?_⟩
  intro ratioCap ratioPos amplitudeCap ampPos
  obtain ⟨τ,hτ,within,t,ht,maxA,hmax,under,fee,hfee,atAmplitude⟩ :=
    atRatio (min ratioCap (min r₁ r₂)) (lt_min ratioPos (lt_min hr₁ hr₂))
      (min amplitudeCap (min s₂ (min slopeLimit 1)))
      (lt_min ampPos (lt_min hs₂ (lt_min slopePositive zero_lt_one)))
  have rates := within.trans (min_le_right _ _)
  have amounts := under.trans (min_le_right _ _)
  have limited := amounts.trans (min_le_right _ _)
  have narrow : maxA ≤ 1 := limited.trans (min_le_right _ _)
  refine ⟨τ,hτ,within.trans (min_le_left _ _),t,ht,maxA,hmax,under.trans (min_le_left _ _),
    narrow,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,history⟩ := atAmplitude A hA
  refine ⟨η,hη,u,pl,?_⟩
  intro μ
  have unitA : A ∈ Ioc (0:ℝ) 1 := ⟨hA.1,hA.2.le.trans narrow⟩
  have slopePos : 0 < μ := mul_pos hA.1 (mul_pos hτ.1 (Finset.prod_pos fun j _ => (ht j).1))
  have short : μ ≤ A := by
    have ratios : (∏ j, t j) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2)
    exact mul_le_of_le_one_right hA.1.le ((mul_le_of_le_one_right hτ.1.le ratios).trans hτ.2)
  have unit := short.trans unitA.2
  have amp : μ ≤ s₂ := short.trans (hA.2.le.trans (amounts.trans (min_le_left _ _)))
  have reserved : μ ≤ slopeLimit := short.trans (hA.2.le.trans (limited.trans (min_le_left _ _)))
  let bank := criticalHistoryColumns «D» h₇ (col held u pl)
  obtain ⟨baseCap,basePos,graph⟩ := prefixWindow A τ t unitA hτ (rates.trans (min_le_left _ _))
    ht bank (criticalF u) pl.graph_smooth
  refine ⟨slopePos,unit,?_⟩
  intro bound widthPos
  obtain ⟨_,_,base,baseSmall,baseOne,rawRows,width,p,e,prefix,doors,controlled,bounded,installed,
    measured,positiveRows,correction,originalHeight,priced⟩ :=
    OriginalTightSeedHistoryWithAllRowsAtOrder.embedded_start
      (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (U:=collar) (pl:=pl)
      (analytic:=fineRequest) (hα:=hp) (guard:=guard) (hg:=hg)
      current history hτ ht unitA same (min bound baseCap) (lt_min widthPos basePos) distance
  refine ⟨base,baseSmall.trans (min_le_left _ _),baseOne,rawRows,width,p,e,?_⟩
  intro bank₀ run
  refine ⟨prefix,doors,?_⟩
  intro last
  obtain ⟨replay,atCenters⟩ := execute last e μ slopePos unit installed
  obtain ⟨reserve,positiveReserve,serve⟩ :=
    atSlope μ slopePos unit reserved last installed.1
  have divided (centers : «ι» → Model) (i : «ι») (y : Model)
      (seen : y ∈ atlas.observationSet centers e i) (k : ℕ) (hk : k ≤ order) :
      ‖μ⁻¹ • iteratedFDeriv ℝ (k+2)
        (nativePosition (last ∘ ((atlas.chart i).symm : Model → M)) (centers i) e) y‖ ≤
        chartPrice+1+(if k=0 then H else 1) := by
    obtain ⟨err,ini,stagesAt,cap,_,_,starts,atWindow⟩ := priced
    obtain ⟨good,covered,_,_,old,_,whole,_⟩ := atWindow i (centers i)
    have visible : centers i+(e:ℝ) • y ∈ tsupport (atlas.cutoff i) := by
      change y ∈ tsupport (nativeOuterCutoff (atlas.cutoff i) (centers i) e) at seen
      rwa [nativeOuterCutoff_tsupport] at seen
    have jets := terminal i (ord t) (pulseR t) (termR τ t) held _ _ _ rfl
      (original_window_lower_order good gradeOK) covered (rates.trans (min_le_right _ _)) amp
    exact graph G gradeOK (entrance/4) err column base width p e
      (baseSmall.trans (min_le_right _ _)) baseOne ini stagesAt prefix i (centers i)
      (Register n) _ (Fin bCount) (Fin 2) _ _ _ _ good rfl old _ _ whole chartPrice jets
      y visible (collar.observes i visible) k hk
  refine ⟨controlled.trans (min_le_left _ _),bounded,installed,measured,positiveRows,replay,divided,
    ?_,correction,originalHeight,priced⟩
  intro centers he
  obtain ⟨normalized,realizeRun⟩ := atCenters centers he
  have executed := realizeRun (measured centers) (positiveRows centers)
  exact ⟨normalized,RegisteredInstalledOutcome.with_frozen_rows (q:=qFrame) identify dual axis
    atlas windows support g plan blocks loss menu index packet owner gap L α guard hg metric
    accepted paid common h start last installed.1 e μ slopePos unit centers he order chartPrice
    lowCost slopeCost highCost executed reserve positiveReserve
    (serve blocks plan ticket g centers e he (divided centers))⟩

#print axioms elect_registered_curvature_runs

/-- A single election supplies the smooth installation and the actual
iteration. Its pulse widths, correction table, funded windows and first
fields all belong to the same realization of the graph. -/
theorem elect_registered_installed_runs {Test : Type*} [Fintype Test]
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (support : MaterialPhaseCollar atlas windows.window)
    (inside : ∀ i, tsupport (atlas.part i) ⊆ windows.window i)
    (cut : ∀ i z, |atlas.cutoff i z| ≤ 1) (hcb : 0 < cb) (hdb : 0 < db)
    {radius : ℝ} (hr : 0 < radius) (loss : ℕ → SamplingLosses Test)
    (floor : ℕ → ℝ) (rawRate : ℕ → Pos) (conversion : Pos) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
    let minimum := fun i ↦ max 1 (floor i)
    ∃ orders : ℕ → SamplingOrders, ∀ requested : ℕ,
    let order := nativeProtectedOrder n requested
    ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧ guard ≤ radius ∧
      guard ≤ nativeCommonHeightGuard g atlas cut h₇ hcb hdb radius ∧
    ∃ (metric : ℝ) (mpos : 0 < metric), metric ≤ 1/2 ∧ WeightMetricAllowance g atlas metric ∧
    ∀ {Tag : Type uMenu} [Fintype Tag] (menu : HistoryMenu Tag Test) (required : HistoryFloor),
    let allowed := QuotedModeEntry (q:=qFrame) identify dual axis atlas windows support orders loss minimum rawRate conversion
    let billed := HistoryModeEntry (q:=qFrame) identify dual axis atlas windows support orders loss minimum rawRate conversion
      (HistoryMenu.tariff menu) required
    let receipt := MenuReceipt (q:=qFrame) identify dual axis atlas windows support orders loss minimum rawRate conversion
      menu required
    ∃ plan : SpatialGridPriceBook, plan.InitialMeanPaid ∧ (∀ i, allowed i plan) ∧
      (∀ i, billed i plan) ∧ ∃ index : ℕ → ℕ, (∀ i, receipt i (index i) plan) ∧
      (∀ i (other : SpatialGridPriceBook), (∀ t ≤ i, other.AgreesAt plan t) →
        receipt i (index i) other) ∧
      (∀ r, samplingAt (q:=qFrame) identify dual axis atlas windows plan r =
        earlySampling (q:=qFrame) identify dual axis atlas windows r (loss r)) ∧
      ∃ blocks : PhysicalTransferBlocks atlas,
        ObservedQuarticBlockPrices blocks (registeredBlockComparison plan) (registeredBlockVelocity plan) ∧
        (∀ r, CorrectionSourceObservation atlas (blocks.block r)
          (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      let G := max (order+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
      ∃ collar : PrefixChartCollars atlas bCount, ∃ charge > (0:ℝ),
      1 ≤ (registeredMenuError plan 0 1:ℝ) ∧ (4:ℝ)*1 ≤ ((blocks.block 0).comparisonPrice:ℝ) ∧
      max 1 (blocks.block 1).grade ≤ G ∧
      ∃ (limit : ℝ) (hlim : 0 < limit), limit ≤ 1 ∧
      ∀ (packet : ℕ → Fin 3 → ℝ≥0) (owner : ℕ → Fin 2 → ℝ≥0)
        (gap : ℕ → Fin 3 → Pos) (request : ℕ → Pos),
      let common := fun r ↦ registeredReceiverCap (q:=qFrame) identify dual axis atlas windows support
        plan r (packet r) (owner r) (gap r)
      let commonPos := fun r ↦ (registered_receiver_cap_spec (q:=qFrame) identify dual axis atlas windows support
        plan r (packet r) (owner r) (gap r)).1
      let submit := fun r ↦ min (request r : ℝ) (common r)
      let req := fun r ↦ lt_min (request r).property (commonPos r)
      let accepted := weightInitialAllowance submit limit
      let acceptPos := weightInitialAllowance_pos req hlim
      let ask := weightInitialAllowance accepted metric
      let positive := weightInitialAllowance_pos acceptPos mpos
      let paid := nativeFirstGridBudget atlas blocks ask common guard hg
      let paidPos := fun k ↦ (nativeFirstGridBudget_bounds atlas blocks ask common positive commonPos guard hg k).1
      let h := installedQuarticAmplitude atlas blocks paid guard hg
      let spec := nativeFirstGridBudget_entrance atlas blocks ask common positive commonPos guard hg
      let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
      weightInitialAllowance paid metric = paid ∧
      let firstTolerance := nativeFirstMetricPrice atlas (blocks.block 1).grade ⟨1,zero_lt_one⟩ ⟨h,spec.1⟩
      ∃ (fine : ℕ → ℝ) (finePos : ∀ k, 0 < fine k),
      let fineAmp := installedQuarticAmplitude atlas blocks fine guard hg
      (∀ k, fine k ≤ paid k) ∧ (∀ k, 0 < k → fine k = paid k) ∧
      weightInitialAllowance fine metric = fine ∧ fineAmp ≤ h ∧ fineAmp/h ≤ (firstTolerance:ℝ) ∧
      let fineRequest := weightInitialAllowance fine metric
      let hp := weightInitialAllowance_pos finePos mpos
      let entrance := installedQuarticAmplitude atlas blocks fineRequest guard hg
    ∃ threshold≥(1:ℝ),∀ held≥threshold,
    ∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
    ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
    ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
    ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc (0:ℝ) 1) ∧
    ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧ maxA≤1 ∧ ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,
      ∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
      ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
      let μ := A*(termR τ t)
      ∃ (slopePos : 0 < μ) (unit : μ ≤ 1),
      ∀ bound > (0:ℝ),
      ∃ base : Installation.FiniteInstallationFamily.Scale,(base:ℝ)≤bound ∧ (base:ℝ)≤1 ∧
      RawHorizontalNativeTables atlas g₀ ((debit held τ t).family A) u μ entrance (blocks.block 0).grade base ∧
      ∃ (width : Fin bCount → Installation.FiniteInstallationFamily.Scale) (p e : Installation.FiniteInstallationFamily.Scale),
        let bank₀ := criticalHistoryColumns «D» h₇ (col held u pl)
        let run := realize (n:=n) (recipe held) (col held u pl) (referenceGraph u physicalHeight s) width
          (fun i => A*prefixRatio t i.castSucc) p (A*(pulseR t))
        NativePrefixPayment collar (recipe held) bank₀ (criticalF u) (blocks.block 0).grade t τ (entrance/4) A base width p e ∧
        ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
          let last := registeredInstalledTerminal (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
          (e:ℝ)≤bound ∧ (e:ℝ)≤1 ∧
          ∃ installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=fineRequest) (hα:=hp)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db last e μ,
          (∀ (centers : «ι» → Model) (i : «ι») (y : Model), y∈atlas.observationSet centers e i →
            ∀ j≤G, ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((e:ℝ)*μ) last
              (atlas.nativeCharts centers e i)) y‖ ≤ installedQuarticAmplitude atlas blocks fine guard hg) ∧
          (∀ (centers : «ι» → Model) (i : «ι») (y : Model), y∈atlas.observationSet centers e i →
            ∀ j : ℕ, 1≤j → j≤G → ‖iteratedFDeriv ℝ (j+1)
              (nativePosition (last ∘ ((atlas.chart i).symm : Model → M)) (centers i) e) y‖≤1/2) ∧
          EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=paid) (hα:=paidPos)
            (guard:=guard) (hg:=hg) (fun x => s • height x) cb db last e μ ∧
          (∀ centers : «ι» → Model, ∀ he : (e:ℝ) ≤ 1,
            (∀ i y, y ∈ atlas.observationSet centers e i → ∀ k ≤ (blocks.block 0).grade,
              ‖iteratedFDeriv ℝ k (chartTensorField (atlas.nativeCharts centers e i)
                (originalTransferDemand g last ((e:ℝ)*μ) h).val) y‖ ≤ (firstTolerance:ℝ)) ∧
            RegisteredInstalledOutcome (q:=qFrame) identify dual axis atlas windows support g plan
              blocks loss menu index packet owner gap L α guard hg metric accepted paid common h start
              last installed.1 e μ slopePos unit centers he) ∧
          OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=blocks)
            (analytic:=fineRequest) (hα:=hp) (guard:=guard) (hg:=hg) ∧
          OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
            (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
            (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
            (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) ∧
          ∃ err : ℝ,PrefixInitialData collar (recipe held) bank₀ (criticalF u) G A base upper lower initialPrice err ∧
            FixedPrefixChartPrices collar (recipe held) bank₀ (criticalF u) G t τ (entrance/4) A
              base width p upper lower stages column err ∧ ∃ cap : ℝ,cap≤τ^2*(entrance/4)/((bCount:ℝ)+2) ∧
            (∀ i,PrefixChartReadings (recipe held) bank₀ (criticalF u) (atlas.chart i) (collar.patch i) G width p
              (fun i => A*prefixRatio t i.castSucc) (A*(pulseR t)) (A/(base:ℝ)) upper lower column cap) ∧
            ∃ starts : «ι» → Model → Window (Register n) (physicalTerminalLabels (debit held τ t))
              (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n),∀ i center,
              FundedReferenceWindowAt (hh:=hh) (place:=pl) (seed:=seed) (q:=q) (spray:=spray)
                (ratios:=ord t) (rp:=pulseR t) (rt:=termR τ t) (strength:=held)
                (width:=width) (pulseWidth:=p) (terminalWidth:=e) (doors:=doors)
                (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
                (U:=collar) (J:=G) (charge:=charge) (fund:=fund) (cap:=cap) (τ:=τ)
                i center (starts i center) order (hist i) (fees i) bill := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro distance minimum
  obtain ⟨orders,select⟩ := elect_registered_curvature_runs
    (atlas:=atlas) (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (qFrame:=qFrame) identify dual axis windows
    refSmooth refImm regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices
    support inside cut hcb hdb hr loss floor rawRate conversion distance
  refine ⟨orders,?_⟩
  intro requested order
  obtain ⟨collar,charge,hcharge,_,_,L,α,guard,hg,hL,hα,small,original,
    _,_,_,_,_,metric,mpos,half,geometry,atMenu⟩ := select requested
  refine ⟨L,α,guard,hg,hL,hα,small,original,metric,mpos,half,geometry,?_⟩
  intro Tag finite menu required allowed billed receipt
  obtain ⟨plan,initial,possible,marked,index,receipts,stable,early,blocks,ticket,observe,
    firstFee,comparison,enough,limit,hlim,limitOne,atPacket⟩ := atMenu menu required
  refine ⟨plan,initial,possible,marked,index,receipts,stable,early,blocks,ticket,observe,?_⟩
  intro G
  refine ⟨collar,charge,hcharge,firstFee,comparison,enough,limit,hlim,limitOne,?_⟩
  intro packet owner gap request common commonPos submit req accepted acceptPos ask positive paid
    paidPos h spec start
  obtain ⟨paidMetric,fine,finePos,below,later,same,closer,ratio,threshold,large,elect⟩ :=
    atPacket packet owner gap request
  refine ⟨paidMetric,fine,finePos,below,later,same,closer,ratio,threshold,large,?_⟩
  intro held high
  obtain ⟨initialPrice,hi,upper,lower,hl,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,_,_,atRatio⟩ :=
    elect held high
  refine ⟨initialPrice,hi,upper,lower,hl,stages,hs,column,hc,fund,hf,hist,fees,bill,hb,?_⟩
  intro ratioCap ratioPos amplitudeCap ampPos
  obtain ⟨τ,hτ,within,t,ht,maxA,hmax,under,one,fee,hfee,atAmplitude⟩ :=
    atRatio ratioCap ratioPos amplitudeCap ampPos
  refine ⟨τ,hτ,within,t,ht,maxA,hmax,under,one,fee,hfee,?_⟩
  intro A hA
  obtain ⟨η,hη,u,pl,slopePos,unit,atWidth⟩ := atAmplitude A hA
  refine ⟨η,hη,u,pl,slopePos,unit,?_⟩
  intro bound widthPos
  obtain ⟨base,baseSmall,baseOne,rawRows,width,p,e,prefix,doors,controlled,bounded,
    installed,measured,positiveRows,replay,_,executed,rest⟩ := atWidth bound widthPos
  exact ⟨base,baseSmall,baseOne,rawRows,width,p,e,prefix,doors,controlled,bounded,
    installed,measured,positiveRows,replay,
    (fun centers he ↦ ⟨(executed centers he).1,
      RegisteredMovingOutcome.drop_rows (executed centers he).2⟩),rest⟩

#print axioms elect_registered_installed_runs

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
