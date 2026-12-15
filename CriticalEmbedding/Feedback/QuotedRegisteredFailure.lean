import CriticalEmbedding.Feedback.QuotedGridExecution
import CriticalEmbedding.Coefficients.NativeRegisteredSpatialBook

/-!
# The first obstruction with the original registered tariffs

Select the menu and charge the sum of earlier blocks using the very
same four prices which will fund the first physical movement.  On
failure this gives the registered receiver at that same state, not
at an independently quoted state with comparable amplitude.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff NNReal BigOperators
open _root_.CriticalEmbedding.Endpoint Installation Convergence Convergence.Smoothing
  Correction.Phase1 Correction.IntegerCarriers Convergence.RegisteredGridSpectrum
  SpatialGridPriceBook

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {L S J V M : Type*}
  [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open _root_.CriticalEmbedding.Reference
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 10000

@[reducible] private local instance quotedRegisteredFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance quotedRegisteredFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

def registeredPriorFloor (extra : HistoryFloor) : HistoryFloor :=
  fun r history ↦ max (extra r history)
    (∑ i : Fin r,
      let Q := history i
      let K : Fin 4 → ℝ≥0 := Fin.cases (max 1 Q.primaryK) (fun l ↦ Q.seed.meanMovement l + 2)
      let fee : Fin 4 → ℝ≥0 := Fin.cases (max 1 Q.primaryFee) (fun l ↦ Q.seed.meanError l + 2)
      (quarticBlockComparisonPrice (samplingGrade i.val) K fee:ℝ) +
        (quarticBlockVelocityPrice K:ℝ))

variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ V)
  (ag : BufferedScalarAtlas L n M) (geo : MixedPriceGeometry ag)

theorem registered_prior_at_menu {Test Tag : Type*} [Fintype Test] [Fintype Tag]
    (collar : MaterialPhaseCollar ag geo.window) {loss : ℕ → SamplingLosses Test}
    {orders : ℕ → SamplingOrders} {minimum : ℕ → ℝ} {raw : ℕ → Pos} {metric : Pos}
    {menu : HistoryMenu Tag Test} {extra : HistoryFloor} {book : SpatialGridPriceBook}
    {r k : ℕ} {blocks : PhysicalTransferBlocks ag}
    (receipt : MenuReceipt (q:=q) j dual basis ag geo collar orders loss minimum raw metric
      menu (registeredPriorFloor extra) r k book)
    (prices : QuarticBlockPrices blocks (registeredBlockComparison book) (registeredBlockVelocity book)) :
    let prior := ∑ i : Fin r,
      (((blocks.block i.val).comparisonPrice:ℝ) + ((blocks.block i.val).velocityPrice:ℝ))
    let amount := (registeredMenuError book r 1:ℝ)/(raw r:ℝ)
    max (extra r (book.quoteHistory r)) prior < (k:ℝ) ∧
      (k:ℝ) ≤ amount/(((n:ℝ)+1)^2) ∧ (k:ℝ) ≤ amount/((metric:ℝ)^2) := by
  intro prior amount
  have eq : registeredPriorFloor extra r (book.quoteHistory r) =
      max (extra r (book.quoteHistory r)) prior := by
    refine congrArg (max (extra r (book.quoteHistory r))) ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [(prices i.val).2.2.1,(prices i.val).2.2.2] <;> rfl
  have large := receipt.2.1
  rw [eq] at large
  have reserve : MeanReserve n r k (raw r) metric (book.seed r) := receipt.2.2.2.2.1
  obtain ⟨_,_,_,_,_,coordinates,physical⟩ := reserve
  have bound : ((book.seed r).meanError 0:ℝ) ≤ (registeredMenuError book r 1:ℝ) := by
    change ((book.seed r).meanError 0:ℝ) ≤ (((book.seed r).meanError 0 + 2 : ℝ≥0):ℝ)
    rw [NNReal.coe_add]
    exact le_add_of_nonneg_right ((2:ℝ≥0).property)
  have charge := div_le_div_of_nonneg_right bound (raw r).property.le
  exact ⟨large,coordinates.trans (div_le_div_of_nonneg_right charge (sq_nonneg _)),
    physical.trans (div_le_div_of_nonneg_right charge (sq_nonneg _))⟩

universe uReg

/-- The output keeps the first movement before a later tail choice and
allows every tag, phase and wave on one reached obstruction.  It also
keeps a copy of the first movement for the uncontracted paid tail. -/
def QuotedRegisteredFailure {Test : Type*} [Fintype Test]
    (collar : MaterialPhaseCollar ag geo.window)
    (g : Reference.Draft.Metric n M) (seven : 7 ≤ n)
    (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (cb db : ℝ) (shapeOrder : ℕ)
    (loss : ℕ → SamplingLosses Test)
    (floor : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) : Prop :=
    let minimum := fun i ↦ max 1 (floor i)
    ∃ (limit : ℝ) (alive : 0 < limit), limit ≤ 1/2 ∧ WeightMetricAllowance g ag limit ∧
    ∃ reserve : ℝ, 0 < reserve ∧
    ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
    ∃ orders : ℕ → SamplingOrders,
    ∀ {Tag : Type uReg} [Fintype Tag] (menu : HistoryMenu Tag Test) (extra : HistoryFloor),
    let required := registeredPriorFloor extra
    let allowed := QuotedModeEntry (q:=q) j dual basis ag geo collar orders loss minimum raw metric
    let paid := HistoryModeEntry (q:=q) j dual basis ag geo collar orders loss minimum raw metric
      (HistoryMenu.tariff menu) required
    let receipt := MenuReceipt (q:=q) j dual basis ag geo collar orders loss minimum raw metric
      menu required
    ∃ plan : SpatialGridPriceBook, plan.InitialMeanPaid ∧ (∀ i, allowed i plan) ∧
      (∀ i, paid i plan) ∧ ∃ index : ℕ → ℕ, (∀ i, receipt i (index i) plan) ∧
      (∀ i (other : SpatialGridPriceBook), (∀ t ≤ i, other.AgreesAt plan t) →
        receipt i (index i) other) ∧
      (∀ r, samplingAt (q:=q) j dual basis ag geo plan r =
        earlySampling (q:=q) j dual basis ag geo r (loss r)) ∧
    let K := registeredMenuMove plan
    let fee := registeredMenuError plan
    let pars := samplingAt (q:=q) j dual basis ag geo plan
    let β := fun r ↦ (pars r).β
    ∀ correction : ℕ → ℕ,
    ∃ blocks : PhysicalTransferBlocks ag,
      ObservedQuarticBlockPrices blocks (registeredBlockComparison plan) (registeredBlockVelocity plan) ∧
      (∀ r, CorrectionSourceObservation ag (blocks.block r)
        (max (correction r) (blocks.block (r+1)).grade)) ∧
      (∀ r,
        let prior := ∑ i : Fin r,
          (((blocks.block i.val).comparisonPrice:ℝ) + ((blocks.block i.val).velocityPrice:ℝ))
        let amount := (fee r 1:ℝ)/(raw r:ℝ)
        max (extra r (plan.quoteHistory r)) prior < (index r:ℝ) ∧
          (index r:ℝ) ≤ amount/(((n:ℝ)+1)^2) ∧ (index r:ℝ) ≤ amount/((metric:ℝ)^2)) ∧
    ∀ (packetFee : ℕ → Fin 3 → ℝ≥0) (owner : ℕ → Fin 2 → ℝ≥0)
      (gap : ℕ → Fin 3 → Pos) (old : ℕ → Pos),
    let cap₀ := fun r ↦ registeredReceiverCap (q:=q) j dual basis ag geo collar plan r
      (packetFee r) (owner r) (gap r)
    let common := fun r ↦ min (old r:ℝ) (cap₀ r)
    ∃ (pos : ∀ r, 0 < common r),
    ∀ wanted : ℕ → Pos,
    let ε : Pos := ⟨1,one_pos⟩
    let request := fun i ↦ min (min (wanted i:ℝ) limit) (measuredExitCap ag blocks i)
    let req := fun i ↦ lt_min (lt_min (wanted i).2 alive) (measuredExitCap_pos ag blocks i)
    let paid := nativeFirstGridBudget ag blocks request common guard hg
    let h := installedQuarticAmplitude ag blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance ag blocks request common req pos guard hg
    let target := (firstDemandPrice ag (blocks.block 1).grade ε ⟨h,spec.1⟩:ℝ)
    ∃ (fine : ℕ → ℝ) (finePos : ∀ i, 0 < fine i), (∀ i, fine i ≤ paid i) ∧
      (∀ i, 0 < i → fine i = paid i) ∧ fine 0 ≤ request 0 ∧
      weightInitialAllowance fine limit = fine ∧
    let t := installedQuarticAmplitude ag blocks fine guard hg
    t ≤ h ∧ t ≤ target*h ∧
    let G := max (shapeOrder+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
    ∀ slopeBound > (0:ℝ), ∃ (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1), μ ≤ slopeBound ∧
    ∀ bound > (0:ℝ), ∃ (Fstar : M → CriticalEmbedding.E (criticalDim n)) (s : Pos),
      (s:ℝ) ≤ bound ∧ (s:ℝ) ≤ 1 ∧
    ∃ installed : EmbeddedMetricStart (g:=g) (h₇:=seven) (blocks:=blocks)
        (analytic:=weightInitialAllowance fine limit) (hα:=weightInitialAllowance_pos finePos alive)
        (guard:=guard) (hg:=hg) mark cb db Fstar s μ,
    let σ := (s:ℝ)*μ
    let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
    (∀ (c : L → CriticalEmbedding.E n) i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ G,
      ‖iteratedFDeriv ℝ k (chartHistoryTensor g σ Fstar (ag.nativeCharts c s i)) z‖ ≤ t) ∧
    ∀ c : L → CriticalEmbedding.E n, ∃ hs : (s:ℝ) ≤ 1,
    let packet := ExecutedPacketFamily ag c s hs blocks.block g Fstar σ β
    let weights := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
    ∃ (first : PhysicalIterationState (n:=n) (M:=M)) (W : Fin 4 → QuarticWeight n M),
      PricedQuarticWeights ag c s hs blocks.block g Fstar σ 0 (β 0) start (K 0) (fee 0) W ∧
      PricedPacketFamily ag c s hs blocks.block g Fstar σ 0 (β 0) start
        (QuarticPacketFamily.ofWeights W) ∧
      start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt h) ∧
      (∀ r, 0 < paid r) ∧ h ≤ paid 0 ∧ h ≤ paid 1 ∧
      ∀ (tail : ℕ → ℝ), (∀ r, 0 < tail r ∧ tail r ≤ paid r) → h ≤ tail 0 → h ≤ tail 1 →
      let clipped := fun r ↦ min (min (tail r) (common r)) h
      let cap := finiteExitCap ag blocks clipped guard hg
      let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β cap guard
      sys.raw 0 start first ∧
      passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) first ∧
      sys.Reached weights start 1 first ∧
      ((¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) →
      let trace := prescribedFirstEdge packet start first
      let eligible := fun r (p : PhysicalIterationState (n:=n) (M:=M)) ↦
        sys.Reached trace start r p ∧ sys.standard r p ∧
        p.amplitude ≤ h^(65/32:ℝ) ∧ p.amplitude ≤ cap r ∧ ‖p.low ag c s‖ < guard
      ∃ r p, 0 < r ∧ eligible r p ∧ sys.Reached packet start r p ∧
        (finiteExitSystem ag c s hs blocks.block g Fstar σ β
          (finiteExitCap ag blocks tail guard hg) guard).Reached packet start r p ∧
        p.amplitude ≤ request r ∧ p.amplitude ≤ common r ∧ p.amplitude ≤ h ∧
        ¬ PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar σ r (β r) p ∧
        (∀ i, 0 < i → i < r → ∀ x, eligible i x →
          PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar σ i (β i) x) ∧
      (¬ ∃ U, PricedQuarticWeights ag c s hs blocks.block g Fstar σ r (β r) p (K r) (fee r) U) ∧
      registeredSpatialReading (q:=q) j dual basis ag geo plan blocks c s hs g Fstar
        installed.1 μ hμ unit r p collar loss menu (index r) (packetFee r) (owner r) (gap r) ∧
      (∀ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (tag : Tag),
        registeredTaggedReceiver (q:=q) j dual basis plan r
          (registeredBookSite (q:=q) j dual basis ag geo plan blocks c s hs g Fstar
            installed.1 μ hμ unit r p) phase wave (packetFee r) (owner r) (gap r)
          (loss r) (menu r (plan.quoteHistory r) (index r) tag)))

theorem QuotedMeasuredInstallation.registered_first_obstruction {Test : Type*} [Fintype Test]
    (collar : MaterialPhaseCollar ag geo.window)
    (carry : ∀ a, tsupport (ag.part a) ⊆ geo.window a)
    (g : Reference.Draft.Metric n M) (cut : ∀ i z, |ag.cutoff i z| ≤ 1)
    (seven : 7 ≤ n) (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    {cb db : ℝ} (hcb : 0 < cb) (hdb : 0 < db) (shapeOrder : ℕ)
    (production : QuotedMeasuredInstallation ag g seven mark cb db shapeOrder)
    (loss : ℕ → SamplingLosses Test) (floor : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) :
    QuotedRegisteredFailure (q:=q) j dual basis ag geo collar g seven mark cb db
      shapeOrder loss floor raw metric := by
  unfold QuotedRegisteredFailure
  intro minimum
  obtain ⟨limit,alive,half,allowance,reserve,gain,buy⟩ := production.execute cut hcb hdb
  refine ⟨limit,alive,half,allowance,reserve,gain,?_⟩
  intro guard hg inside
  obtain ⟨orders,quotes⟩ := exists_menu_history_plan (q:=q) j dual basis ag geo collar
    loss minimum raw metric
  refine ⟨orders,?_⟩
  intro Tag finite menu extra required allowed paidMenu receipt
  obtain ⟨plan,initial,possible,marked,index,receipts,stable⟩ := quotes menu required
  have early (r : ℕ) : samplingAt (q:=q) j dual basis ag geo plan r =
      earlySampling (q:=q) j dual basis ag geo r (loss r) := by
    obtain ⟨_,_,mode,_,_,_⟩ := receipts r
    obtain ⟨k,_,_,_,_,seed,inv,_⟩ := mode.1
    unfold samplingAt
    rw [seed,inv]
    exact earlySampling_eq (q:=q) j dual basis ag geo r (loss r) _
  refine ⟨plan,initial,possible,marked,index,receipts,stable,early,?_⟩
  intro K fee pars β correction
  obtain ⟨blocks,prices,source,run⟩ := buy guard hg inside K fee correction
  have ticket : ObservedQuarticBlockPrices blocks (registeredBlockComparison plan)
      (registeredBlockVelocity plan) :=
    ⟨prices,fun c s hs r i z hz ↦ (source r c s hs i z hz).lower_grade (le_max_right _ _)⟩
  refine ⟨blocks,ticket,source,?_,?_⟩
  · intro r
    exact registered_prior_at_menu (q:=q) j dual basis ag geo collar
      (blocks:=blocks) (extra:=extra) (receipts r) prices
  intro packetFee owner gap old cap₀ common
  have pos (r : ℕ) : 0 < common r := lt_min (old r).property
    (registered_receiver_cap_spec (q:=q) j dual basis ag geo collar plan r
      (packetFee r) (owner r) (gap r)).1
  refine ⟨pos,?_⟩
  intro wanted ε request req paid h spec target
  have fund : (ε:ℝ) ≤ (fee 0 1:ℝ) := by
    change (1:ℝ) ≤ (((plan.seed 0).meanError 0 + 2 : ℝ≥0):ℝ)
    exact_mod_cast (show (1:ℝ≥0) ≤ (plan.seed 0).meanError 0 + 2 from
      (show (1:ℝ≥0) ≤ 2 by norm_num).trans (le_add_of_nonneg_left
        (show 0 ≤ (plan.seed 0).meanError 0 by positivity)))
  obtain ⟨fine,finePos,below,kept,head,same,small,firstBound,install⟩ :=
    run wanted common pos ε fund
  refine ⟨fine,finePos,below,kept,head,same,?_⟩
  intro t
  refine ⟨small,firstBound,?_⟩
  intro G slopeBound live
  obtain ⟨μ,hμ,unit,cap,outputs⟩ := install slopeBound live
  refine ⟨μ,hμ,unit,cap,?_⟩
  intro bound boundPos
  obtain ⟨Fstar,s,narrow,short,installed,jets,_,execute⟩ := outputs bound boundPos
  refine ⟨Fstar,s,narrow,short,installed,?_⟩
  intro σ start
  refine ⟨jets,?_⟩
  have reached := execute β (fun i ↦ (pars i).beta_pos.le) (fun i ↦ (pars i).fine_width)
  intro c
  obtain ⟨hs,firstStep⟩ := reached c
  refine ⟨hs,?_⟩
  let windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ) := ⟨geo,fun _ _ _ ↦ 0,fun _ _ ↦ 1⟩
  intro packet weights
  obtain ⟨first,W,bill,packetBill,move,tails⟩ := firstStep windows
  have positiveAt (r : ℕ) : 0 < paid r :=
    (nativeFirstGridBudget_bounds ag blocks request common req pos guard hg r).1
  have enoughAt (r : ℕ) : finiteExitCap ag blocks paid guard hg r ≤ paid r :=
    (finiteExitCap_le_uniform ag blocks paid guard hg r).trans (min_le_left _ _)
  refine ⟨first,W,bill,packetBill,move,positiveAt,spec.2.2.1.trans (enoughAt 0),
    spec.2.2.2.1.trans (enoughAt 1),?_⟩
  intro tail bounded zeroSlot oneSlot clipped tailCap sys
  obtain ⟨entry,tested,record,obstruction⟩ := tails tail bounded zeroSlot oneSlot
  refine ⟨entry,tested,record,?_⟩
  intro absent trace eligible
  obtain ⟨r,p,positive,valid,reached₁,full,smallRequest,under,atMost,missing,least⟩ :=
    obstruction absent
  have entered : p.amplitude ≤ cap₀ r := under.trans (min_le_right _ _)
  have read := registered_reading_of_receipt (q:=q) j dual basis ag geo plan blocks c s hs
    g Fstar installed.1 μ hμ unit r p collar loss menu (index r) (packetFee r) (owner r)
    (gap r) (receipts r) (le_max_left 1 (floor r)) ticket carry valid.2.1 entered
  have noWeight : ¬ ∃ U, PricedQuarticWeights ag c s hs blocks.block g Fstar σ
      r (β r) p (K r) (fee r) U := by
    rintro ⟨U,paidU⟩
    have speed : quarticBlockVelocityPrice (K r) ≤ (blocks.block r).velocityPrice :=
      (prices r).2.2.2.ge
    have cmp : quarticBlockComparisonPrice (blocks.block (r+1)).grade (K r) (fee r) ≤
        (blocks.block r).comparisonPrice := by
      rw [(prices (r+1)).1]
      exact (prices r).2.2.1.ge
    exact missing ⟨QuarticPacketFamily.ofWeights U,
      PricedQuarticWeights.packet ag c s hs blocks.block g Fstar σ paidU speed cmp⟩
  exact ⟨r,p,positive,valid,reached₁,full,smallRequest,under,atMost,missing,least,noWeight,read,
    registered_reading_at_negative_test (q:=q) j dual basis ag geo plan blocks c s hs
      g Fstar installed.1 μ hμ unit r p collar loss menu (index r) (packetFee r) (owner r)
      (gap r) read noWeight⟩

#print axioms registered_prior_at_menu
#print axioms QuotedMeasuredInstallation.registered_first_obstruction

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
