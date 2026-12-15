import CriticalEmbedding.Feedback.RegisteredAffineFailure
import CriticalEmbedding.Feedback.RegisteredConnectionObstruction

/-! The source row, derivative, frame and moving right inverse are
bought on the same embedded graph and the actual first failed packet.
The entry cap precedes all initial budgets. Only the late cap may
depend on μ, and it leaves slots zero and one completely unchanged. -/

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

@[reducible] private local instance registeredConnectionFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredConnectionFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ V)
  (ag : BufferedScalarAtlas L n M) (geo : MixedPriceGeometry ag)

universe uReg
open Function CriticalEmbedding.Phase1 GlobalEmbedding.NormalPolar
open Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.FirstJetClass
open Installation.PolarGap CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open Installation.TerminalShapeBudget CriticalEmbedding.ThirdBatch06
variable {qFrame : ℕ} {slotCount : ℕ} {ChartIndex : Type*}
  {original : PrefixChartCollars ag slotCount} {patch : ChartIndex → Set M}
  (rooms : FundedPolarChartCover ag original patch)
local notation "Pnt" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Output" => CriticalEmbedding.E qFrame


def ConnectionRegisteredFailureWithBallsUsing {Test : Type*} [Fintype Test] (schedule : Option (∀ i, QuotedWidth i))
    (observer : ℕ → ℕ)
    (ground : (M → Y) → Pos → ℝ → Prop)
    (collar : MaterialPhaseCollar ag geo.window)
    (g : Reference.Draft.Metric n M) (seven : 7 ≤ n)
    (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (cb db : ℝ) (shapeOrder : ℕ) : Prop :=
    ∃ (limit : ℝ) (alive : 0 < limit), limit ≤ 1/2 ∧ WeightMetricAllowance g ag limit ∧
    ∃ lowPrice α : ℝ, 0 < lowPrice ∧ 0 < α ∧
    ∃ reserve : ℝ, 0 < reserve ∧
    ∃ earlyCost > (0:ℝ), ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
    ∀ (loss : ℕ → SamplingLosses Test)
      (floor : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos),
    let minimum := fun i ↦ max 1 (floor i)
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
    let pars := schedule.getD (fun i => quotationWidth (samplingAt (q:=q) j dual basis ag geo plan i))
    let β := fun r ↦ (pars r).β
    let correction := jointConnectionOrder n observer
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
    ∃ gate > (0:ℝ),
    ∀ U A B R b η : ℝ, 0 ≤ U → 0 ≤ A → 0 ≤ B → 0 ≤ R → 0 < b → 0 < η →
    ∃ aperture : ℕ → Pos,
    ∀ (packetFee : ℕ → Fin 3 → ℝ≥0) (owner : ℕ → Fin 2 → ℝ≥0)
      (gap : ℕ → Fin 3 → Pos) (old : ℕ → Pos),
    let cap₀ := fun r ↦ registeredReceiverCap (q:=q) j dual basis ag geo collar plan r
      (packetFee r) (owner r) (gap r)
    let common := fun r ↦ min (min (min (old r:ℝ) (aperture r:ℝ)) gate) (cap₀ r)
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
    ∃ fixedCost > (0:ℝ),
    ∀ slopeBound > (0:ℝ), ∃ (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1), μ ≤ slopeBound ∧
    μ ≤ ((earlyCost + 1 + max fixedCost 1)^2)⁻¹ ∧
    ∃ post : ℕ → Pos, ∀ bound > (0:ℝ), ∃ (Fstar : M → CriticalEmbedding.E (criticalDim n)) (s : Pos),
      (s:ℝ) ≤ bound ∧ (s:ℝ) ≤ 1 ∧
    ∃ installed : EmbeddedMetricStart (g:=g) (h₇:=seven) (blocks:=blocks)
        (analytic:=weightInitialAllowance fine limit) (hα:=weightInitialAllowance_pos finePos alive)
        (guard:=guard) (hg:=hg) mark cb db Fstar s μ,
    let σ := (s:ℝ)*μ
    let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
    (∀ (c : L → CriticalEmbedding.E n) i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ G,
      ‖iteratedFDeriv ℝ k (chartHistoryTensor g σ Fstar (ag.nativeCharts c s i)) z‖ ≤ t) ∧
    ConnectionSplitRows ag shapeOrder earlyCost fixedCost Fstar s μ ∧ ground Fstar s μ ∧
    ∀ c : L → CriticalEmbedding.E n, ∃ hs : (s:ℝ) ≤ 1,
    let packet := ExecutedPacketFamily ag c s hs blocks.block g Fstar σ β
    let weights := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
    ∃ (first : PhysicalIterationState (n:=n) (M:=M)) (W : Fin 4 → QuarticWeight n M),
      PricedQuarticWeights ag c s hs blocks.block g Fstar σ 0 (β 0) start (K 0) (fee 0) W ∧
      PricedPacketFamily ag c s hs blocks.block g Fstar σ 0 (β 0) start
        (QuarticPacketFamily.ofWeights W) ∧
      start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt h) ∧
      (∀ r, 0 < paid r) ∧ h ≤ paid 0 ∧ h ≤ paid 1 ∧
      ∀ extraLate : ℕ → Pos,
      let late := fun r => (⟨min (extraLate r:ℝ) (post r:ℝ),lt_min (extraLate r).2 (post r).2⟩ : Pos)
      ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧
      tail 0 = paid 0 ∧ tail 1 = paid 1 ∧ (∀ r : ℕ, 1 < r → tail r ≤ (late r:ℝ)) ∧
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
        (1 < r → p.amplitude ≤ (late r:ℝ)) ∧
        PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ lowPrice α guard r (correction r) p ∧
        (∀ (_par : PhysicalFeedbackParameters n r) (x:ℝ), blockExponent r-blockExponent r/256 ≤ x →
          b*Real.sqrt (p.amplitude^x) ≤ p.width*p.amplitude^(blocks.block r).ε) ∧
        RegisteredAffineBallAt (qFrame:=qFrame) j ag rooms observer U A B R b η
          blocks.block c s hs g Fstar μ r p ∧
        ¬ PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar σ r (β r) p ∧
        (∀ i, 0 < i → i < r → ∀ x, eligible i x →
          PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar σ i (β i) x) ∧
      (¬ ∃ U, PricedQuarticWeights ag c s hs blocks.block g Fstar σ r (β r) p (K r) (fee r) U) ∧
      registeredSpatialReading (q:=q) j dual basis ag geo plan blocks c s hs g Fstar
        installed.1 μ hμ unit r p collar loss menu (index r) (packetFee r) (owner r) (gap r) ∧
      QuotedFlightGuard schedule (samplingAt (q:=q) j dual basis ag geo plan) r
        (∀ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (tag : Tag),
        registeredTaggedReceiver (q:=q) j dual basis plan r
          (registeredBookSite (q:=q) j dual basis ag geo plan blocks c s hs g Fstar
            installed.1 μ hμ unit r p) phase wave (packetFee r) (owner r) (gap r)
          (loss r) (menu r (plan.quoteHistory r) (index r) tag)))

def ConnectionRegisteredFailureWithBalls {Test : Type*} [Fintype Test] (observer : ℕ → ℕ)
    (ground : (M → Y) → Pos → ℝ → Prop)
    (collar : MaterialPhaseCollar ag geo.window)
    (g : Reference.Draft.Metric n M) (seven : 7 ≤ n)
    (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (cb db : ℝ) (shapeOrder : ℕ) : Prop :=
  ConnectionRegisteredFailureWithBallsUsing.{uReg} (q:=q) («qFrame»:=qFrame) (Test:=Test)
    j dual basis ag geo rooms none observer ground collar g seven mark cb db shapeOrder

/-- An actual obstruction pays the two different slots. None of the
centre estimates is inserted as an assumption of the main theorem.
They remain inputs of the ballot on each particular chart. -/
theorem ConnectionRegisteredFailureAtUsing.with_affine_balls {Test : Type*} [Fintype Test]
    (schedule : Option (∀ i, QuotedWidth i))
    (observer : ℕ → ℕ) (one : ∀ r, 1 ≤ observer r) (ground : (M → Y) → Pos → ℝ → Prop)
    (collar : MaterialPhaseCollar ag geo.window)
    (g : Reference.Draft.Metric n M) (seven : 7 ≤ n)
    (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (cb db : ℝ) (shapeOrder : ℕ)
    (depth : jointConnectionOrder n observer 1 ≤ shapeOrder)
    (base : ConnectionRegisteredFailureAtUsing.{uReg} (q:=q) (Test:=Test) j dual basis ag geo schedule
      (jointConnectionOrder n observer) collar g seven mark cb db shapeOrder
      (fun early fixed Fstar s μ => ConnectionSplitRows ag shapeOrder early fixed Fstar s μ ∧ ground Fstar s μ)) :
    ConnectionRegisteredFailureWithBallsUsing.{uReg} (q:=q) (qFrame:=qFrame) (Test:=Test)
      j dual basis ag geo rooms schedule observer ground collar g seven mark cb db shapeOrder := by
  unfold ConnectionRegisteredFailureWithBallsUsing
  obtain ⟨limit,alive,half,allowance,L₀,α,hL,hα,reserve,gain,early,earlyPay,purchase⟩ := base
  refine ⟨limit,alive,half,allowance,L₀,α,hL,hα,reserve,gain,early,earlyPay,?_⟩
  intro guard hg inside loss floor raw metric minimum
  obtain ⟨orders,quotes⟩ := purchase guard hg inside loss floor raw metric
  refine ⟨orders,?_⟩
  intro Tag finite menu extra required allowed paidMenu receipt
  obtain ⟨plan,initial,possible,marked,index,receipts,stable,sampling,
    blocks,ticket,source,spent,gate,liveGate,offers⟩ := quotes menu extra
  refine ⟨plan,initial,possible,marked,index,receipts,stable,sampling,?_⟩
  intro K fee pars β correction
  refine ⟨blocks,ticket,source,spent,gate,liveGate,?_⟩
  intro U A B R b η hu ha hf hr hb hη
  obtain ⟨entry,positive,slopes⟩ := rooms.registered_joined_affine_ball (qFrame:=qFrame)
    j (blocks.block 1).grade observer one L₀ α early guard U A B R b η hα earlyPay.le
    hg.le hu ha hf hr hb hη
  let margin : ℕ → ℝ := fun r => physicalFeedbackMargin r-blockExponent r/1024-blockExponent r/512
  have paidMargin (r : ℕ) : 0 < margin r := by
    dsimp only [margin,physicalFeedbackMargin]
    linarith only [blockExponent_pos r]
  let aperture : ℕ → Pos := fun r =>
    ⟨min entry (fixedSourceThreshold b (margin r) 1),
      lt_min positive (fixedSourceThreshold_spec hb.le (paidMargin r) one_pos).1⟩
  refine ⟨aperture,?_⟩
  intro packetFee owner gap old cap₀ common
  let prior : ℕ → Pos := fun r => ⟨min (old r:ℝ) (aperture r:ℝ),lt_min (old r).2 (aperture r).2⟩
  obtain ⟨pos,grant⟩ := offers packetFee owner gap prior
  refine ⟨pos,?_⟩
  intro wanted ε request req paid h spec target
  obtain ⟨fine,finePos,below,kept,head,same,small,firstBound,fixed,fixedPos,select⟩ := grant wanted
  refine ⟨fine,finePos,below,kept,head,same,?_⟩
  intro t
  refine ⟨small,firstBound,?_⟩
  intro G
  refine ⟨fixed,fixedPos,?_⟩
  intro slopeBound live
  obtain ⟨cap,positiveCap,prepare⟩ := slopes fixed
  obtain ⟨μ,hμ,unit,together,tiny,install⟩ := select (min slopeBound cap) (lt_min live positiveCap)
  obtain ⟨post,serve⟩ := prepare μ hμ (together.trans (min_le_right _ _))
  refine ⟨μ,hμ,unit,together.trans (min_le_left _ _),tiny,post,?_⟩
  intro bound boundPos
  obtain ⟨Fstar,s,narrow,short,installed,jets,⟨stamp,initialFrame⟩,proceed⟩ := install bound boundPos
  refine ⟨Fstar,s,narrow,short,installed,?_⟩
  intro σ start
  refine ⟨jets,stamp,initialFrame,?_⟩
  intro c
  obtain ⟨hs,first,W,bill,packetBill,move,positiveAt,zeroSlot,oneSlot,tails⟩ := proceed c
  refine ⟨hs,?_⟩
  intro packet weights
  refine ⟨first,W,bill,packetBill,move,positiveAt,zeroSlot,oneSlot,?_⟩
  intro extraLate late
  obtain ⟨tail,bounded,zeroEq,oneEq,later,init,pass,record,obstruction⟩ := tails late
  refine ⟨tail,bounded,zeroEq,oneEq,later,?_⟩
  intro clipped tailCap sys
  refine ⟨init,pass,record,?_⟩
  intro absent trace eligible
  obtain ⟨r,p,liveSlot,valid,reached,full,smallRequest,under,atMost,smallLate,charged,rest⟩ :=
    obstruction absent
  have prepaid : p.amplitude ≤ (aperture r:ℝ) := under.trans
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have pre : p.amplitude ≤ entry := prepaid.trans (min_le_left _ _)
  have widthAt (par: PhysicalFeedbackParameters n r) (x:ℝ)
      (floorX : blockExponent r-blockExponent r/256 ≤ x) :
      b*Real.sqrt (p.amplitude^x) ≤ p.width*p.amplitude^(blocks.block r).ε := by
    obtain ⟨_,_,hu,ub,_,_,_,_,_,spend⟩ :=
      native_flight_interpolation_window valid.2.1 (ticket.1 r).2.1 par x floorX
    apply le_trans _ ub
    apply (div_le_one hu).mp
    rw [mul_div_assoc]
    exact spend b hb.le 1 one_pos (prepaid.trans (min_le_right _ _))
  have lateBound (laterThanOne : 1 < r) : p.amplitude ≤ (post r:ℝ) :=
    (smallLate laterThanOne).trans (min_le_right _ _)
  have high : observer 1 + 513 ≤ shapeOrder :=
    (Nat.le_succ (observer 1 + 513)).trans ((le_max_right _ _).trans depth)
  have highAt : observer r + 514 ≤ correction r := le_max_right _ _
  have paidHere := serve blocks.block rfl c s hs g Fstar installed.1 shapeOrder high
    stamp r liveSlot (correction r) highAt p guard charged valid.2.2.2.2.le valid.2.1
    (ticket.1 r).2.1 (fun _ => pre) lateBound
  exact ⟨r,p,liveSlot,valid,reached,full,smallRequest,under,atMost,smallLate,charged,widthAt,paidHere,rest⟩

theorem ConnectionRegisteredFailureAt.with_affine_balls {Test : Type*} [Fintype Test]
    (observer : ℕ → ℕ) (one : ∀ r, 1 ≤ observer r) (ground : (M → Y) → Pos → ℝ → Prop)
    (collar : MaterialPhaseCollar ag geo.window)
    (g : Reference.Draft.Metric n M) (seven : 7 ≤ n)
    (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (cb db : ℝ) (shapeOrder : ℕ)
    (depth : jointConnectionOrder n observer 1 ≤ shapeOrder)
    (base : ConnectionRegisteredFailureAt.{uReg} (q:=q) (Test:=Test) j dual basis ag geo
      (jointConnectionOrder n observer) collar g seven mark cb db shapeOrder
      (fun early fixed Fstar s μ => ConnectionSplitRows ag shapeOrder early fixed Fstar s μ ∧ ground Fstar s μ)) :
    ConnectionRegisteredFailureWithBalls.{uReg} (q:=q) (qFrame:=qFrame) (Test:=Test)
      j dual basis ag geo rooms observer ground collar g seven mark cb db shapeOrder := by
  exact ConnectionRegisteredFailureAtUsing.with_affine_balls (q:=q) (Test:=Test) («qFrame»:=qFrame)
    j dual basis ag geo rooms none observer one ground collar g seven mark cb db shapeOrder depth base

#print axioms ConnectionRegisteredFailureAt.with_affine_balls
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
