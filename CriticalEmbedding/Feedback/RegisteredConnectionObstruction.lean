import CriticalEmbedding.Feedback.RegisteredConnectionOrder
import CriticalEmbedding.Feedback.QuotedRegisteredFailure

/-! A single initial receipt and a single renewed tail buy the enlarged
transport order at the actual first obstruction. Both reserve choices
are made before the installation; no retrospective cutoff is used. -/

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

/-- The receipt is priced in two steps.  Its first price precedes all
sampling and block choices, and the second precedes the actual slope.
It is not allowed to choose a different installed map to satisfy it. -/
def ConnectionInstallationUnder (orderAt : ℕ → ℕ) (A₀ : BufferedScalarAtlas L n M)
    (g₁ : Reference.Draft.Metric n M) (seven : 7 ≤ n)
    (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (cb₁ db₁ : ℝ)
    (shapeOrder : ℕ) (Receipt : ℝ → ℝ → (M → Y) → Pos → ℝ → Prop) : Prop :=
  ∃ (limit : ℝ) (alive : 0 < limit), limit ≤ 1/2 ∧ WeightMetricAllowance g₁ A₀ limit ∧
  ∃ L₀ α roomCap : ℝ, 0 < L₀ ∧ 0 < α ∧ 0 < roomCap ∧ roomCap ≤ 1 ∧
  ∃ early > (0:ℝ), ∀ bl : PhysicalTransferBlocks A₀,
  let G := max (shapeOrder+1) (max 2 (max (bl.block 0).grade (bl.block 1).grade))
  ∀ (radius : ℝ) (positive : 0 < radius), radius ≤ roomCap → ∃ gate > (0:ℝ),
  ∀ (fine : ℕ → ℝ) (finePos : ∀ i, 0 < fine i), weightInitialAllowance fine limit = fine →
  ∃ fixed > (0:ℝ), ∀ slopeBound > (0:ℝ), ∃ slope ∈ Ioc (0:ℝ) 1, slope ≤ slopeBound ∧
  ∀ bound > (0:ℝ), ∃ (F : M → Y) (e : Pos), (e:ℝ) ≤ bound ∧ (e:ℝ) ≤ 1 ∧
    EmbeddedMetricStart (g:=g₁) (h₇:=seven) (blocks:=bl)
      (analytic:=weightInitialAllowance fine limit) (hα:=weightInitialAllowance_pos finePos alive)
      (guard:=radius) (hg:=positive) mark cb₁ db₁ F e slope ∧
    (∀ (centers : L → X) (i : L) (y : X), y ∈ A₀.observationSet centers e i →
      ∀ j ≤ G, ‖iteratedFDeriv ℝ j (chartHistoryTensor g₁ ((e:ℝ)*slope) F
        (A₀.nativeCharts centers e i)) y‖ ≤ installedQuarticAmplitude A₀ bl fine radius positive) ∧
    RegisteredConnectionReadingsFor orderAt A₀ g₁ bl radius positive L₀ α gate F e slope ∧
    Receipt early fixed F e slope

abbrev ConnectionInstallationWith (A₀ : BufferedScalarAtlas L n M)
    (g₁ : Reference.Draft.Metric n M) (seven : 7 ≤ n)
    (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (cb₁ db₁ : ℝ)
    (shapeOrder : ℕ) (Receipt : ℝ → ℝ → (M → Y) → Pos → ℝ → Prop) : Prop :=
  ConnectionInstallationUnder (connectionPriceOrder n) A₀ g₁ seven mark cb₁ db₁ shapeOrder Receipt

/-- The form supplied by a terminal purchase: the Hessian may use the
held prefix price; positive derivatives must already be covered. -/
def ConnectionCurvatureRows (A₀ : BufferedScalarAtlas L n M) (N : ℕ)
    (early fixed : ℝ) (F : M → Y) (s : Pos) (μ : ℝ) : Prop :=
  ∀ (c : L → X) (i : L) y, y ∈ A₀.observationSet c s i →
    ∀ k ≤ N, ‖μ⁻¹ • iteratedFDeriv ℝ (k+2)
      (nativePosition (F ∘ ((A₀.chart i).symm : X → M)) (c i) s) y‖ ≤
        early+1+(if k=0 then fixed else 1)

/-- The pair of bounds actually needed for projection transport. -/
def ConnectionSplitRows (A₀ : BufferedScalarAtlas L n M) (N : ℕ)
    (early fixed : ℝ) (F : M → Y) (s : Pos) (μ : ℝ) : Prop :=
  let T := early+1+max fixed 1
  1 ≤ T ∧ T * μ * T ≤ 1 ∧
  ∀ (c : L → X) (i : L) y, y ∈ A₀.observationSet c s i →
    ∀ k ≤ N,
    let normJet := ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) (nativePosition (F ∘ ((A₀.chart i).symm : X → M)) (c i) s) y‖
    normJet ≤ T ∧ (1 ≤ k → normJet ≤ early+2) ∧
      ‖iteratedFDeriv ℝ (k+2) (nativePosition (F ∘ ((A₀.chart i).symm : X → M)) (c i) s) y‖ ≤ 1/2

theorem ConnectionCurvatureRows.split_at_entrance
    {A₀ : BufferedScalarAtlas L n M} {N : ℕ} {early fixed : ℝ} {F : M → Y} {s : Pos} {μ : ℝ}
    (rows : ConnectionCurvatureRows A₀ N early fixed F s μ)
    (he : 0 < early) (hμ : 0 < μ) (tiny : μ ≤ ((early + 1 + max fixed 1)^2)⁻¹) :
    ConnectionSplitRows A₀ N early fixed F s μ := by
  let T := early+1+max fixed 1
  have twice : 2 ≤ T := by dsimp [T]; linarith [le_max_right fixed (1:ℝ)]
  have big : 1 ≤ T := (by norm_num : (1:ℝ) ≤ 2).trans twice
  have pos : 0 < T := zero_lt_one.trans_le big
  have joint : T * μ * T ≤ 1 := by
    calc
      T * μ * T = μ * T^2 := by ring
      _ ≤ (T^2)⁻¹ * T^2 := mul_le_mul_of_nonneg_right tiny (sq_nonneg T)
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 pos.ne')
  refine ⟨big,joint,?_⟩
  intro c i y hy k hk P
  have bound : P ≤ T := by
    refine (rows c i y hy k hk).trans (add_le_add le_rfl ?_)
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨bound,?_,?_⟩
  · intro hk₁
    have paid := rows c i y hy k hk
    rw [if_neg (show k ≠ 0 by omega)] at paid
    exact paid.trans (by linarith)
  · have small : μ * T ≤ 1/2 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      calc
        μ * T * 2 ≤ μ * T * T := mul_le_mul_of_nonneg_left twice (mul_nonneg hμ.le pos.le)
        _ = T * μ * T := by ac_rfl
        _ ≤ 1 := joint
    have bill : μ * P ≤ 1/2 := (mul_le_mul_of_nonneg_left bound hμ.le).trans small
    dsimp only [P] at bill
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hμ).le, ← mul_assoc,
      mul_inv_cancel₀ hμ.ne', one_mul] at bill
    exact bill

/-- Both low rows are taken from this installation, without a new
smallness hypothesis or a second choice of the chart scale. -/
theorem ConnectionSplitRows.low {A₀ : BufferedScalarAtlas L n M} {N : ℕ}
    {early fixed : ℝ} {F : M → Y} {s : Pos} {μ : ℝ}
    (rows : ConnectionSplitRows A₀ N early fixed F s μ) (order : 1 ≤ N) (c : L → X) :
    NativeReferenceSecondThird A₀ c s (1/2) F := by
  intro i y hy
  exact ⟨(rows.2.2 c i y hy 0 (Nat.zero_le _)).2.2,(rows.2.2 c i y hy 1 order).2.2⟩


/- The sampler is fixed before the first installation; a negative test at a
different width need not imply the old tagged test. The default specialization
retains every previously exported declaration definitionally. -/
structure QuotedWidth (r : ℕ) where
  β : ℝ
  nonnegative : 0 ≤ β
  fine_width : 2 * β ≤ blockExponent r / 4096

def quotationWidth {n r : ℕ} (a : PhysicalFeedbackParameters n r) : QuotedWidth r where
  β := a.β
  nonnegative := a.beta_pos.le
  fine_width := a.fine_width

def atomicTerminalWidth (r : ℕ) : QuotedWidth r where
  β := blockExponent r / 8192
  nonnegative := div_nonneg (blockExponent_pos r).le (by norm_num)
  fine_width := by linarith only [blockExponent_pos r]

def QuotedFlightGuard {n : ℕ} (schedule : Option (∀ i, QuotedWidth i))
    (old : ∀ r, PhysicalFeedbackParameters n r) (r : ℕ) (P : Prop) : Prop :=
  match schedule with
  | none => P
  | some pack => (pack r).β = (old r).β → P

private theorem quotedFlightGuard_of_width {n : ℕ} (schedule : Option (∀ i, QuotedWidth i))
    (old : ∀ r, PhysicalFeedbackParameters n r) (r : ℕ) {P : Prop}
    (claim : ((schedule.getD (fun i => quotationWidth (old i))) r).β = (old r).β → P) :
    QuotedFlightGuard schedule old r P := by
  cases schedule with
  | none => exact claim rfl
  | some pack => exact claim


def ConnectionRegisteredFailureAtUsing {Test : Type*} [Fintype Test] (schedule : Option (∀ i, QuotedWidth i))
    (orderAt : ℕ → ℕ)
    (collar : MaterialPhaseCollar ag geo.window)
    (g : Reference.Draft.Metric n M) (seven : 7 ≤ n)
    (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (cb db : ℝ) (shapeOrder : ℕ)
    (markAt : ℝ → ℝ → (M → Y) → Pos → ℝ → Prop) : Prop :=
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
    let correction := orderAt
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
    ∀ (packetFee : ℕ → Fin 3 → ℝ≥0) (owner : ℕ → Fin 2 → ℝ≥0)
      (gap : ℕ → Fin 3 → Pos) (old : ℕ → Pos),
    let cap₀ := fun r ↦ registeredReceiverCap (q:=q) j dual basis ag geo collar plan r
      (packetFee r) (owner r) (gap r)
    let common := fun r ↦ min (min (old r:ℝ) gate) (cap₀ r)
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
    ∀ bound > (0:ℝ), ∃ (Fstar : M → CriticalEmbedding.E (criticalDim n)) (s : Pos),
      (s:ℝ) ≤ bound ∧ (s:ℝ) ≤ 1 ∧
    ∃ installed : EmbeddedMetricStart (g:=g) (h₇:=seven) (blocks:=blocks)
        (analytic:=weightInitialAllowance fine limit) (hα:=weightInitialAllowance_pos finePos alive)
        (guard:=guard) (hg:=hg) mark cb db Fstar s μ,
    let σ := (s:ℝ)*μ
    let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
    (∀ (c : L → CriticalEmbedding.E n) i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ G,
      ‖iteratedFDeriv ℝ k (chartHistoryTensor g σ Fstar (ag.nativeCharts c s i)) z‖ ≤ t) ∧
    markAt earlyCost fixedCost Fstar s μ ∧
    ∀ c : L → CriticalEmbedding.E n, ∃ hs : (s:ℝ) ≤ 1,
    let packet := ExecutedPacketFamily ag c s hs blocks.block g Fstar σ β
    let weights := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
    ∃ (first : PhysicalIterationState (n:=n) (M:=M)) (W : Fin 4 → QuarticWeight n M),
      PricedQuarticWeights ag c s hs blocks.block g Fstar σ 0 (β 0) start (K 0) (fee 0) W ∧
      PricedPacketFamily ag c s hs blocks.block g Fstar σ 0 (β 0) start
        (QuarticPacketFamily.ofWeights W) ∧
      start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt h) ∧
      (∀ r, 0 < paid r) ∧ h ≤ paid 0 ∧ h ≤ paid 1 ∧
      ∀ late : ℕ → Pos, ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ paid r) ∧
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

def ConnectionRegisteredFailureAt {Test : Type*} [Fintype Test] (orderAt : ℕ → ℕ)
    (collar : MaterialPhaseCollar ag geo.window)
    (g : Reference.Draft.Metric n M) (seven : 7 ≤ n)
    (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (cb db : ℝ) (shapeOrder : ℕ)
    (markAt : ℝ → ℝ → (M → Y) → Pos → ℝ → Prop) : Prop :=
  ConnectionRegisteredFailureAtUsing.{uReg} (q:=q) (Test:=Test) j dual basis ag geo none
    orderAt collar g seven mark cb db shapeOrder markAt

abbrev ConnectionRegisteredFailure {Test : Type*} [Fintype Test]
    (collar : MaterialPhaseCollar ag geo.window)
    (g : Reference.Draft.Metric n M) (seven : 7 ≤ n)
    (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (cb db : ℝ) (shapeOrder : ℕ)
    (markAt : ℝ → ℝ → (M → Y) → Pos → ℝ → Prop) : Prop :=
    ConnectionRegisteredFailureAt.{uReg} (q:=q) (Test:=Test) j dual basis ag geo (connectionPriceOrder n)
      collar g seven mark cb db shapeOrder markAt


theorem ConnectionInstallationUnder.registered_connection_obstruction_using {Test : Type*} [Fintype Test]
    (schedule : Option (∀ i, QuotedWidth i))
    (orderAt : ℕ → ℕ)
    (collar : MaterialPhaseCollar ag geo.window)
    (carry : ∀ a, tsupport (ag.part a) ⊆ geo.window a)
    (g : Reference.Draft.Metric n M) (cut : ∀ i z, |ag.cutoff i z| ≤ 1)
    (seven : 7 ≤ n) (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    {cb db : ℝ} (hcb : 0 < cb) (hdb : 0 < db) (shapeOrder : ℕ)
    {stored resulting : ℝ → ℝ → (M → Y) → Pos → ℝ → Prop}
    (production : ConnectionInstallationUnder orderAt ag g seven mark cb db shapeOrder stored)
    (transfer : ∀ (A B : ℝ) (F : M → Y) (s : Pos) (μ : ℝ), 0 < A → 0 < μ → μ ≤ ((A+1+max B 1)^2)⁻¹ →
      stored A B F s μ → resulting A B F s μ) :
    ConnectionRegisteredFailureAtUsing (q:=q) (Test:=Test) j dual basis ag geo schedule orderAt collar g seven mark cb db
      shapeOrder resulting := by
  unfold ConnectionRegisteredFailureAtUsing
  obtain ⟨limit,alive,half,allowance,lowPrice,α,roomCap,hL,hα,capacity,_,earlyCost,earlyPay,purchase⟩ := production
  obtain ⟨_,_,chooseHeight⟩ := exists_measured_grid_execution g ag cut
  obtain ⟨reserve,gain,_,_,budget⟩ :=
    chooseHeight (criticalHeightReadout n seven) (half_pos hcb) (half_pos hdb)
  refine ⟨limit,alive,half,allowance,lowPrice,α,hL,hα,min reserve roomCap,lt_min gain capacity,?_⟩
  refine ⟨earlyCost,earlyPay,?_⟩
  intro guard hg inside loss floor raw metric minimum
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
  obtain ⟨blocks,prices,source,run⟩ := budget guard hg (inside.trans (min_le_left _ _)) K fee correction
  obtain ⟨gate,liveGate,install⟩ := purchase blocks guard hg (inside.trans (min_le_right _ _))
  have ticket : ObservedQuarticBlockPrices blocks (registeredBlockComparison plan)
      (registeredBlockVelocity plan) :=
    ⟨prices,fun c s hs r i z hz ↦ (source r c s hs i z hz).lower_grade (le_max_right _ _)⟩
  refine ⟨blocks,ticket,source,?_,gate,liveGate,?_⟩
  · intro r
    exact registered_prior_at_menu (q:=q) j dual basis ag geo collar
      (blocks:=blocks) (extra:=extra) (receipts r) prices
  intro packetFee owner gap old cap₀ common
  have pos (r : ℕ) : 0 < common r := lt_min (lt_min (old r).property liveGate)
    (registered_receiver_cap_spec (q:=q) j dual basis ag geo collar plan r
      (packetFee r) (owner r) (gap r)).1
  refine ⟨pos,?_⟩
  intro wanted ε request req paid h spec target
  have fund : (ε:ℝ) ≤ (fee 0 1:ℝ) := by
    change (1:ℝ) ≤ (((plan.seed 0).meanError 0 + 2 : ℝ≥0):ℝ)
    exact_mod_cast (show (1:ℝ≥0) ≤ (plan.seed 0).meanError 0 + 2 from
      (show (1:ℝ≥0) ≤ 2 by norm_num).trans (le_add_of_nonneg_left
        (show 0 ≤ (plan.seed 0).meanError 0 by positivity)))
  obtain ⟨fine,finePos,below,kept,head,small,firstBound,accurate⟩ :=
    measured_installation_accuracy ag blocks request common req pos guard hg ε
  have same : weightInitialAllowance fine limit = fine := by
    funext i
    have under : paid i ≤ request i :=
      (nativeFirstGridBudget_bounds ag blocks request common req pos guard hg i).2.1
    have enough : request i ≤ limit := (min_le_left _ _).trans (min_le_right _ _)
    exact min_eq_left ((below i).trans (under.trans enough))
  refine ⟨fine,finePos,below,kept,head,same,?_⟩
  intro t
  refine ⟨small,firstBound,?_⟩
  intro G
  obtain ⟨fixedCost,fixedPos,offer⟩ := install fine finePos same
  refine ⟨fixedCost,fixedPos,?_⟩
  intro slopeBound live
  have ltCost : 0 < earlyCost + 1 + max fixedCost 1 := by
    linarith [le_max_right fixedCost (1:ℝ)]
  obtain ⟨μ,⟨hμ,unit⟩,both,outputs⟩ :=
    offer (min slopeBound ((earlyCost + 1 + max fixedCost 1)^2)⁻¹)
      (lt_min live (inv_pos.mpr (pow_pos ltCost 2)))
  have tiny := both.trans (min_le_right _ _)
  refine ⟨μ,hμ,unit,both.trans (min_le_left _ _),tiny,?_⟩
  intro bound boundPos
  obtain ⟨Fstar,s,narrow,short,installed,jets,service,stamp⟩ := outputs bound boundPos
  refine ⟨Fstar,s,narrow,short,installed,?_⟩
  intro σ start
  have g₀ : (blocks.block 0).grade ≤ G :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have g₁ : (blocks.block 1).grade ≤ G :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have reads (c : L → CriticalEmbedding.E n) (hs : (s:ℝ) ≤ 1) :=
    accurate G g₀ g Fstar installed.1 c s hs μ (jets c)
  refine ⟨jets,transfer earlyCost fixedCost Fstar s μ earlyPay hμ tiny stamp,?_⟩
  have reached := run request common β req pos (min_le_right _ _)
    (fun i ↦ (pars i).nonnegative) (fun i ↦ (pars i).fine_width) G g₁ ε fund
    Fstar installed.1 s μ hμ unit
    (fun c ↦ ⟨short,(reads c short).2.1⟩)
    (fun c ↦ (reads c short).2.2.1) installed.2.2.1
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
  have zeroSlot := spec.2.2.1.trans (enoughAt 0)
  have oneSlot := spec.2.2.2.1.trans (enoughAt 1)
  refine ⟨first,W,bill,packetBill,move,positiveAt,zeroSlot,oneSlot,?_⟩
  intro late
  let reduced := fun i : ℕ => if i ≤ 1 then paid i else min (paid i) (late i:ℝ)
  have reducedPos (i : ℕ) : 0 < reduced i := by
    dsimp only [reduced]
    split
    · exact positiveAt i
    · exact lt_min (positiveAt i) (late i).property
  obtain ⟨tail,paidTail,small₀,small₁,_,buy⟩ := service (fun k => (prices k).1) c hs reduced reducedPos
  have bounded (i : ℕ) : 0 < tail i ∧ tail i ≤ paid i := by
    refine ⟨(paidTail i).1,(paidTail i).2.trans ?_⟩
    dsimp only [reduced]
    split
    · exact le_rfl
    · exact min_le_left _ _
  have zeroEq : tail 0 = paid 0 := by simpa only [reduced, Nat.zero_le, if_true] using small₀
  have oneEq : tail 1 = paid 1 := by simpa only [reduced, le_refl, if_true] using small₁
  have later (i : ℕ) (hi : 1 < i) : tail i ≤ (late i:ℝ) := by
    refine (paidTail i).2.trans ?_
    dsimp only [reduced]
    rw [if_neg (not_le.mpr hi)]
    exact min_le_right _ _
  refine ⟨tail,bounded,zeroEq,oneEq,later,?_⟩
  intro clipped tailCap sys
  obtain ⟨entry,tested,record,obstruction⟩ := tails tail bounded (zeroSlot.trans zeroEq.ge)
    (oneSlot.trans oneEq.ge)
  refine ⟨entry,tested,record,?_⟩
  intro absent trace eligible
  obtain ⟨r,p,positive,valid,reached₁,full,smallRequest,under,atMost,missing,least⟩ :=
    obstruction absent
  have entered : p.amplitude ≤ cap₀ r := under.trans (min_le_right _ _)
  have smallGate : p.amplitude ≤ gate := under.trans ((min_le_left _ _).trans (min_le_right _ _))
  have paidAt : p.amplitude ≤ finiteExitCap ag blocks tail guard hg r :=
    valid.2.2.2.1.trans (finiteExitCap_mono ag blocks clipped tail guard hg
      (fun _ ↦ (min_le_left _ _).trans (min_le_left _ _)) r)
  have smallLate (hr : 1 < r) : p.amplitude ≤ (late r:ℝ) :=
    (paidAt.trans (finiteExitCap_spec ag blocks c s hs tail (fun i => (bounded i).1) guard hg r).2.1).trans (later r hr)
  have charged := buy r positive (source r) p valid.2.1 valid.2.2.2.2.le smallGate paidAt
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
  refine ⟨r,p,positive,valid,reached₁,full,smallRequest,under,atMost,smallLate,charged,missing,least,noWeight,read,?_⟩
  refine quotedFlightGuard_of_width schedule (samplingAt (q:=q) j dual basis ag geo plan) r ?_
  intro sameWidth
  refine registered_reading_at_negative_test (q:=q) j dual basis ag geo plan blocks c s hs
    g Fstar installed.1 μ hμ unit r p collar loss menu (index r) (packetFee r) (owner r)
    (gap r) read ?_
  rw [← sameWidth]
  exact noWeight


theorem ConnectionInstallationUnder.registered_connection_obstruction {Test : Type*} [Fintype Test]
    (orderAt : ℕ → ℕ)
    (collar : MaterialPhaseCollar ag geo.window)
    (carry : ∀ a, tsupport (ag.part a) ⊆ geo.window a)
    (g : Reference.Draft.Metric n M) (cut : ∀ i z, |ag.cutoff i z| ≤ 1)
    (seven : 7 ≤ n) (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    {cb db : ℝ} (hcb : 0 < cb) (hdb : 0 < db) (shapeOrder : ℕ)
    {stored resulting : ℝ → ℝ → (M → Y) → Pos → ℝ → Prop}
    (production : ConnectionInstallationUnder orderAt ag g seven mark cb db shapeOrder stored)
    (transfer : ∀ (A B : ℝ) (F : M → Y) (s : Pos) (μ : ℝ), 0 < A → 0 < μ → μ ≤ ((A+1+max B 1)^2)⁻¹ →
      stored A B F s μ → resulting A B F s μ) :
    ConnectionRegisteredFailureAt (q:=q) (Test:=Test) j dual basis ag geo orderAt collar g seven mark cb db
      shapeOrder resulting := by
  exact ConnectionInstallationUnder.registered_connection_obstruction_using
    (q:=q) (Test:=Test) j dual basis ag geo none orderAt collar carry g cut seven mark
    hcb hdb shapeOrder production transfer

theorem ConnectionInstallationWith.registered_connection_obstruction {Test : Type*} [Fintype Test]
    (collar : MaterialPhaseCollar ag geo.window)
    (carry : ∀ a, tsupport (ag.part a) ⊆ geo.window a)
    (g : Reference.Draft.Metric n M) (cut : ∀ i z, |ag.cutoff i z| ≤ 1)
    (seven : 7 ≤ n) (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    {cb db : ℝ} (hcb : 0 < cb) (hdb : 0 < db) (shapeOrder : ℕ)
    {stored resulting : ℝ → ℝ → (M → Y) → Pos → ℝ → Prop}
    (production : ConnectionInstallationWith ag g seven mark cb db shapeOrder stored)
    (transfer : ∀ (A B : ℝ) (F : M → Y) (s : Pos) (μ : ℝ), 0 < A → 0 < μ → μ ≤ ((A+1+max B 1)^2)⁻¹ →
      stored A B F s μ → resulting A B F s μ) :
    ConnectionRegisteredFailure (q:=q) (Test:=Test) j dual basis ag geo collar g seven mark cb db
      shapeOrder resulting :=
  ConnectionInstallationUnder.registered_connection_obstruction (q:=q) (Test:=Test)
    j dual basis ag geo (connectionPriceOrder n) collar carry g cut seven mark hcb hdb shapeOrder
    production transfer

/-- Pay the positive-order tariff before the slot prices.  The late
prefix is allowed to affect the slope but cannot be charged to a guard
or an already chosen head slot. -/
theorem ConnectionInstallationUnder.registered_curvature_obstruction {Test : Type*} [Fintype Test]
    (orderAt : ℕ → ℕ)
    (collar : MaterialPhaseCollar ag geo.window)
    (carry : ∀ a, tsupport (ag.part a) ⊆ geo.window a)
    (g : Reference.Draft.Metric n M) (cut : ∀ i z, |ag.cutoff i z| ≤ 1)
    (seven : 7 ≤ n) (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    {cb db : ℝ} (hcb : 0 < cb) (hdb : 0 < db) (shapeOrder : ℕ)
    (production : ConnectionInstallationUnder orderAt ag g seven mark cb db shapeOrder
      (ConnectionCurvatureRows ag shapeOrder)) :
    ConnectionRegisteredFailureAt (q:=q) (Test:=Test) j dual basis ag geo orderAt collar g seven mark cb db
      shapeOrder (ConnectionSplitRows ag shapeOrder) :=
  ConnectionInstallationUnder.registered_connection_obstruction
    (q:=q) (Test:=Test) j dual basis ag geo orderAt collar carry g cut seven mark hcb hdb
    shapeOrder production (fun _ _ _ _ _ he hμ tiny data =>
      ConnectionCurvatureRows.split_at_entrance data he hμ tiny)

/-- Pay the positive-order tariff before the slot prices.  The late
prefix is allowed to affect the slope but cannot be charged to a guard
or an already chosen head slot. -/
theorem ConnectionInstallationWith.registered_curvature_obstruction {Test : Type*} [Fintype Test]
    (collar : MaterialPhaseCollar ag geo.window)
    (carry : ∀ a, tsupport (ag.part a) ⊆ geo.window a)
    (g : Reference.Draft.Metric n M) (cut : ∀ i z, |ag.cutoff i z| ≤ 1)
    (seven : 7 ≤ n) (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    {cb db : ℝ} (hcb : 0 < cb) (hdb : 0 < db) (shapeOrder : ℕ)
    (production : ConnectionInstallationWith ag g seven mark cb db shapeOrder
      (ConnectionCurvatureRows ag shapeOrder)) :
    ConnectionRegisteredFailure (q:=q) (Test:=Test) j dual basis ag geo collar g seven mark cb db
      shapeOrder (ConnectionSplitRows ag shapeOrder) :=
  ConnectionInstallationWith.registered_connection_obstruction
    (q:=q) (Test:=Test) j dual basis ag geo collar carry g cut seven mark hcb hdb
    shapeOrder production (fun _ _ _ _ _ he hμ tiny data =>
      ConnectionCurvatureRows.split_at_entrance data he hμ tiny)

/-- Without an additional geometric price, the same two-head execution
applies directly to the measured installation. -/
theorem ConnectionMeasuredInstallation.registered_connection_obstruction {Test : Type*} [Fintype Test]
    (collar : MaterialPhaseCollar ag geo.window)
    (carry : ∀ a, tsupport (ag.part a) ⊆ geo.window a)
    (g : Reference.Draft.Metric n M) (cut : ∀ i z, |ag.cutoff i z| ≤ 1)
    (seven : 7 ≤ n) (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    {cb db : ℝ} (hcb : 0 < cb) (hdb : 0 < db) (shapeOrder : ℕ)
    (production : ConnectionMeasuredInstallation ag g seven mark cb db shapeOrder) :
    ConnectionRegisteredFailure (q:=q) (Test:=Test) j dual basis ag geo collar g seven mark cb db
      shapeOrder (fun _ _ _ _ _ => True) := by
  have ready : ConnectionInstallationWith ag g seven mark cb db shapeOrder
      (fun _ _ _ _ _ => True) := by
    obtain ⟨limit,alive,half,allowance,L₀,α,roomCap,hL,hα,capacity,one,purchase⟩ := production
    refine ⟨limit,alive,half,allowance,L₀,α,roomCap,hL,hα,capacity,one,1,one_pos,?_⟩
    intro blocks G guard hg valid
    obtain ⟨gate,live,service⟩ := purchase blocks guard hg valid
    refine ⟨gate,live,?_⟩
    intro fine finePos same
    refine ⟨1,one_pos,?_⟩
    intro slopeBound pos
    obtain ⟨μ,hμ,small,offer⟩ := service fine finePos same slopeBound pos
    refine ⟨μ,hμ,small,?_⟩
    intro bound hb
    obtain ⟨F,e,narrow,short,installed,jets,connections⟩ := offer bound hb
    exact ⟨F,e,narrow,short,installed,jets,connections,True.intro⟩
  exact ConnectionInstallationWith.registered_connection_obstruction
    (q:=q) (Test:=Test) j dual basis ag geo collar carry g cut seven mark hcb hdb
    shapeOrder ready (fun _ _ _ _ _ _ _ _ proof => proof)

#print axioms ConnectionInstallationUnder.registered_curvature_obstruction
#print axioms ConnectionCurvatureRows.split_at_entrance
#print axioms ConnectionSplitRows.low
#print axioms ConnectionInstallationWith.registered_connection_obstruction
#print axioms ConnectionInstallationWith.registered_curvature_obstruction
#print axioms ConnectionMeasuredInstallation.registered_connection_obstruction

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

