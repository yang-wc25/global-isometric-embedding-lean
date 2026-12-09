import CriticalEmbedding.Convergence.PhysicalCorrectionSource

/-!
# Prepay the derivative orders of a finite carrier feedback

A single carrier solve is not the complete finite return. With L additional
returns and last velocity grade m+2, the first pass uses grade m+2+L.
Its source and first array require m+3+L derivatives, and its actual
reference map requires one further derivative. The three successive
quartic sources have a further order cascade paid in
`PhysicalQuarticFeedbackOrders`.

This file allows those orders to be selected before the first amplitude
and the finite installation. Later blocks keep that same attained first
reference, spatial scale, first block and first amplitude. The moment
order of the smoothing kernel remains the original block grade.
-/

noncomputable section
open Function Set Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Convergence
open Installation Installation.FirstJetClass Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local instance (priority := 2100) correctionOrderFormNorm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] : SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- The atlas can price any specified finite order without changing the
moment order, the block exponent or the already named scalar fees. -/
theorem exists_correctionOrder_block (A : BufferedScalarAtlas «ι» n M) (r N : ℕ)
    (comparison velocity : ℝ≥0) :
    ∃ B : TransferBlock, B.grade = Checks.outputGrade (blockExponent r) ∧
      B.ε = blockExponent r/2048 ∧ B.comparisonPrice = comparison ∧ B.velocityPrice = velocity ∧
      CorrectionSourceObservation A B N := by
  obtain ⟨P,T,hP,hT,price⟩ := A.exists_native_observation_prices (N+1)
  have margin : 4.88 ≤ (blockExponent r/2048)*(Checks.outputGrade (blockExponent r) : ℝ) := by
    nlinarith only [physicalOutputGrade_price r]
  let B : TransferBlock := ⟨Checks.outputGrade (blockExponent r),Fintype.card «ι»,blockExponent r/2048,
    div_pos (blockExponent_pos r) (by norm_num),margin,⟨P,hP⟩,⟨T,zero_le_one.trans hT⟩,
    comparison,velocity⟩
  refine ⟨B,rfl,rfl,rfl,rfl,?_⟩
  intro c s hs i z hz
  have atPoint := price c s hs i z hz
  exact ⟨Finset.card_le_univ _,fun a ha ↦ (atPoint a ha).1,fun a ha ↦ (atPoint a ha).2⟩

/-- A first block whose order was paid before installation is kept
literally fixed while the later finite order table is assembled. -/
theorem exists_correctionOrder_blockFamily_with_first (A : BufferedScalarAtlas «ι» n M)
    (orders : ℕ → ℕ) (first : TransferBlock) (comparison velocity : ℕ → ℝ≥0)
    (firstGrade : first.grade = Checks.outputGrade (blockExponent 0))
    (firstExp : first.ε = blockExponent 0/2048)
    (firstComp : first.comparisonPrice = comparison 0) (firstVel : first.velocityPrice = velocity 0)
    (firstObs : CorrectionSourceObservation A first (orders 0)) :
    ∃ B : ℕ → TransferBlock, B 0 = first ∧
      (∀ r, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
        (B r).comparisonPrice = comparison r ∧ (B r).velocityPrice = velocity r) ∧
      ∀ r, CorrectionSourceObservation A (B r) (orders r) := by
  choose tail grades exps comp vel obs using fun r : ℕ ↦
    exists_correctionOrder_block A (r+1) (orders (r+1)) (comparison (r+1)) (velocity (r+1))
  let B : ℕ → TransferBlock
    | 0 => first
    | r+1 => tail r
  refine ⟨B,rfl,?_,?_⟩
  · intro r
    cases r with
    | zero => exact ⟨firstGrade,firstExp,firstComp,firstVel⟩
    | succ r => exact ⟨grades r,exps r,comp r,vel r⟩
  · intro r
    cases r with
    | zero => exact firstObs
    | succ r => exact obs r

/-- There are L additional returns after the first carrier solve. This
finite order is fixed before the atlas prices and the first amplitude. -/
def physicalFeedbackOrder (r L : ℕ) : ℕ :=
  Checks.outputGrade (blockExponent (r+1))+3+L

/-- The first atlas table pays every subsequent derivative loss before
the finite installation chooses its common physical scale. -/
theorem exists_correctionFeedback_first_block (A : BufferedScalarAtlas «ι» n M) (L : ℕ)
    (comparison velocity : ℝ≥0) :
    ∃ first : TransferBlock, first.grade = Checks.outputGrade (blockExponent 0) ∧
      first.ε = blockExponent 0/2048 ∧ first.comparisonPrice = comparison ∧
      first.velocityPrice = velocity ∧ CorrectionSourceObservation A first (physicalFeedbackOrder 0 L) :=
  exists_correctionOrder_block A 0 (physicalFeedbackOrder 0 L) comparison velocity

/-- Later feedback depths may depend on the block, while the first
block and its already paid feedback depth remain exactly unchanged. -/
theorem exists_correctionFeedback_blockFamily_with_first (A : BufferedScalarAtlas «ι» n M)
    (returns : ℕ → ℕ) (first : TransferBlock) (comparison velocity : ℕ → ℝ≥0)
    (firstGrade : first.grade = Checks.outputGrade (blockExponent 0))
    (firstExp : first.ε = blockExponent 0/2048)
    (firstComp : first.comparisonPrice = comparison 0) (firstVel : first.velocityPrice = velocity 0)
    (firstObs : CorrectionSourceObservation A first (physicalFeedbackOrder 0 (returns 0))) :
    ∃ B : ℕ → TransferBlock, B 0 = first ∧
      (∀ r, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
        (B r).comparisonPrice = comparison r ∧ (B r).velocityPrice = velocity r) ∧
      (∀ r, (B (r+1)).grade ≤ physicalFeedbackOrder r (returns r)) ∧
      ∀ r, CorrectionSourceObservation A (B r) ((B (r+1)).grade+3+returns r) := by
  obtain ⟨B,same,shape,paid⟩ := exists_correctionOrder_blockFamily_with_first A
    (fun r ↦ physicalFeedbackOrder r (returns r)) first comparison velocity
    firstGrade firstExp firstComp firstVel firstObs
  refine ⟨B,same,shape,?_,?_⟩
  · intro r
    rw [(shape (r+1)).1]
    dsimp [physicalFeedbackOrder]
    omega
  · intro r
    rw [(shape (r+1)).1]
    exact paid r

/-- Demand and first-array estimates at the selected order refer to the
ordinary analytic state and its one physical smoothing pair. -/
def PhysicalCorrectionOrderAt (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (B : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (F : M → Y) (μ L α ρ : ℝ) (r N : ℕ) (p : State) : Prop :=
  let w := p.width*p.amplitude^(B r).ε
  let σ := (s : ℝ)*μ
  let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  let Q := smoothedCorrectionPair (B r).grade ((s : ℝ)*w) A.part A.chart A.cutoff p.position «D»
  PhysicalAnalyticState A c s B g F μ L α ρ r p ∧ ∀ i z, z ∈ A.observationSet c s i →
    (∀ j : ℕ, 2 ≤ j → j ≤ N → w^(j-1) *
      ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray A c s (B r).grade w μ F p.position «D» i) z‖ ≤ 1) ∧
    ∀ k ≤ N, w^k * ‖iteratedFDeriv ℝ k
      (fun y ↦ chartComparisonDemand p.amplitude (A.nativeCharts c s i) Q.2 y) z‖ ≤
      p.amplitude * exitGainPrice (n := n) (B r) N ρ

def PhysicalCorrectionOrderClass (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (B : ℕ → TransferBlock) (orders : ℕ → ℕ)
    (g : Reference.Draft.Metric n M) (F : M → Y) (μ L α : ℝ) (analytic : ℕ → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ) : Prop :=
  ∀ r (p : State), PhysicalIterationStandard A c s hs B g F ((s : ℝ)*μ) r p →
    p.amplitude ≤ physicalUniformThreshold A B analytic ρ hρ r → ‖p.low A c s‖ ≤ ρ →
    PhysicalCorrectionOrderAt A c s B g F μ L α ρ r (orders r) p

/-- The first order is fixed before its amplitude and reference. The
source rows of the raw graph and of the actual finite displacements pay
that order at the original spatial scale. No later reduction of s or h₀
is used to obtain the first feedback table. -/
theorem exists_prepaid_physicalCorrectionOrderClass (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i w, |A.cutoff i w| ≤ 1) (g : Reference.Draft.Metric n M) (R : ℝ) :
    ∃ L α lowCap : ℝ, 0 < L ∧ 0 < α ∧ 0 < lowCap ∧ lowCap ≤ 1 ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ lowCap → ∀ (first : TransferBlock) (nextGrade firstOrder : ℕ),
        ∃ firstCap : ℝ, 0 < firstCap ∧ ∀ (initial : ℕ → ℝ) (hi : ∀ r, 0 < initial r),
          initial 0 ≤ firstCap → ∀ (B : ℕ → TransferBlock) (orders : ℕ → ℕ),
          B 0 = first → (B 1).grade = nextGrade → orders 0 = firstOrder →
          (∀ r, (B r).grade ≤ (B (r+1)).grade) → (∀ r, (B (r+1)).grade ≤ orders r) →
          (∀ r, CorrectionSourceObservation A (B r) (orders r)) →
          ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
            (F V : ℕ → M → Y) (slope : ℕ → ℝ) (t : ℕ),
          (∀ i < t, F (i+1) = F i + ((s : ℝ)*slope i) • V i) →
          ContMDiff IM IY ∞ (F 0) → (∀ i < t, ContMDiff IM IY ∞ (V i)) →
          NativeReferenceSecondThird A c s R (F t) → ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
          let h₀ := physicalInitialAmplitude A B initial ρ hρ
          let hp := (physicalInitialAmplitude_spec A B initial ρ hρ hi).1
          let hsmall : h₀ < 1 := (physicalInitialAmplitude_spec A B initial ρ hρ hi).2.1.trans_lt (by norm_num)
          let start := PhysicalIterationState.first (n := n) (M := M) h₀ hp hsmall
          NativeSourcePositiveJets A (F 0) μ h₀ (firstOrder+1) s →
          (∀ i < t, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j, 2 ≤ j → j ≤ firstOrder →
            (h₀^(B 0).ε)^(j-1)*‖iteratedFDeriv ℝ (j+1)
              (V i ∘ ((A.nativeCharts c s a).symm : X → M)) z‖ ≤ referenceJetStageQuarter t (slope i)) →
          BlockEntrance (PhysicalIterationStandard A c s hs B g (F t) ((s : ℝ)*μ))
            PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
            (physicalUniformThreshold A B initial ρ hρ) ρ 0 start →
          ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
            analytic 0 = h₀ ∧ physicalUniformThreshold A B analytic ρ hρ 0 = h₀ ∧
            physicalInitialAmplitude A B analytic ρ hρ = h₀ ∧
            BlockEntrance (PhysicalIterationStandard A c s hs B g (F t) ((s : ℝ)*μ))
              PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
              (physicalUniformThreshold A B analytic ρ hρ) ρ 0 start ∧
            PhysicalCorrectionOrderClass A c s hs B orders g (F t) μ L α analytic ρ hρ := by
  obtain ⟨L,α,lowCap,hL,hα,hLow,hLow1,bookLow⟩ := exists_prepaid_physicalAnalyticClass A hA g R
  refine ⟨L,α,lowCap,hL,hα,hLow,hLow1,?_⟩
  intro ρ hρ lowPaid first nextGrade firstOrder
  obtain ⟨baseCap,hBase,makeBase⟩ := bookLow ρ hρ lowPaid first nextGrade
  obtain ⟨C,cap,_,hCap,_,perturb⟩ := exists_physicalComparisonFirstArray_perturbation_cap
    A first.grade firstOrder first.ε_pos hρ.le
  refine ⟨min baseCap cap,lt_min hBase hCap,?_⟩
  intro initial hi hFirst B orders same next orderZero grade enough observe c s hs F V slope t
    step raw smooth lowRows μ hμ hμ1 h₀ hp hsmall start rawRows stageRows entrance
  have smoothF (i : ℕ) (hit : i ≤ t) : ContMDiff IM IY ∞ (F i) := by
    induction i with
    | zero => exact raw
    | succ i ih =>
      have lt : i < t := by omega
      rw [step i lt]
      exact (ih lt.le).add (contMDiff_const_rescale (V i) (smooth i lt) ((s : ℝ)*slope i))
  have half := installed_correctionSource_half A c s B initial hi ρ hρ F V slope t firstOrder
    step raw smooth μ hμ hμ1 rawRows stageRows
  have firstEnough : (B 1).grade ≤ firstOrder := (enough 0).trans_eq orderZero
  have baseObs r i z (hz : z ∈ A.observationSet c s i) :=
    (observe r c s hs i z hz).lower_grade (enough r)
  obtain ⟨_,base,basePaid,baseZero,_,_,_,baseClass⟩ :=
    makeBase initial hi (hFirst.trans (min_le_left _ _)) B same next grade c s hs baseObs
      (F t) (smoothF t le_rfl) lowRows μ hμ hμ1
      ⟨entrance,fun h u hh ht hu hu1 a j hj hJ z hz ↦
        half h u hh ht hu hu1 a j hj (hJ.trans firstEnough) z hz⟩
  choose tail tailPos below tailRows using fun r : ℕ ↦ exists_physicalComparisonFirstArray_cap
    A c s hs (F t) (smoothF t le_rfl) (B (r+1)).grade (orders (r+1)) (B (r+1)).ε_pos hρ.le
  let analytic : ℕ → ℝ
    | 0 => base 0
    | r+1 => min (base (r+1)) (tail r)
  have fees (r : ℕ) : 0 < analytic r ∧ analytic r ≤ base r := by
    cases r with
    | zero => exact ⟨(basePaid 0).1,le_rfl⟩
    | succ j => exact ⟨lt_min (basePaid _).1 (tailPos j),min_le_left _ _⟩
  have elected : analytic 0 = h₀ := baseZero
  have preserved := physicalInitialAmplitude_at_initial_height A B initial analytic ρ hρ elected
  refine ⟨analytic,fun r ↦ ⟨(fees r).1,(fees r).2.trans (basePaid r).2⟩,
    elected,preserved.1,preserved.2,
    physical_first_entrance_at_coefficient_cap A B initial analytic ρ hρ hi elected c s hs g (F t) μ entrance,?_⟩
  intro r p standard entry low
  let N := orders r
  let w := p.width*p.amplitude^(B r).ε
  let σ := (s : ℝ)*μ
  let «D» := originalTransferDemand g (installedPosition (F t) p.position σ) σ p.amplitude
  let Q := smoothedCorrectionPair (B r).grade ((s : ℝ)*w) A.part A.chart A.cutoff p.position «D»
  change PhysicalAnalyticState A c s B g (F t) μ L α ρ r p ∧ ∀ i z, z ∈ A.observationSet c s i →
    (∀ j : ℕ, 2 ≤ j → j ≤ N → w^(j-1) *
      ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray A c s (B r).grade w μ (F t) p.position «D» i) z‖ ≤ 1) ∧
    ∀ k ≤ N, w^k * ‖iteratedFDeriv ℝ k
      (fun y ↦ chartComparisonDemand p.amplitude (A.nativeCharts c s i) Q.2 y) z‖ ≤
      p.amplitude * exitGainPrice (n := n) (B r) N ρ
  have oldEntry : p.amplitude ≤ physicalUniformThreshold A B base ρ hρ r :=
    entry.trans (min_le_min (fees r).2 le_rfl)
  have analyticPaid : p.amplitude ≤ analytic r := entry.trans (min_le_left _ _)
  have exitPaid := entry.trans (physicalUniformThreshold_native A B analytic ρ hρ c s hs r).2
  refine ⟨baseClass r p standard oldEntry low,?_⟩
  intro i z hz
  refine ⟨?_,?_⟩
  · intro j hj hJ
    cases r with
    | zero =>
      change j ≤ orders 0 at hJ
      rw [orderZero] at hJ
      have ph : p.amplitude ≤ h₀ := analyticPaid.trans_eq elected
      have firstBound : h₀ ≤ initial 0 := (physicalInitialAmplitude_spec A B initial ρ hρ hi).2.2.trans
        (physicalUniformThreshold_spec A B initial ρ hρ hi 0).2.2.1
      obtain ⟨_,_,_,rows⟩ := perturb p.amplitude p.width p.positive
        (((ph.trans firstBound).trans hFirst).trans (min_le_right _ _)) p.width_pos p.width_le_one
      have ref := half p.amplitude p.width p.positive ph p.width_pos p.width_le_one i j hj hJ z hz
      have result := (rows c s hs μ hμ.le hμ1 p.position p.smooth low).2 (F t) (smoothF t le_rfl)
        «D» i j hj hJ z hz (by simpa only [same] using ref)
      simpa only [w,same] using result
    | succ l =>
      exact tailRows l p.amplitude p.width p.positive (analyticPaid.trans (min_le_right _ _))
        p.width_pos p.width_le_one μ hμ.le hμ1 p.position p.smooth low «D» j hj hJ i z hz
  · exact nativeComparisonDemand_high_jets A hA c s hs (B r) (orders r) ((grade r).trans (enough r))
      g (F t) p.position (smoothF t le_rfl) p.smooth μ p.amplitude p.width ρ p.positive
      p.width_pos p.width_le_one hρ.le exitPaid standard.1 low i z hz (observe r c s hs i z hz)

/-- These are the genuine native-chart jets of the comparison made from
that state. N is the chosen finite feedback order, not the moment order
of the kernel and not a new scale for the installed reference. -/
theorem PhysicalCorrectionOrderAt.native_source {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : {r : ℝ // 0 < r}} (hs : (s : ℝ) ≤ 1) {B : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {F : M → Y} {μ L α ρ : ℝ} {r N : ℕ} {p : State}
    (source : PhysicalCorrectionOrderAt A c s B g F μ L α ρ r N p) :
    let w := p.width*p.amplitude^(B r).ε
    let σ := (s : ℝ)*μ
    let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let Q := smoothedCorrectionPair (B r).grade w G.part G.chart G.cutoff p.position «D»
    let Fbar := installedPosition F Q.1 σ
    ContMDiff IM IY ∞ Fbar ∧ (∀ x, Function.Injective (mfderiv IM IY Fbar x)) ∧
      ∀ i z, z ∈ A.observationSet c s i →
      let f := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
      let T := fderiv ℝ f
      T z ∈ firstJets L α ∧ (∀ j ≤ 2, ‖iteratedFDeriv ℝ j T z‖ ≤ L) ∧
        (∀ j : ℕ, 2 ≤ j → j ≤ N → w^(j-1)*‖iteratedFDeriv ℝ j T z‖ ≤ 1) ∧
        (∀ l : ℕ, 3 ≤ l → l ≤ N+1 → w^(l-2)*‖iteratedFDeriv ℝ l f z‖ ≤ 1) ∧
        ∀ k ≤ N, w^k*‖iteratedFDeriv ℝ k
          (fun y ↦ chartComparisonDemand p.amplitude (G.chart i) Q.2 y) z‖ ≤
          p.amplitude * exitGainPrice (n := n) (B r) N ρ := by
  intro w σ «D» G Q Fbar
  let physical := smoothedCorrectionPair (B r).grade ((s : ℝ)*w) A.part A.chart A.cutoff p.position «D»
  have hw : 0 < w := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have pair : Q = physical := smoothedCorrectionPair_eq_physical A c s (B r).grade hw p.position «D»
  have placement : Fbar = installedPosition F physical.1 σ := by
    change installedPosition F Q.1 σ = _
    rw [pair]
  rw [placement,pair]
  have geo := source.1.2.1
  refine ⟨geo.comparisonSmooth,geo.comparisonImmersion,?_⟩
  intro i z hz f T
  obtain ⟨high,demand⟩ := source.2 i z hz
  refine ⟨geo.comparisonFirst i z hz,geo.array i z hz,high,?_,demand⟩
  intro l hl hN
  have H : w^((l-1)-1)*‖iteratedFDeriv ℝ (l-1) (fderiv ℝ f) z‖ ≤ 1 :=
    high (l-1) (by omega) (by omega)
  rw [norm_iteratedFDeriv_fderiv,show l-1+1 = l by omega,show l-1-1 = l-2 by omega] at H
  exact H

/-- The full global comparison used by the carrier inverse has exactly
these positive jets. Its centered representative differs only by the
actual constant reference value in this same chart. -/
theorem PhysicalCorrectionOrderAt.global_comparison_jets {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : {r : ℝ // 0 < r}} (hs : (s : ℝ) ≤ 1) {B : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {F : M → Y} {μ L α ρ : ℝ} {r N : ℕ} {p : State}
    (source : PhysicalCorrectionOrderAt A c s B g F μ L α ρ r N p) :
    let w := p.width*p.amplitude^(B r).ε
    let σ := (s : ℝ)*μ
    let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let Q := smoothedCorrectionPair (B r).grade w G.part G.chart G.cutoff p.position «D»
    let Fbar := installedPosition F Q.1 σ
    let Ghat := (s : ℝ)⁻¹ • Fbar
    ∀ i z, z ∈ A.observationSet c s i →
      let localG := Ghat ∘ ((G.chart i).symm : X → M)
      let centered := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
      (∀ l : ℕ, 0 < l → iteratedFDeriv ℝ l localG z = iteratedFDeriv ℝ l centered z) ∧
        (∀ l : ℕ, 1 ≤ l → l ≤ 3 → ‖iteratedFDeriv ℝ l localG z‖ ≤ L) ∧
        ∀ l : ℕ, 3 ≤ l → l ≤ N+1 → w^(l-2)*‖iteratedFDeriv ℝ l localG z‖ ≤ 1 := by
  intro w σ «D» G Q Fbar Ghat i z hz localG centered
  have native := source.native_source hs
  have hF : ContMDiff IM IY ∞ Fbar := native.1
  have same (l : ℕ) (hl : 0 < l) : iteratedFDeriv ℝ l localG z = iteratedFDeriv ℝ l centered z :=
    nativeReferenceMap_eq_centered_jet A c s Fbar hF i z hz l hl.ne'
  have rows := native.2.2 i z hz
  refine ⟨same,?_,?_⟩
  · intro l hl hthree
    have lower : ‖iteratedFDeriv ℝ (l-1) (fderiv ℝ centered) z‖ ≤ L :=
      rows.2.1 (l-1) (by omega)
    rw [norm_iteratedFDeriv_fderiv,show l-1+1 = l by omega] at lower
    rw [same l (by omega)]
    exact lower
  · intro l hl htop
    rw [same l (by omega)]
    exact rows.2.2.2.1 l hl htop

/-- Read every decreasing source order from the same comparison pair.
The demand price remains the prepaid price at N; discarding derivatives
does not assert that the separately defined smaller-order price is less.
At j=extra the map is priced through m+4 and its source through m+3. -/
theorem PhysicalCorrectionOrderAt.feedback_source_rows
    {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X} {s : {r : ℝ // 0 < r}}
    (hs : (s : ℝ) ≤ 1) {B : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {F : M → Y} {μ L α ρ : ℝ} {r N : ℕ} {p : State}
    (source : PhysicalCorrectionOrderAt A c s B g F μ L α ρ r N p)
    (m extra : ℕ) (order : m+3+extra ≤ N) :
    let b := p.width*p.amplitude^(B r).ε
    let σ := (s : ℝ)*μ
    let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let Q := smoothedCorrectionPair (B r).grade b G.part G.chart G.cutoff p.position «D»
    let Fbar := installedPosition F Q.1 σ
    ∀ i z, z ∈ A.observationSet c s i → ∀ j : Fin (extra+1),
      let grade := m+2+(extra-j.val)
      let f := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
      (∀ k : ℕ, 2 ≤ k → k ≤ grade+1 →
        b^(k-1)*‖iteratedFDeriv ℝ k (fderiv ℝ f) z‖ ≤ 1) ∧
      (∀ k : ℕ, 3 ≤ k → k ≤ grade+2 →
        b^(k-2)*‖iteratedFDeriv ℝ k f z‖ ≤ 1) ∧
      ∀ k ≤ grade+1, b^k*‖iteratedFDeriv ℝ k
        (fun y ↦ chartComparisonDemand p.amplitude (G.chart i) Q.2 y) z‖ ≤
        p.amplitude*exitGainPrice (n := n) (B r) N ρ := by
  intro b σ «D» G Q Fbar i z hz j grade f
  have bounds := (source.native_source hs).2.2 i z hz
  have sourceOrder : grade+1 ≤ N := by dsimp [grade]; omega
  refine ⟨?_,?_,?_⟩
  · intro k hk htop
    exact bounds.2.2.1 k hk (htop.trans sourceOrder)
  · intro k hk htop
    exact bounds.2.2.2.1 k hk (by omega)
  · intro k htop
    exact bounds.2.2.2.2 k (htop.trans sourceOrder)

#print axioms exists_correctionOrder_blockFamily_with_first
#print axioms exists_correctionFeedback_blockFamily_with_first
#print axioms exists_prepaid_physicalCorrectionOrderClass
#print axioms PhysicalCorrectionOrderAt.native_source
#print axioms PhysicalCorrectionOrderAt.global_comparison_jets
#print axioms PhysicalCorrectionOrderAt.feedback_source_rows

end CriticalEmbedding.Convergence
end
