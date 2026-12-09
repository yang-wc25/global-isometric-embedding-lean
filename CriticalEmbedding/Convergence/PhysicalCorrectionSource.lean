import CriticalEmbedding.Convergence.PhysicalAnalyticClass

/-!
# Source derivatives for the finite correction

If the exit grade is m, the packet position estimate uses m+3
derivatives. The demand and the first array of the comparison must
therefore be priced through N=m+3. The comparison position itself
is differentiated through N+1. The partition and transition prices
in the actual block extend through N+1 as well.

The kernel keeps its original moment order throughout. The first block
and its entrance allowance are priced before the finite installation.
The raw graph and its actual stage displacements pay the first reference
rows. Later source prices use that attained reference and material scale.
-/

noncomputable section
open Function Set Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Convergence
open Installation Installation.FirstJetClass Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local instance (priority := 2100) correctionSourceFormNorm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] : SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- This observation prices the actual block geometry through N+1. -/
def CorrectionSourceObservation (A : BufferedScalarAtlas «ι» n M) (B : TransferBlock) (N : ℕ) : Prop :=
  ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1), ∀ i z, z ∈ A.observationSet c s i →
    ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs) B N (A.nativeCharts c s i) z

theorem ExitObservation.lower_grade {G : TransferAtlas n M «ι»} {B : TransferBlock}
    {e : OpenPartialHomeomorph M X} {z : X} {m N : ℕ} (obs : ExitObservation G B N e z)
    (hm : m ≤ N) : ExitObservation G B m e z :=
  ⟨obs.overlap,fun i hi k hk ↦ obs.partition i hi k (by omega),
    fun i hi k hk htop ↦ obs.transition i hi k hk (by omega)⟩

private theorem exists_correctionSource_block (A : BufferedScalarAtlas «ι» n M) (r : ℕ)
    (comparison velocity : ℝ≥0) :
    ∃ B : TransferBlock, B.grade = Checks.outputGrade (blockExponent r) ∧ B.ε = blockExponent r/2048 ∧
      B.comparisonPrice = comparison ∧ B.velocityPrice = velocity ∧
      CorrectionSourceObservation A B (Checks.outputGrade (blockExponent (r+1))+3) := by
  let N := Checks.outputGrade (blockExponent (r+1))+3
  obtain ⟨P,T,hP,hT,price⟩ := A.exists_native_observation_prices (N+1)
  have margin : 4.88 ≤ (blockExponent r/2048)*(Checks.outputGrade (blockExponent r) : ℝ) := by
    nlinarith only [physicalOutputGrade_price r]
  let B : TransferBlock := ⟨Checks.outputGrade (blockExponent r),Fintype.card «ι»,blockExponent r/2048,
    div_pos (blockExponent_pos r) (by norm_num),margin,⟨P,hP⟩,⟨T,zero_le_one.trans hT⟩,comparison,velocity⟩
  refine ⟨B,rfl,rfl,rfl,rfl,?_⟩
  intro c s hs i z hz
  have atPoint := price c s hs i z hz
  exact ⟨Finset.card_le_univ _,fun t ht ↦ (atPoint t ht).1,fun t ht ↦ (atPoint t ht).2⟩

/-- Choose the first block before the installation, with chart prices
through m₁+4 and the original first moment order. -/
theorem exists_correctionSource_first_block (A : BufferedScalarAtlas «ι» n M) (comparison velocity : ℝ≥0) :
    ∃ first : TransferBlock, first.grade = Checks.outputGrade (blockExponent 0) ∧
      first.ε = blockExponent 0/2048 ∧ first.comparisonPrice = comparison ∧ first.velocityPrice = velocity ∧
      CorrectionSourceObservation A first (Checks.outputGrade (blockExponent 1)+3) :=
  exists_correctionSource_block A 0 comparison velocity

/-- Supply later correction prices while keeping the exact first block
that fixed h₀. Its prepaid partition and transition jets are reused. -/
theorem exists_correctionSource_blockFamily_with_first (A : BufferedScalarAtlas «ι» n M)
    (first : TransferBlock) (comparison velocity : ℕ → ℝ≥0)
    (firstGrade : first.grade = Checks.outputGrade (blockExponent 0)) (firstExp : first.ε = blockExponent 0/2048)
    (firstComp : first.comparisonPrice = comparison 0) (firstVel : first.velocityPrice = velocity 0)
    (firstObs : CorrectionSourceObservation A first (Checks.outputGrade (blockExponent 1)+3)) :
    ∃ B : ℕ → TransferBlock, B 0 = first ∧
      (∀ r, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
        (B r).comparisonPrice = comparison r ∧ (B r).velocityPrice = velocity r) ∧
      ∀ r, CorrectionSourceObservation A (B r) ((B (r+1)).grade+3) := by
  choose tail grades exps comp vel obs using fun r : ℕ ↦
    exists_correctionSource_block A (r+1) (comparison (r+1)) (velocity (r+1))
  let B : ℕ → TransferBlock
    | 0 => first
    | r+1 => tail r
  have numerical r : (B r).grade = Checks.outputGrade (blockExponent r) ∧
      (B r).ε = blockExponent r/2048 ∧ (B r).comparisonPrice = comparison r ∧ (B r).velocityPrice = velocity r := by
    cases r with
    | zero => exact ⟨firstGrade,firstExp,firstComp,firstVel⟩
    | succ r => exact ⟨grades r,exps r,comp r,vel r⟩
  refine ⟨B,rfl,numerical,?_⟩
  intro r
  rw [(numerical (r+1)).1]
  cases r with
  | zero => exact firstObs
  | succ r => exact obs r

/-- A first reference half-table at arbitrary N comes from the actual
installation, its raw source through N+1 and the quarter spent by its
finite stage displacements. -/
theorem installed_correctionSource_half (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : {r : ℝ // 0 < r})
    (B : ℕ → TransferBlock) (initial : ℕ → ℝ) (hi : ∀ r, 0 < initial r) (ρ : ℝ) (hρ : 0 < ρ)
    (F V : ℕ → M → Y) (slope : ℕ → ℝ) (t N : ℕ)
    (step : ∀ i < t, F (i+1) = F i + ((s : ℝ)*slope i) • V i)
    (raw : ContMDiff IM IY ∞ (F 0)) (smooth : ∀ i < t, ContMDiff IM IY ∞ (V i))
    (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (rawRows : NativeSourcePositiveJets A (F 0) μ (physicalInitialAmplitude A B initial ρ hρ) (N+1) s)
    (stageRows : ∀ i < t, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j, 2 ≤ j → j ≤ N →
      ((physicalInitialAmplitude A B initial ρ hρ)^(B 0).ε)^(j-1) *
        ‖iteratedFDeriv ℝ (j+1) (V i ∘ ((A.nativeCharts c s a).symm : X → M)) z‖ ≤
          referenceJetStageQuarter t (slope i)) :
    ∀ h u : ℝ, 0 < h → h ≤ physicalInitialAmplitude A B initial ρ hρ → 0 < u → u ≤ 1 →
      ∀ a j, 2 ≤ j → j ≤ N → ∀ z ∈ A.observationSet c s a,
        (u*h^(B 0).ε)^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s (F t) a)) z‖ ≤ 1/2 := by
  let h₀ := physicalInitialAmplitude A B initial ρ hρ
  have hp := physicalInitialAmplitude_spec A B initial ρ hρ hi
  have hhalf : h₀ ≤ 1/2 := hp.2.1
  have quarter : (h₀/2)*μ ≤ 1/4 :=
    (mul_le_of_le_one_right (div_nonneg hp.1.le (by norm_num)) hμ1).trans (by linarith only [hhalf])
  exact installed_initial_firstArray_table_le A c s F V slope t N step raw smooth μ h₀ (B 0).ε
    hμ hp.1 (hp.2.1.trans (by norm_num)) (B 0).ε_pos rawRows (1/2)
    (fun _ _ i ↦ referenceJetStageQuarter t (slope i)) stageRows
    (fun _ _ _ _ ↦ by linarith only [quarter,referenceJetStageQuarter_sum t slope])

/-- The stronger demands and first-array rows at an actual state share its
ordinary analytic class, raw map, physical width and smoothing operator. -/
def PhysicalCorrectionSourceAt (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (B : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (F : M → Y) (μ L α ρ : ℝ) (r : ℕ) (p : State) : Prop :=
  let N := (B (r+1)).grade+3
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

def PhysicalCorrectionSourceClass (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (B : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (F : M → Y) (μ L α : ℝ) (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) : Prop :=
  ∀ r (p : State), PhysicalIterationStandard A c s hs B g F ((s : ℝ)*μ) r p →
    p.amplitude ≤ physicalUniformThreshold A B analytic ρ hρ r → ‖p.low A c s‖ ≤ ρ →
    PhysicalCorrectionSourceAt A c s B g F μ L α ρ r p

/-- Price the loss at the first block before h₀ and its terminal reference
are selected. At that fixed h₀ the chart rows are produced from the genuine
raw graph and the individual displacement jets of the installation. All
later allowances are chosen for F t itself and keep the original entrance. -/
theorem exists_prepaid_physicalCorrectionSource (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i w, |A.cutoff i w| ≤ 1) (g : Reference.Draft.Metric n M) (R : ℝ) :
    ∃ L α lowCap : ℝ, 0 < L ∧ 0 < α ∧ 0 < lowCap ∧ lowCap ≤ 1 ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ lowCap → ∀ (first : TransferBlock) (nextGrade : ℕ),
        ∃ firstCap : ℝ, 0 < firstCap ∧ ∀ (initial : ℕ → ℝ) (hi : ∀ r, 0 < initial r), initial 0 ≤ firstCap →
          ∀ B : ℕ → TransferBlock, B 0 = first → (B 1).grade = nextGrade →
          (∀ r, (B r).grade ≤ (B (r+1)).grade) →
          (∀ r, CorrectionSourceObservation A (B r) ((B (r+1)).grade+3)) →
          ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
            (F V : ℕ → M → Y) (slope : ℕ → ℝ) (t : ℕ),
          (∀ i < t, F (i+1) = F i + ((s : ℝ)*slope i) • V i) →
          ContMDiff IM IY ∞ (F 0) → (∀ i < t, ContMDiff IM IY ∞ (V i)) →
          NativeReferenceSecondThird A c s R (F t) → ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
          let h₀ := physicalInitialAmplitude A B initial ρ hρ
          let hp := (physicalInitialAmplitude_spec A B initial ρ hρ hi).1
          let hsmall : h₀ < 1 := (physicalInitialAmplitude_spec A B initial ρ hρ hi).2.1.trans_lt (by norm_num)
          let start := PhysicalIterationState.first (n := n) (M := M) h₀ hp hsmall
          NativeSourcePositiveJets A (F 0) μ h₀ ((B 1).grade+4) s →
          (∀ i < t, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j, 2 ≤ j → j ≤ (B 1).grade+3 →
            (h₀^(B 0).ε)^(j-1)*‖iteratedFDeriv ℝ (j+1) (V i ∘ ((A.nativeCharts c s a).symm : X → M)) z‖ ≤
              referenceJetStageQuarter t (slope i)) →
          BlockEntrance (PhysicalIterationStandard A c s hs B g (F t) ((s : ℝ)*μ))
            PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
            (physicalUniformThreshold A B initial ρ hρ) ρ 0 start →
          ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
            analytic 0 = h₀ ∧ physicalUniformThreshold A B analytic ρ hρ 0 = h₀ ∧
            physicalInitialAmplitude A B analytic ρ hρ = h₀ ∧
            BlockEntrance (PhysicalIterationStandard A c s hs B g (F t) ((s : ℝ)*μ))
              PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
              (physicalUniformThreshold A B analytic ρ hρ) ρ 0 start ∧
            PhysicalCorrectionSourceClass A c s hs B g (F t) μ L α analytic ρ hρ := by
  obtain ⟨L,α,lowCap,hL,hα,hLow,hLow1,bookLow⟩ := exists_prepaid_physicalAnalyticClass A hA g R
  refine ⟨L,α,lowCap,hL,hα,hLow,hLow1,?_⟩
  intro ρ hρ lowPaid first nextGrade
  obtain ⟨baseCap,hBase,makeBase⟩ := bookLow ρ hρ lowPaid first nextGrade
  obtain ⟨C,cap,_,hCap,_,perturb⟩ := exists_physicalComparisonFirstArray_perturbation_cap
    A first.grade (nextGrade+3) first.ε_pos hρ.le
  refine ⟨min baseCap cap,lt_min hBase hCap,?_⟩
  intro initial hi hFirst B same next grade observe c s hs F V slope t step raw smooth lowRows μ hμ hμ1
    h₀ hp hsmall start rawRows stageRows entrance
  have smoothF (i : ℕ) (hit : i ≤ t) : ContMDiff IM IY ∞ (F i) := by
    induction i with
    | zero => exact raw
    | succ i ih =>
      have lt : i < t := by omega
      rw [step i lt]
      exact (ih lt.le).add (contMDiff_const_rescale (V i) (smooth i lt) ((s : ℝ)*slope i))
  have half := installed_correctionSource_half A c s B initial hi ρ hρ F V slope t ((B 1).grade+3)
    step raw smooth μ hμ hμ1 rawRows stageRows
  have baseObs r i z (hz : z ∈ A.observationSet c s i) :=
    (observe r c s hs i z hz).lower_grade (show (B (r+1)).grade ≤ (B (r+1)).grade+3 by omega)
  obtain ⟨_,base,basePaid,baseZero,_,_,_,baseClass⟩ :=
    makeBase initial hi (hFirst.trans (min_le_left _ _)) B same next grade c s hs baseObs
      (F t) (smoothF t le_rfl) lowRows μ hμ hμ1
      ⟨entrance,fun h u hh ht hu hu1 a j hj hJ z hz ↦ half h u hh ht hu hu1 a j hj (by omega) z hz⟩
  choose tail tailPos below tailRows using fun r : ℕ ↦ exists_physicalComparisonFirstArray_cap
    A c s hs (F t) (smoothF t le_rfl) (B (r+1)).grade ((B (r+2)).grade+3) (B (r+1)).ε_pos hρ.le
  let analytic : ℕ → ℝ
    | 0 => base 0
    | r+1 => min (base (r+1)) (tail r)
  have fees (r : ℕ) : 0 < analytic r ∧ analytic r ≤ base r := by
    cases r with
    | zero => exact ⟨(basePaid 0).1,le_rfl⟩
    | succ j => exact ⟨lt_min (basePaid _).1 (tailPos j),min_le_left _ _⟩
  have elected : analytic 0 = h₀ := baseZero
  have preserved := physicalInitialAmplitude_at_initial_height A B initial analytic ρ hρ elected
  refine ⟨analytic,fun r ↦ ⟨(fees r).1,(fees r).2.trans (basePaid r).2⟩,elected,preserved.1,preserved.2,
    physical_first_entrance_at_coefficient_cap A B initial analytic ρ hρ hi elected c s hs g (F t) μ entrance,?_⟩
  intro r p standard entry low
  let N := (B (r+1)).grade+3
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
      change j ≤ (B 1).grade+3 at hJ
      have ph : p.amplitude ≤ h₀ := analyticPaid.trans_eq elected
      have firstBound : h₀ ≤ initial 0 := (physicalInitialAmplitude_spec A B initial ρ hρ hi).2.2.trans
        (physicalUniformThreshold_spec A B initial ρ hρ hi 0).2.2.1
      obtain ⟨_,_,_,rows⟩ := perturb p.amplitude p.width p.positive
        (((ph.trans firstBound).trans hFirst).trans (min_le_right _ _)) p.width_pos p.width_le_one
      have ref := half p.amplitude p.width p.positive ph p.width_pos p.width_le_one i j hj hJ z hz
      have result := (rows c s hs μ hμ.le hμ1 p.position p.smooth low).2 (F t) (smoothF t le_rfl) «D» i j hj
        (by simpa only [next] using hJ) z hz (by simpa only [same] using ref)
      simpa only [w,same] using result
    | succ l =>
      exact tailRows l p.amplitude p.width p.positive (analyticPaid.trans (min_le_right _ _))
        p.width_pos p.width_le_one μ hμ.le hμ1 p.position p.smooth low «D» j hj hJ i z hz
  · have enough : (B r).grade ≤ N := (grade r).trans (by dsimp [N]; omega)
    exact nativeComparisonDemand_high_jets A hA c s hs (B r) N enough
      g (F t) p.position (smoothF t le_rfl) p.smooth μ p.amplitude p.width ρ p.positive
      p.width_pos p.width_le_one hρ.le exitPaid standard.1 low i z hz (observe r c s hs i z hz)

/-- On the native comparison used by the correction, the third through
the (N+1)-st position jets have exactly the same bounds as the second
through N-th jets of its first array. The unweighted low rows and true
immersion are carried by the analytic state of this identical pair. -/
theorem PhysicalCorrectionSourceAt.native_source {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : {r : ℝ // 0 < r}} (hs : (s : ℝ) ≤ 1) {B : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {F : M → Y} {μ L α ρ : ℝ} {r : ℕ} {p : State} (source : PhysicalCorrectionSourceAt A c s B g F μ L α ρ r p) :
    let N := (B (r+1)).grade+3
    let w := p.width*p.amplitude^(B r).ε
    let σ := (s : ℝ)*μ
    let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let Q := smoothedCorrectionPair (B r).grade w G.part G.chart G.cutoff p.position «D»
    let Fbar := installedPosition F Q.1 σ
    ContMDiff IM IY ∞ Fbar ∧ (∀ x, Function.Injective (mfderiv IM IY Fbar x)) ∧ ∀ i z, z ∈ A.observationSet c s i →
      let f := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
      let T := fderiv ℝ f
      T z ∈ firstJets L α ∧ (∀ j ≤ 2, ‖iteratedFDeriv ℝ j T z‖ ≤ L) ∧
        (∀ j : ℕ, 2 ≤ j → j ≤ N → w^(j-1)*‖iteratedFDeriv ℝ j T z‖ ≤ 1) ∧
        (∀ l : ℕ, 3 ≤ l → l ≤ N+1 → w^(l-2)*‖iteratedFDeriv ℝ l f z‖ ≤ 1) ∧
        ∀ k ≤ N, w^k * ‖iteratedFDeriv ℝ k (fun y ↦ chartComparisonDemand p.amplitude (G.chart i) Q.2 y) z‖ ≤
          p.amplitude * exitGainPrice (n := n) (B r) N ρ := by
  intro N w σ «D» G Q Fbar
  let physical := smoothedCorrectionPair (B r).grade ((s : ℝ)*w) A.part A.chart A.cutoff p.position «D»
  have hw : 0 < w := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have pair : Q = physical := smoothedCorrectionPair_eq_physical A c s (B r).grade hw p.position «D»
  have placement : Fbar = installedPosition F physical.1 σ := by change installedPosition F Q.1 σ = _; rw [pair]
  rw [placement,pair]
  have geo := source.1.2.1
  refine ⟨geo.comparisonSmooth,geo.comparisonImmersion,?_⟩
  intro i z hz f T
  obtain ⟨high,demand⟩ := source.2 i z hz
  refine ⟨geo.comparisonFirst i z hz,geo.array i z hz,high,?_,demand⟩
  intro l hl hN
  have H : w^((l-1)-1)*‖iteratedFDeriv ℝ (l-1) (fderiv ℝ f) z‖ ≤ 1 := high (l-1) (by omega) (by omega)
  rw [norm_iteratedFDeriv_fderiv,show l-1+1 = l by omega,show l-1-1 = l-2 by omega] at H
  exact H

/-- The global reference used in the native strain calculation is
Ghat=s⁻¹Fbar. On the actual observation chart it differs from the centered
comparison by a constant vector. The equality below identifies all positive
multilinear jets, and both tables refer directly to this same global map. -/
theorem PhysicalCorrectionSourceAt.global_comparison_jets {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : {r : ℝ // 0 < r}} (hs : (s : ℝ) ≤ 1) {B : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {F : M → Y} {μ L α ρ : ℝ} {r : ℕ} {p : State} (source : PhysicalCorrectionSourceAt A c s B g F μ L α ρ r p) :
    let N := (B (r+1)).grade+3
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
  intro N w σ «D» G Q Fbar Ghat i z hz localG centered
  have native := source.native_source hs
  have hF : ContMDiff IM IY ∞ Fbar := native.1
  have same (l : ℕ) (hl : 0 < l) : iteratedFDeriv ℝ l localG z = iteratedFDeriv ℝ l centered z :=
    nativeReferenceMap_eq_centered_jet A c s Fbar hF i z hz l hl.ne'
  have rows := native.2.2 i z hz
  refine ⟨same,?_,?_⟩
  · intro l hl hthree
    have lower : ‖iteratedFDeriv ℝ (l-1) (fderiv ℝ centered) z‖ ≤ L := rows.2.1 (l-1) (by omega)
    rw [norm_iteratedFDeriv_fderiv,show l-1+1 = l by omega] at lower
    rwa [same l (by omega)]
  · intro l hl hN
    rw [same l (by omega)]
    exact rows.2.2.2.1 l hl hN

/-- An affine material phase read in the active chart. Its expression in
an overlapping observation chart uses the actual transition between them. -/
def materialAffinePhase (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : {r : ℝ // 0 < r})
    (a : «ι») (ξ : X →L[ℝ] ℝ) (offset : ℝ) : M → ℝ :=
  fun x ↦ ξ (A.nativeCharts c s a x) + offset

/-- For this specified phase the kth derivative in the observing chart
is the covector applied to the kth transition jet. The same transition
price paid in B therefore prices each positive order through N+1; an
arbitrary additive phase constant drops out of every such row. -/
theorem CorrectionSourceObservation.affine_phase_jets {A : BufferedScalarAtlas «ι» n M}
    {B : TransferBlock} {N : ℕ} (paid : CorrectionSourceObservation A B N)
    (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (i : «ι») (z : X)
    (hz : z ∈ A.observationSet c s i) (a : «ι») (ha : a ∈ A.part.fintsupport ((A.nativeCharts c s i).symm z))
    (ξ : X →L[ℝ] ℝ) (offset : ℝ) :
    let ob := A.nativeCharts c s i
    let transition := (A.nativeCharts c s a : M → X) ∘ ob.symm
    let phase := materialAffinePhase A c s a ξ offset ∘ (ob.symm : X → M)
    ContDiffAt ℝ ∞ phase z ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N+1 →
      iteratedFDeriv ℝ k phase z = ξ.compContinuousMultilinearMap (iteratedFDeriv ℝ k transition z) ∧
        ‖iteratedFDeriv ℝ k phase z‖ ≤ ‖ξ‖*(B.transitionPrice : ℝ)^k := by
  intro ob transition phase
  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
  have body : z ∈ ob.target ∩ ob.symm ⁻¹' (G.chart a).source :=
    ⟨(G.regular i).2.2 hz,G.subordinate a ((G.part.mem_fintsupport_iff _ a).mp ha)⟩
  have smooth : ContDiffAt ℝ ∞ transition z :=
    (maximalTransition_contDiffOn (G.maximal a) (G.maximal i)).contDiffAt
      ((ob.isOpen_inter_preimage_symm (G.chart a).open_source).mem_nhds body)
  have linear : ContDiffAt ℝ ∞ ((ξ : X → ℝ) ∘ transition) z := ξ.contDiff.contDiffAt.comp z smooth
  have formula : phase = ((ξ : X → ℝ) ∘ transition) + fun _ ↦ offset := rfl
  have phaseSmooth : ContDiffAt ℝ ∞ phase z := by
    rw [formula]
    exact linear.add contDiffAt_const
  refine ⟨phaseSmooth,?_⟩
  intro k hk hN
  have linearK : ContDiffAt ℝ k ((ξ : X → ℝ) ∘ transition) z := linear.of_le (by simp)
  have derivative : iteratedFDeriv ℝ k phase z = ξ.compContinuousMultilinearMap (iteratedFDeriv ℝ k transition z) := by
    rw [formula,iteratedFDeriv_add_apply linearK contDiffAt_const,iteratedFDeriv_const_of_ne (by omega : k ≠ 0) offset,
      Pi.zero_apply,add_zero,ξ.iteratedFDeriv_comp_left smooth (by simp)]
  refine ⟨derivative,?_⟩
  rw [derivative]
  exact (ξ.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left ((paid c s hs i z hz).transition a ha k hk hN) (norm_nonneg _))

end CriticalEmbedding.Convergence
end
