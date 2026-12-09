import CriticalEmbedding.Endpoint.WaveformHeightEndpoint
import CriticalEmbedding.Endpoint.CorrectionSourceEndpoint

/-!
# From the actual finite waveforms to the recorded correction source and series

The first block and the next observation grade pay for the source before
the initial amplitude is fixed. The realized waveforms provide the same
physical map, divided directions, native reference and stage quarters to
the correction source and the projected height estimate. Only future
caps are refined after installation. The final series uses the actual
four weights returned on each reachable prefix.
-/

noncomputable section

open Set Filter Manifold Bundle Topology GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff BigOperators NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1
open Installation.TerminalMetricBudget TerminalMetricBudget.InstalledPacket

universe u v

variable {n a : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {«ι» : Type v} [Fintype «ι»] [CompactSpace M] [T2Space M]

local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "Scale" => {r : ℝ // 0 < r}
local notation "State" => PhysicalIterationState (n := n) (M := M)
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M
local notation "MetricData" => Reference.Draft.Metric n M

@[reducible] private local instance (priority := 2500) waveformSourceRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) waveformSourceFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

/-- The source observations and the prices of the actual four weight
solvers are registered on the same blocks as the series construction. -/
def WaveformRecordedEvaluator (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (g auxiliary : MetricData) (R : V →L[ℝ] E a) (cb db reserve : ℝ)
    (K fee : ℕ → Fin 4 → ℝ≥0) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
  ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve → ∀ (analytic β : ℕ → ℝ), (∀ r, 0 < analytic r) →
    (∀ r, 0 ≤ β r) → (∀ r, 2*β r ≤ blockExponent r/4096) →
    ∀ (Fstar : M → V), ContMDiff IM IV ∞ Fstar → ∀ (c : «ι» → X) (s : Scale)
      (hs : (s : ℝ) ≤ 1) (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ (h : ℝ) (hp : 0 < h) (hsmall : h < 1),
    let start := PhysicalIterationState.first (n := n) (M := M) h hp hsmall
    let cap := finiteExitCap A B analytic ρ hρ
    BlockEntrance (PhysicalIterationStandard A c s hs B.block g Fstar ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0 cap ρ 0 start →
    Reference.Draft.heightMargins (R ∘ Fstar) distance cb db →
    ReachableQuarticComponentSupply A c s hs B.block g Fstar ((s : ℝ)*μ) K fee β cap ρ start →
    RecordedWeightResult A c s hs B.block g Fstar K fee β cap ρ μ h hp hsmall

/-- The recorded continuation consumes the four priced physical weights
at each reached state of the installed map. -/
def WaveformPricedEvaluator (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (g auxiliary : MetricData) (R : V →L[ℝ] E a) (cb db reserve : ℝ)
    (K fee : ℕ → Fin 4 → ℝ≥0) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
  ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve → ∀ (analytic β : ℕ → ℝ), (∀ r, 0 < analytic r) →
    (∀ r, 0 ≤ β r) → (∀ r, 2*β r ≤ blockExponent r/4096) →
    ∀ (Fstar : M → V), ContMDiff IM IV ∞ Fstar → ∀ (c : «ι» → X) (s : Scale)
      (hs : (s : ℝ) ≤ 1) (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ (h : ℝ) (hp : 0 < h) (hsmall : h < 1),
    let start := PhysicalIterationState.first (n := n) (M := M) h hp hsmall
    let cap := finiteExitCap A B analytic ρ hρ
    BlockEntrance (PhysicalIterationStandard A c s hs B.block g Fstar ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0 cap ρ 0 start →
    Reference.Draft.heightMargins (R ∘ Fstar) distance cb db →
    ReachablePricedQuarticWeights A c s hs B.block g Fstar ((s : ℝ)*μ) K fee β cap ρ start →
    RecordedWeightResult A c s hs B.block g Fstar K fee β cap ρ μ h hp hsmall

/-- The component construction supplies prices for its own four fields. -/
theorem WaveformPricedEvaluator.recorded {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {g auxiliary : MetricData} {R : V →L[ℝ] E a} {cb db reserve : ℝ} {K fee : ℕ → Fin 4 → ℝ≥0}
    (use : WaveformPricedEvaluator A B g auxiliary R cb db reserve K fee) :
    WaveformRecordedEvaluator A B g auxiliary R cb db reserve K fee := by
  refine fun ρ hρ within analytic β positive hβ₀ hβ Fstar smooth c s hs μ hμ hμ₁ h hp hsmall
    entrance height supply ↦ ?_
  exact use ρ hρ within analytic β positive hβ₀ hβ Fstar smooth c s hs μ hμ hμ₁ h hp hsmall
    entrance height (ReachableQuarticComponentSupply.priced A c s hs B.block g Fstar ((s : ℝ)*μ) supply)

/-- The series evaluator accepts the already elected source blocks. Its
price and height reserve do not depend on a later choice of finite
feedback order or on the corresponding stronger atlas observations. -/
theorem exists_uniform_waveform_priced_evaluator (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧ ∀ {a : ℕ} (R : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ reserve : ℝ, 0 < reserve ∧ (‖R‖*price)*reserve < cb ∧ 2*((‖R‖*price)*reserve) < db ∧
        ∀ (K fee : ℕ → Fin 4 → ℝ≥0) (B : PhysicalTransferBlocks A),
          QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
            (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) →
          (∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3)) →
          WaveformPricedEvaluator A B g auxiliary R cb db reserve K fee := by
  obtain ⟨price,hprice,universal⟩ := exists_uniform_local_physical_pair_series.{u,v} g auxiliary A
  refine ⟨price,hprice,?_⟩
  intro a R cb db hcb hdb
  obtain ⟨reserve,hr,chord,value,execute⟩ := universal R hcb hdb
  refine ⟨reserve,hr,chord,value,?_⟩
  intro K fee B shape observations
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
  intro ρ hρ within analytic β positive hβ₀ hβ Fstar smooth c s hs μ hμ hμ1 h hp hsmall
    start cap entrance height supply
  let σ := (s : ℝ)*μ
  let «D» := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
  let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β
  let system := «D».withRecordedSteps record start
  have grades := fun r ↦ (shape r).1
  have exponent := fun r ↦ (shape r).2.1
  have comp (r : ℕ) : quarticBlockComparisonPrice (B.block (r+1)).grade (K r) (fee r) ≤ (B.block r).comparisonPrice := by
    exact le_of_eq (by rw [grades (r+1),(shape r).2.2.1])
  have bounds := finiteExitCap_spec A B c s hs analytic positive ρ hρ
  have continuity : system.Continuation cap ρ := weightContinuation_of_reachable_prices A c s hs
    B.block g Fstar σ hA smooth (mul_pos s.property hμ).ne' K fee β cap ρ hρ start grades exponent
    (fun r ↦ (shape r).2.2.2.symm.le) comp hβ₀ hβ (fun r ↦ (bounds r).2.2.1)
    (fun r ↦ (bounds r).2.2.2) (fun r i z hz ↦ (observations r c s hs i z hz).lower_grade (by omega)) supply
  have initial : system.standard 0 start := ⟨entrance.1,LocalCorrectionSystem.Reached.initial⟩
  have same : system.position start = system.reference := PhysicalIterationState.first_low A c s h hp hsmall
  have zeroReg : ContMDiff IM IV ∞ ((s : ℝ) • start.position) := by
    change ContMDiff IM IV ∞ ((s : ℝ) • (0 : M → V))
    rw [smul_zero]
    exact contMDiff_const
  have zeroHeight : Reference.Draft.heightMargins
      (fun x ↦ R (installedPosition Fstar ((s : ℝ) • start.position) μ x)) distance cb db := by
    simpa only [start,PhysicalIterationState.first,installedPosition,smul_zero,add_zero,Function.comp_def,distance] using height
  have edges (r : ℕ) (p q : State) (op : system.raw r p q) :
      Nonempty (LocalPhysicalPairEdge A (B.block r) g Fstar ((s : ℝ) • p.position) ((s : ℝ) • q.position)
        ((s : ℝ) • p.move q) r c s hs μ p.amplitude (B.block r).velocityPrice (β r)) :=
    ⟨PhysicalFiniteStep.localPhysicalPairEdge op.1 hμ.ne' grades (exponent r) (hβ₀ r) (hβ r)⟩
  obtain ⟨run,witness⟩ := execute B State (A.JetSpace c s 0 3 V) ρ hρ within system
    (physicalUniformThreshold A B.block analytic ρ hρ) β
    (fun r ↦ (physicalUniformThreshold_spec A B.block analytic ρ hρ positive r).1) hβ₀ hβ c s hs μ hμ hμ1
    start initial hp hsmall entrance.2.2.2.1 same continuity Fstar (fun p ↦ (s : ℝ) • p.position)
    (fun _ p q ↦ (s : ℝ) • p.move q) smooth zeroReg edges zeroHeight
  exact ⟨run.forgetStepRecords,fun j ↦ (run.edge j).2,by
    rwa [physicalSeries_first_eq_installedQuarticSeries run Fstar s μ] at witness⟩

/-- The component evaluator uses the same reserve and the same transfer blocks. -/
theorem exists_uniform_waveform_recorded_evaluator (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧ ∀ {a : ℕ} (R : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ reserve : ℝ, 0 < reserve ∧ (‖R‖*price)*reserve < cb ∧ 2*((‖R‖*price)*reserve) < db ∧
        ∀ (K fee : ℕ → Fin 4 → ℝ≥0) (B : PhysicalTransferBlocks A),
          QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
            (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) →
          (∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3)) →
          WaveformRecordedEvaluator A B g auxiliary R cb db reserve K fee := by
  obtain ⟨price, positive, choose⟩ := exists_uniform_waveform_priced_evaluator g auxiliary A hA
  refine ⟨price, positive, ?_⟩
  intro a R cb db hcb hdb
  obtain ⟨reserve, hr, chord, value, use⟩ := choose R hcb hdb
  exact ⟨reserve, hr, chord, value, fun K fee B shape observations ↦
    WaveformPricedEvaluator.recorded (use K fee B shape observations)⟩

/-- Elect the strengthened source blocks once and continue using recorded
physical moves on exactly these blocks. No later call elects a second
family merely to extract the four executed weights. -/
theorem exists_waveform_recorded_evaluator (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧ ∀ {a : ℕ} (R : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ reserve : ℝ, 0 < reserve ∧ (‖R‖*price)*reserve < cb ∧ 2*((‖R‖*price)*reserve) < db ∧
        ∀ K fee : ℕ → Fin 4 → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
          QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
            (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
          (∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3)) ∧
          WaveformRecordedEvaluator A B g auxiliary R cb db reserve K fee := by
  obtain ⟨price,hprice,universal⟩ := exists_uniform_waveform_recorded_evaluator g auxiliary A hA
  refine ⟨price,hprice,?_⟩
  intro a R cb db hcb hdb
  obtain ⟨reserve,hr,chord,value,use⟩ := universal R hcb hdb
  refine ⟨reserve,hr,chord,value,?_⟩
  intro K fee
  obtain ⟨B,shape,observed⟩ := exists_source_quartic_blocks A K fee
  exact ⟨B,shape,observed,use K fee B shape observed⟩

/-- A future tail for the original unrenormalized installation. Slopes
are the very slopes charged by the waveform theorem, even when unequal
from stage to stage. -/
def WaveformFiniteSourceQuote (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (g : MetricData) (L α firstCap ρ : ℝ) (hρ : 0 < ρ) : Prop :=
  ∀ (initial : ℕ → ℝ) (positive : ∀ r, 0 < initial r), initial 0 ≤ firstCap →
  ∀ (F P : ℕ → M → V) (m : ℕ) (slope : ℕ → ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1) (μ : ℝ),
    0 < μ → μ ≤ 1 → ContMDiff IM IV ∞ (F 0) → (∀ i < m, ContMDiff IM IV ∞ (P i)) →
    (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
    let h := installedQuarticAmplitude A B initial ρ hρ
    let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
    let cap := finiteExitCap A B initial ρ hρ
    BlockEntrance (PhysicalIterationStandard A c s hs B.block g (F m) ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0 cap ρ 0
      (PhysicalIterationState.first h seed.1 seed.2.1) →
    NativeReferenceSecondThird A c s (1/2) (F m) →
    NativeSourcePositiveJets A (F 0) μ h ((B.block 1).grade+4) s →
    (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k, 2 ≤ k → k ≤ (B.block 1).grade+3 →
      (h^(B.block 0).ε)^(k-1) * ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤
        referenceJetStageQuarter m (slope i)) →
    ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧ analytic 0 = initial 0 ∧
      installedQuarticAmplitude A B analytic ρ hρ = h ∧ EndpointReferenceTable A B c s (F m) analytic ρ hρ ∧
      EndpointCorrectionSourceReader A B c s hs g (F m) μ L α h analytic ρ hρ

theorem installed_maps_smooth (F P : ℕ → M → V) (m : ℕ) (s : Scale) (slope : ℕ → ℝ)
    (initial : ContMDiff IM IV ∞ (F 0)) (smooth : ∀ i < m, ContMDiff IM IV ∞ (P i))
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) : ∀ j ≤ m, ContMDiff IM IV ∞ (F j) := by
  intro j
  induction j with
  | zero => exact fun _ ↦ initial
  | succ j ih =>
    intro bound
    have index : j < m := by omega
    rw [step j index]
    exact (ih index.le).add (contMDiff_const_rescale _ (smooth j index) _)

/-- The low source geometry is priced at one half, before any projected
map or applied stage is fixed. Obtain the future source and reference
schedule directly from the physical recurrence and its native quarters. -/
theorem exists_waveform_finite_source_quote (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i z, |A.cutoff i z| ≤ 1)
    (g : MetricData) :
    ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ radius → ∀ B : PhysicalTransferBlocks A,
      (∀ r, (B.block r).grade ≤ (B.block (r+1)).grade) →
      (∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3)) →
      ∃ firstCap : ℝ, 0 < firstCap ∧ WaveformFiniteSourceQuote A B g L α firstCap ρ hρ := by
  obtain ⟨L,α,radius,hL,hα,hrad,h1,book⟩ := exists_prepaid_physicalCorrectionSource A hA g (1/2)
  refine ⟨L,α,radius,hL,hα,hrad,h1,?_⟩
  intro ρ hρ within B increasing observed
  obtain ⟨firstCap,paidFirst,issue⟩ := book ρ hρ within (B.block 0) (B.block 1).grade
  refine ⟨firstCap,paidFirst,?_⟩
  intro initial positive capped F P m slope c s hs μ hμ hμ1 raw smooth step h seed cap start low rawRows quarters
  have capPos (r : ℕ) : 0 < cap r := (finiteExitCap_spec A B c s hs initial positive ρ hρ r).1
  have first : cap 0 ≤ firstCap :=
    ((finiteExitCap_le_uniform A B initial ρ hρ 0).trans (min_le_left _ _)).trans capped
  have policy := physicalInitialAmplitude_spec A B.block cap ρ hρ capPos
  obtain ⟨sourceCap,sourcePos,_,atZero,_,_,sourceClass⟩ :=
    issue cap capPos first B.block rfl rfl increasing observed c s hs F P slope m step raw smooth low
      μ hμ hμ1 rawRows quarters ⟨start.1,start.2.1,start.2.2.1,policy.2.2,start.2.2.2.2⟩
  exact exists_joint_endpoint_source_tail A B c s hs g (F m) (installed_maps_smooth F P m s slope raw smooth step m le_rfl)
    μ L α initial sourceCap positive (fun r ↦ (sourcePos r).1) ρ hρ atZero sourceClass

/-- The remaining producer chooses the mean and individual nonzero modes
for each of the four successive weights at an actually reached state.
Both its correction source and its reference array are already measured
at that very state. -/
def WaveformSourceComponentSolves (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (g : MetricData) (Fstar : M → V) (μ : ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (analytic β : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (L α rowPrice : ℝ) : Prop :=
  let σ := (s : ℝ)*μ
  let cap := finiteExitCap A B analytic ρ hρ
  let «D» := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
  let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β
  ∀ r p, «D».Reached record (PhysicalIterationState.first h hp hsmall) r p → «D».standard r p →
    p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
    PhysicalCorrectionSourceAt A c s B.block g Fstar μ L α ρ r p →
    IncomingReferenceRows A B.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
    ∃ selected, PhysicalQuarticComponentSolves A c s hs B.block g Fstar σ r (β r) p (K r) (fee r) selected

/-- One recorded series carries both types of incoming source rows and
the exact physical displacement of each packet on its actual run. -/
def WaveformExecutedSourceSeries (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (g : MetricData) (Fstar : M → V) (μ : ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (analytic β : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (L α rowPrice : ℝ) : Prop :=
  let σ := (s : ℝ)*μ
  let cap := finiteExitCap A B analytic ρ hρ
  let «D» := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
  ∃ (H : AttainedLocalRun «D» cap ρ (PhysicalIterationState.first h hp hsmall))
    (W : ℕ → Fin 4 → QuarticWeight n M),
    (∀ j, let r := stageIndex H.entry j
      PhysicalCorrectionSourceAt A c s B.block g Fstar μ L α ρ r (H.state j) ∧
      IncomingReferenceRows A B.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r (H.state j) ∧
      PricedQuarticWeights A c s hs B.block g Fstar σ r (β r) (H.state j) (K r) (fee r) (W j)) ∧
    (∀ j, (H.state j).move (H.state (j+1)) =
      (QuarticPacketFamily.ofWeights (W j)).displacement (Real.sqrt (H.state j).amplitude)) ∧
    PrescribedMetricWitness g (fun x ↦ Fstar x + ∑' j, σ •
      (QuarticPacketFamily.ofWeights (W j)).displacement (Real.sqrt (H.state j).amplitude) x)

/-- The schedule, first-amplitude identity and complete source reader are
available before the four finite solves are supplied. The compact row
price here is for the installed reference and is separate from the
one-half absolute budget that was paid before installation. -/
def WaveformSourcePreparation (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (g : MetricData) (Fstar : M → V) (μ : ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (ρ : ℝ) (hρ : 0 < ρ) (L α : ℝ) : Prop :=
  let h := installedQuarticAmplitude A B initial ρ hρ
  let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  ∃ (analytic : ℕ → ℝ) (rowPrice : ℝ), (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
    analytic 0 = initial 0 ∧ installedQuarticAmplitude A B analytic ρ hρ = h ∧ 0 ≤ rowPrice ∧
    EndpointReferenceTable A B c s Fstar analytic ρ hρ ∧
    InstalledReferenceRows A B.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
    EndpointCorrectionSourceReader A B c s hs g Fstar μ L α h analytic ρ hρ ∧
    (WaveformSourceComponentSolves A B g Fstar μ c s hs K fee analytic β ρ hρ h seed.1 seed.2.1 L α rowPrice →
      WaveformExecutedSourceSeries A B g Fstar μ c s hs K fee analytic β ρ hρ h seed.1 seed.2.1 L α rowPrice)

/-- Prepare and close the same installed map using the two measured
outcomes of the waveform installation. The terminal surface is never
substituted into a newly chosen installation record. -/
theorem waveform_source_preparation_of_installation {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {g auxiliary : MetricData} {R : V →L[ℝ] E a} {cb db reserve L α firstCap ρ : ℝ} {hρ : 0 < ρ}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {LW αW : ℝ}
    (useSeries : WaveformRecordedEvaluator A B g auxiliary R (cb/2) (db/2) reserve K fee) (within : ρ ≤ reserve)
    (quoteSource : WaveformFiniteSourceQuote A B g L α firstCap ρ hρ)
    (positive : ∀ r, 0 < initial r) (firstSmall : initial 0 ≤ firstCap)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    (F P : ℕ → M → V) (m : ℕ) (slope : ℕ → ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (raw : ContMDiff IM IV ∞ (F 0))
    (smooth : ∀ i < m, ContMDiff IM IV ∞ (P i))
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i)
    (height : WaveformInstalledHeight auxiliary R F P m s slope μ cb db)
    (entered : WaveformWeightEntrance A B g (F m) μ c s hs initial positive ρ hρ LW αW)
    (low : NativeReferenceSecondThird A c s (1/2) (F m))
    (rawJets : NativeSourcePositiveJets A (F 0) μ (installedQuarticAmplitude A B initial ρ hρ)
      ((B.block 1).grade+4) s)
    (quarters : ∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k, 2 ≤ k → k ≤ (B.block 1).grade+3 →
      ((installedQuarticAmplitude A B initial ρ hρ)^(B.block 0).ε)^(k-1) *
        ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤ referenceJetStageQuarter m (slope i)) :
    WaveformSourcePreparation A B g (F m) μ c s hs K fee initial β positive ρ hρ L α := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let h := installedQuarticAmplitude A B initial ρ hρ
  have seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  have original := (entered.2 initial rfl (fun _ ↦ le_rfl)).2.1
  have endSmooth := installed_maps_smooth F P m s slope raw smooth step m le_rfl
  obtain ⟨analytic,priceTail,sameStart,sameAmplitude,reference,reader⟩ :=
    quoteSource initial positive firstSmall F P m slope c s hs μ hμ hμ1 raw smooth step original low rawJets quarters
  obtain ⟨rowPrice,rowPositive,rows⟩ := exists_measured_installed_reference_rows A B.block c s (F m) endSmooth
    seed.1.le seed.2.1.le
  refine ⟨analytic,rowPrice,priceTail,sameStart,sameAmplitude,rowPositive,reference,rows,reader,?_⟩
  intro component
  let cap := finiteExitCap A B analytic ρ hρ
  let σ := (s : ℝ)*μ
  let «D» := finiteExitSystem A c s hs B.block g (F m) σ β cap ρ
  let start := PhysicalIterationState.first (n := n) (M := M) h seed.1 seed.2.1
  have supply : ReachableQuarticComponentSupply A c s hs B.block g (F m) σ K fee β cap ρ start := by
    apply reachable_weight_supply_of_correction_source reader K fee
    intro cap' «D»' record' r p reached standard entry «near» source
    exact component r p reached standard entry «near» source (reference.before_step rows reached entry)
  have entrance := (entered.2 analytic sameStart (fun r ↦ (priceTail r).2)).2.1
  obtain ⟨_,_,_,_,_,projected⟩ := height
  have paidHeight : Reference.Draft.heightMargins (R ∘ F m) (fun x y ↦ (riemannianEDist IM x y).toReal)
      (cb/2) (db/2) := by
    simpa only [installedPosition,Pi.zero_apply,Pi.smul_apply,smul_zero,Pi.add_apply,add_zero,Function.comp_def] using projected
  have recorded := useSeries ρ hρ within analytic β (fun r ↦ (priceTail r).1) hβ₀ hβ (F m) endSmooth
    c s hs μ hμ hμ1 h seed.1 seed.2.1 entrance paidHeight supply
  obtain ⟨H,W,weights,displacement,witness⟩ := RecordedWeightResult.packetSeries A c s hs B.block g (F m) recorded
  exact ⟨H,W,fun j ↦ ⟨reader.on_run H j,reference.full_on_weight_run rows H j,weights j⟩,displacement,witness⟩

section Waveforms

variable {Ord Res Ax Mode Site Reg Donor Copy Labels Harm Channel Leaves : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy] [Fintype Labels] [Fintype Leaves]
variable {«W» : CriticalEmbedding.E n → Type*}
  [∀ x : CriticalEmbedding.E n, NormedAddCommGroup («W» x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ («W» x)]
  [∀ x : CriticalEmbedding.E n, CompleteSpace («W» x)]

/-- A real waveform installation and its correction sequence at a fixed
first-amplitude policy. The input is the spray, individual physical
directions, exact debit decomposition and compatible material windows.
Both derivative tables and the installed height are generated here. -/
def WaveformSourceInstallationPlan {Donor Copy Leaves Harm Channel : Type*}
    [Fintype Donor] [Fintype Copy] [Fintype Leaves] (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (B : PhysicalTransferBlocks A) (R : V →L[ℝ] E a) (cb db L α : ℝ)
    (K fee : ℕ → Fin 4 → ℝ≥0) (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r) (ρ : ℝ) (hρ : 0 < ρ)
    (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
    (m : ℕ) (rFinal : ℝ) (ratio : ℕ → ℝ) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
  let h := installedQuarticAmplitude A B initial ρ hρ
  let J := (B.block 1).grade+3
  ∃ C : ℝ, 1 ≤ C ∧ ∀ hist : Labels → HistoryPrices, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (strong : Leaves → StrongPositionMaterial n Harm Channel) (anchorFee : Labels → ℝ≥0),
    ∃ price a₀ : ℝ, 0 < price ∧ 0 < a₀ ∧ ∀ a' : ℝ, 0 < a' → a' ≤ a₀ →
    ∀ (hn : 7 ≤ n) (g' : MetricData) (b : M → E (2*n+1)) (δgraph : ℝ)
      (f fRef u : M → E (2*n-1)) (H : Debit) (Cgraph aGraph η : ℝ),
      PhysicalSpraySource hn g g' b δgraph f fRef u H Cgraph aGraph η →
      ∀ (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1),
      RealizedSprayNativeClass A g' H fRef u (initialCriticalGraph hn δgraph u b) (a'*rFinal) h (J+1) s →
      ∀ (F P : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ),
      F 0 = initialCriticalGraph hn δgraph u b → Reference.Draft.heightMargins (R ∘ F 0) distance cb db →
      (∀ i < m, slope i = a'*ratio i) → (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
      (∀ x v w, (∑ i ∈ Finset.range m, «D» i x v w) = H x v w) →
      (∀ i < m, ContMDiff IM IV ∞ (P i)) → (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i)) →
      (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
        AnchoredTerminalObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist anchorFee (B.block 0).grade
          J C δ a' F «D» slope i (A.chart j) (c j) s z ∨
        StrongPositionObservation strong J (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z ∧
        let Z := ((s : ℝ)*slope i) • P i
        ∀ k ≤ (B.block 0).grade,
          ‖iteratedFDeriv ℝ k (nativeStagePairing (F i) Z (A.chart j) (c j) s) z‖ ≤
            (a'*rFinal)^2 * ((h/4)/((m:ℝ)+1)) ∧
          ‖iteratedFDeriv ℝ k ((1/2 : ℝ) • nativeStagePairing Z Z (A.chart j) (c j) s -
            nativeInstallationDebit («D» i) (A.chart j) (c j) s) z‖ ≤ (a'*rFinal)^2 * ((h/4)/((m:ℝ)+1))) →
      FiniteInstallationNativeSteps A F m (fun _ ↦ ⟨1,zero_lt_one⟩) slope (fun _ ↦ price) ∧
      WaveformInstalledHeight auxiliary R F P m s slope (a'*rFinal) cb db ∧
      WaveformSourcePreparation A B g (F m) (a'*rFinal) c s hs K fee initial β positive ρ hρ L α

/-- Select the low comparison constants at the absolute terminal price
one half. Once the block family is chosen, its first block and next grade
determine the admissible initial request. The remaining prices and the
future schedule are issued to the actual installed waveforms. -/
theorem exists_anchored_waveform_source_endpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price L α : ℝ, 0 < price ∧ 0 < L ∧ 0 < α ∧
      ∀ {a : ℕ} (R : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ radius : ℝ, 0 < radius ∧ (‖R‖*price)*radius < cb/2 ∧ 2*((‖R‖*price)*radius) < db/2 ∧
      ∀ K fee : ℕ → Fin 4 → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
          (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        (∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ radius → ∃ firstCap : ℝ, 0 < firstCap ∧
        ∀ (request β : ℕ → ℝ) (requestPos : ∀ r, 0 < request r), (∀ r, 0 ≤ β r) →
          (∀ r, 2*β r ≤ blockExponent r/4096) →
        let initial := weightInitialAllowance request firstCap
        ∀ (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
          (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
          (m : ℕ) (rFinal : ℝ), 0 < rFinal → (∀ l, 0 < (data l).terminalRatio) →
          ∀ ratio : ℕ → ℝ, (∀ i < m, 0 < ratio i) →
            ∃ positive : ∀ r, 0 < initial r, WaveformSourceInstallationPlan
              (Donor := Donor) (Copy := Copy) (Leaves := Leaves) (Harm := Harm) (Channel := Channel)
              g auxiliary A B R cb db L α K fee initial β positive ρ hρ T data S m rFinal ratio := by
  obtain ⟨price,hprice,reserveFor⟩ := exists_waveform_recorded_evaluator g auxiliary A hA
  obtain ⟨L,α,sourceRad,hL,hα,sourcePos,_,sources⟩ := exists_waveform_finite_source_quote A hA g
  obtain ⟨metricCap,metricPos,_,metric,guards⟩ := exists_prepaid_weight_geometry g A
  obtain ⟨LW,αW,weightRad,_,_,weightPos,_,guard⟩ := guards (1/2)
  refine ⟨price,L,α,hprice,hL,hα,?_⟩
  intro a R cb db hcb hdb
  obtain ⟨reserve,hres,chord,value,families⟩ := reserveFor R (half_pos hcb) (half_pos hdb)
  let radius := min reserve (min sourceRad weightRad)
  have radReserve : radius ≤ reserve := min_le_left _ _
  have coeff : 0 ≤ ‖R‖*price := mul_nonneg (norm_nonneg _) hprice.le
  have smaller := mul_le_mul_of_nonneg_left radReserve coeff
  refine ⟨radius,lt_min hres (lt_min sourcePos weightPos),smaller.trans_lt chord,?_,?_⟩
  · linarith only [smaller,value]
  intro K fee
  obtain ⟨B,shape,observed,serve⟩ := families K fee
  have grow (r : ℕ) : (B.block r).grade ≤ (B.block (r+1)).grade := by
    rw [(shape r).1,(shape (r+1)).1]
    exact physicalOutputGrade_mono r
  refine ⟨B,shape,observed,?_⟩
  intro ρ hρ small
  have lowReserve := small.trans radReserve
  have lowSource := small.trans ((min_le_right reserve (min sourceRad weightRad)).trans (min_le_left _ _))
  have lowWeight := small.trans ((min_le_right reserve (min sourceRad weightRad)).trans (min_le_right _ _))
  obtain ⟨sourceCap,hsource,quoteSource⟩ := sources ρ hρ lowSource B grow observed
  let firstCap := min metricCap sourceCap
  have firstPos : 0 < firstCap := lt_min metricPos hsource
  refine ⟨firstCap,firstPos,?_⟩
  intro request β requestPos hβ₀ hβ initial T data S m rFinal hf ht ratio hr
  have positive : ∀ r, 0 < initial r := weightInitialAllowance_pos requestPos firstPos
  have capped (r : ℕ) : initial r ≤ metricCap := (min_le_right _ firstCap).trans (min_le_left _ _)
  have paidFirst : initial 0 ≤ sourceCap := (min_le_right _ firstCap).trans (min_le_right _ _)
  refine ⟨positive,?_⟩
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let h := installedQuarticAmplitude A B initial ρ hρ
  let J := (B.block 1).grade+3
  obtain ⟨C,hC,windows⟩ := exists_anchored_waveform_height_endpoint
    (W := «W») (Donor := Donor) (Copy := Copy) (Harm := Harm) (Channel := Channel) (Leaves := Leaves)
    g auxiliary A metric guard B initial positive capped ρ hρ lowWeight R cb db hcb hdb T data S m hf ht ratio hr
  refine ⟨C,hC,?_⟩
  intro hist
  obtain ⟨δ,hδ,h1,materials⟩ := windows hist
  refine ⟨δ,hδ,h1,?_⟩
  intro strong anchorFee
  obtain ⟨stagePrice,a₀,hsPrice,ha₀,perform⟩ := materials strong anchorFee
  refine ⟨stagePrice,min a₀ (1/rFinal),hsPrice,lt_min ha₀ (one_div_pos.mpr hf),?_⟩
  intro a' ha bound hn g' b δgraph f fRef u H Cgraph aGraph η src c s hs graph F P «D» slope
    start rawHeight prices step split regular debits operations
  have stageGrade : (B.block 0).grade ≤ (B.block 1).grade+1 := by
    have first : (B.block 0).grade ≤ (B.block 1).grade := by simpa only [Nat.zero_add] using grow 0
    exact first.trans (Nat.le_succ _)
  obtain ⟨steps,height,entered,low,quarters⟩ := perform a' ha (bound.trans (min_le_left _ _)) hn g' b δgraph
    f fRef u H Cgraph aGraph η src stageGrade c s hs graph F P «D» slope start rawHeight prices step split regular debits operations
  have μsmall : a'*rFinal ≤ 1 := (le_div_iff₀ hf).mp (bound.trans (min_le_right _ _))
  have raw : ContMDiff IM IV ∞ (F 0) := by rw [start]; exact src.raw.graphSmooth
  have rawJets : NativeSourcePositiveJets A (F 0) (a'*rFinal) h ((B.block 1).grade+4) s := by
    rw [start]
    exact graph.graphJets
  exact ⟨steps,height,waveform_source_preparation_of_installation serve lowReserve quoteSource positive paidFirst
    hβ₀ hβ F P m slope c s hs (a'*rFinal) (mul_pos ha hf) μsmall raw regular step height entered low rawJets quarters⟩

end Waveforms
end CriticalEmbedding.Endpoint
