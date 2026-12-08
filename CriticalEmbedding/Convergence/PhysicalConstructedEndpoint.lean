import CriticalEmbedding.Convergence.PhysicalEndpointEdge
import CriticalEmbedding.Convergence.PhysicalEntryScale

/-!
# The physical endpoint of the constructed finite-block run

The same transfer blocks pay all exit observations through the next grade.
At each attained state the standardized zeroth tensor is the actual divided
original-metric residual in one of the fixed native charts. The velocity
germs and physical increments come from the realized edges of this run.
The endpoint theorem sums this particular physical series; all four
geometric conclusions concern its one pointwise sum.
-/

noncomputable section
open Function Set Filter Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal ENNReal

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local instance (priority := 2100) endpointFormNorm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype ι]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n := n) (M := M)

theorem fixedChartResidual_of_standard_states
    (A : BufferedScalarAtlas ι n M) (B : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (Fstar : M → Y) (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    {μ : ℝ} (hμ : μ ≠ 0) (stage : ℕ → ℕ) (state : ℕ → State)
    (classes : ∀ j, PhysicalIterationStandard A c s hs B g Fstar ((s : ℝ)*μ) (stage j) (state j)) :
    let F := fun j => installedPosition Fstar ((s : ℝ) • (state j).position) μ
    Endpoint.FixedChartResidualBounds g F μ (fun j => (state j).amplitude) := by
  intro F x
  obtain ⟨i,hx,window⟩ := A.native_windows_cover c s x
  let e := A.nativeCharts c s i
  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
  refine ⟨e,G.maximal i,hx,?_⟩
  intro k l
  let v : X := EuclideanSpace.single k 1
  let w : X := EuclideanSpace.single l 1
  refine ⟨‖v‖*‖w‖,Eventually.of_forall fun j => ?_⟩
  let p := state j
  let T := chartTensorField e (physicalDividedResidual g F μ (fun m => (state m).amplitude) j) (e x)
  have current := StandardPhysicalClass.change_units G (B (stage j)) g Fstar p.position s hs hμ
    p.width_pos.le (classes j).1
  have ident : (originalTransferDemand g (F j) μ p.amplitude).val =
      physicalDividedResidual g F μ (fun m => (state m).amplitude) j := by
    funext y
    change p.amplitude⁻¹ • ((μ^2)⁻¹ • originalResidual g (F j) y) =
      ((μ^2)*p.amplitude)⁻¹ • originalResidual g (F j) y
    rw [mul_inv_rev,smul_smul]
  have hT : ‖T‖ ≤ 1 := by
    have ht := current.tensor i (e x) window 0 (Nat.zero_le _)
    change p.width^0*‖iteratedFDeriv ℝ 0 (chartTensorField e (originalTransferDemand g (F j) μ p.amplitude).val) (e x)‖ ≤ 1 at ht
    simpa only [ident,pow_zero,one_mul,norm_iteratedFDeriv_zero] using ht
  change ‖T v w‖ ≤ ‖v‖*‖w‖
  calc
    _ ≤ ‖T v‖*‖w‖ := (T v).le_opNorm w
    _ ≤ (‖T‖*‖v‖)*‖w‖ := mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hT) (norm_nonneg _)

/-- The attained maps, stage changes, raw operations, small displacement,
and the smooth isometric embedding given by summing those very operations. -/
def ConstructedPhysicalEndpoint (A : BufferedScalarAtlas ι n M) (B : ℕ → TransferBlock)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y) (c : ι → X) (s : {r : ℝ // 0 < r})
    (hs : (s : ℝ) ≤ 1) (μ : ℝ) (β threshold : ℕ → ℝ) (ρ : ℝ) (start : State) : Prop :=
  ∃ (entry : ℕ → ℕ) (state : ℕ → State), entry 0 = 0 ∧ StrictMono entry ∧ state 0 = start ∧
    (∀ j, PhysicalFiniteStep A c s hs B g Fstar ((s : ℝ)*μ) β threshold ρ
      (stageIndex entry j) (state j) (state (j+1))) ∧
    (∀ j, ‖(state j).low A c s‖ < ρ/4) ∧
    let F := fun x => installedPosition Fstar start.position ((s : ℝ)*μ) x +
      ∑' j, ((s : ℝ)*μ) • PhysicalIterationState.move (state j) (state (j+1)) x
    ContMDiff IM IY ∞ F ∧ Topology.IsEmbedding F ∧ (∀ x : M, Function.Injective (mfderiv IM IY F x)) ∧
      inducedMetric (I := IM) F = fun x => (g.inner x).toLinearMap₁₂

/-- All operational data remaining after fixing a first entrance: a
single finite correction of an admissible state using the atlas and blocks
already chosen. The incoming normalized error and finite exit return
refer to the same installed reference and the same pair. -/
def OnePhysicalCorrection (A : BufferedScalarAtlas ι n M) (B : ℕ → TransferBlock)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y) (c : ι → X) (s : {r : ℝ // 0 < r})
    (hs : (s : ℝ) ≤ 1) (μ : ℝ) (β analytic : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∀ r (p : State), PhysicalIterationStandard A c s hs B g Fstar ((s : ℝ)*μ) r p →
    p.amplitude ≤ analytic r → ‖p.low A c s‖ < ρ →
    ∃ U : M → Y, ContMDiff IM IY ∞ U ∧
      (∀ x, ‖U x‖ ≤ (B r).velocityPrice * p.amplitude ^ (2/5 : ℝ)) ∧
      ∀ i, ∀ z ∈ A.observationSet c s i, ExitCorrectionAt (TransferAtlas.ofBufferedScalarAtlas A c s hs)
        (B r) (B (r+1)).grade g Fstar p.position U ((s : ℝ)*μ) p.amplitude p.width
        (p.amplitude ^ (blockExponent r+2*β r)) (A.nativeCharts c s i) z

/-- Fixed-block endpoint. Its atlas price precedes the installation, the
radius, and the block selection. The chosen family only needs its actual
next-grade observation prices. The initial entry and the finite producer
then determine a series with all four geometric conclusions. -/
def PhysicalEndpointAtPrice (A : BufferedScalarAtlas ι n M) (g auxiliary : Reference.Draft.Metric n M)
    (price : ℝ) : Prop :=
  ∀ (B : ℕ → TransferBlock) (grades : ∀ r, (B r).grade = Checks.outputGrade (blockExponent r))
    (heps : ∀ r, (B r).ε = blockExponent r/2048)
    (β analytic : ℕ → ℝ) (ha : ∀ r, 0 < analytic r) (hβ0 : ∀ r, 0 ≤ β r)
    (hβ : ∀ r, 2*β r ≤ blockExponent r/4096) (ρ : ℝ) (hρ : 0 < ρ)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    (observe : ∀ r i z, z ∈ A.observationSet c s i → ExitObservation
      (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B r) (B (r+1)).grade (A.nativeCharts c s i) z)
    (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (Fstar : M → Y) (hstar : ContMDiff IM IY ∞ Fstar),
    let threshold := physicalUniformThreshold A B analytic ρ hρ
    ∀ (start : State),
      BlockEntrance (PhysicalIterationStandard A c s hs B g Fstar ((s : ℝ)*μ))
        PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0 threshold ρ 0 start →
      start.low A c s = 0 → OnePhysicalCorrection A B g Fstar c s hs μ β analytic ρ →
      ∀ {a : ℕ} (project : Y →L[ℝ] E a) {cb db : ℝ},
      letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
      Reference.Draft.heightMargins (fun x => project (installedPosition Fstar start.position ((s : ℝ)*μ) x))
        (fun x y => (riemannianEDist IM x y).toReal) cb db →
      ‖project‖*(price*(ρ/4)) < cb → 2*(‖project‖*(price*(ρ/4))) < db →
      ConstructedPhysicalEndpoint A B g Fstar c s hs μ β threshold ρ start

theorem exists_fixedBlock_constructed_endpoint [CompactSpace M] [T2Space M]
    (A : BufferedScalarAtlas ι n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    ∃ price : ℝ, 0 < price ∧ PhysicalEndpointAtPrice A g auxiliary price := by
  classical
  obtain ⟨O,P,price,hprice,operator,localPrices⟩ :=
    Endpoint.exists_moving_velocity_chart_price auxiliary A (criticalDim n)
  refine ⟨price,hprice,?_⟩
  intro B grades heps β analytic ha hβ0 hβ ρ hρ c s hs observe μ hμ hμ1 Fstar hstar threshold
    start initial zero produce a project cb db
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height chord separation
  let σ := (s : ℝ)*μ
  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let C := fun r : ℕ => ((B r).velocityPrice : ℝ)
  have hC : ∀ r, 0 ≤ C r := fun r => (B r).velocityPrice.property
  let raw := PhysicalFiniteStep A c s hs B g Fstar σ β threshold ρ
  let standard := PhysicalIterationStandard A c s hs B g Fstar σ
  let low := PhysicalIterationState.low A c s
  have cont := physicalContinuation_at_uniform_threshold A hA B analytic β ρ hρ grades heps hβ0 hβ
    c s hs g Fstar hstar σ (mul_pos s.property hμ).ne' observe produce
  have positive r : 0 < threshold r := (physicalUniformThreshold_spec A B analytic ρ hρ ha r).1
  obtain ⟨entry,state,hzero,hstrict,hstart,entrances,legal,classes,next,_,near,_,_⟩ :=
    exists_scheduled_history_of_local_corrections raw standard PhysicalIterationState.amplitude low C threshold
      (physicalIterationResidual A c s hs B g Fstar σ) (physicalIterationPlacement A c s hs B) 0
      hρ hC positive (fun r x hx ht => physicalUniformThreshold_movement A B analytic ρ hρ ha r hx ht)
      start initial.1 start.positive start.small initial.2.2.2.1 zero cont.advance cont.higher cont.upgrade
  let stage := stageIndex entry
  let h := fun j => (state j).amplitude
  let pos := fun j => (s : ℝ) • (state j).position
  let vel := fun j => (s : ℝ) • PhysicalIterationState.move (state j) (state (j+1))
  let F := fun j => installedPosition Fstar (pos j) μ
  let U := fun j => μ • vel j
  let t := fun j => C (stage j)*h j^(1/3 : ℝ)
  have edge (j : ℕ) : Endpoint.LocalPhysicalPairEdge A (B (stage j)) g Fstar (pos j) (pos (j+1))
      (vel j) (stage j) c s hs μ (h j) (C (stage j)) (β (stage j)) :=
    PhysicalFiniteStep.localPhysicalPairEdge (legal j) hμ.ne' grades (heps _) (hβ0 _) (hβ _)
  have hstep (j : ℕ) (x : M) : F (j+1) x = F j x + U j x :=
    congrFun (installedPosition_step Fstar pos vel μ (fun i => (edge i).update) j) x
  have hF0 : F 0 = installedPosition Fstar start.position σ := by
    change installedPosition Fstar ((s : ℝ) • (state 0).position) μ = _
    rw [hstart,installedPosition_change_units]
  have hF0reg : ContMDiff IM IY ∞ (F 0) := by
    rw [hF0]
    exact hstar.add ((show ContDiff ℝ ∞ (fun v : Y => σ • v) from contDiff_id.const_smul _).contMDiff.comp start.smooth)
  have hpos (j : ℕ) : 0 < h j := (state j).positive
  have hsmall (j : ℕ) : h j ≤ 1 := (state j).small.le
  have germs (j : ℕ) (x : M) : Endpoint.MovingVelocityGerm A.chart A.observationBody
      (U j) s μ (stage j) (h j) (C (stage j)) (β (stage j)) x := (edge j).germs x
  have jets := Endpoint.chart_jets_of_moving_velocity A.chart A.smoothChart A.observationBody
    (fun i => (A.compact_observationBody i).isClosed) A.observationBody_subset_source U s μ hμ.le
    entry hstrict hzero h C β hpos hsmall hC hβ0 hβ germs
  have movement (r : ℕ) : h (entry r) ≤ movementThreshold (C r) ρ hρ r :=
    (entrances r).2.2.2.1.trans (physicalUniformThreshold_spec A B analytic ρ hρ ha r).2.2.2
  obtain ⟨ht,blocks,hsum,total⟩ := scheduled_movement_budget entry hstrict hzero h C
    (hpos 0) (state 0).small next hC ρ hρ movement
  have fees := Endpoint.ambient_budgets_of_physical_chart_weights auxiliary hprice.le operator
    (show 0 ≤ ρ/4 by positivity) (le_refl (price*(ρ/4))) s.property.le hs hμ.le hμ1 t ht hsum total U
    (localPrices U s μ hμ.le stage h C β hpos hsmall hC germs)
  have residual : Endpoint.FixedChartResidualBounds g F μ h :=
    fixedChartResidual_of_standard_states A B g Fstar c s hs hμ.ne' stage state classes
  have limit := Endpoint.physicalSeries_embedding_of_derivative_budgets g auxiliary F U hstep hF0reg
    t (movementQuota ρ) (fun r => Finset.Ico (entry r) (entry (r+1)))
    blockExponent blockExponent_zero blockExponent_succ ht (hasSum_movementQuota ρ).summable
    (Endpoint.scheduled_block_cover entry hstrict hzero) blocks jets μ hμ h (hpos 0) (state 0).small next
    (original_basis_bounds_of_fixed_chart g F μ hμ h hpos residual) project _ _ fees.valueNonneg
    fees.derivativeSummable fees.valueSummable
    (mul_le_mul_of_nonneg_left fees.derivativeBudget (norm_nonneg project))
    (mul_le_mul_of_nonneg_left fees.valueBudget (norm_nonneg project)) fees.valueStep
    (by simpa only [hF0] using height) chord separation fees.derivativeStep
  refine ⟨entry,state,hzero,hstrict,hstart,legal,fun j => ?_,?_⟩
  · have hj : dist (0 : A.JetSpace c s 0 3 Y) ((state j).low A c s) < ρ / 4 := near j
    exact (dist_zero_left ((state j).low A c s)) ▸ hj
  · have same : (fun x ↦ F 0 x + ∑' j, U j x) =
        (fun x ↦ installedPosition Fstar start.position σ x +
          ∑' j, σ • PhysicalIterationState.move (state j) (state (j+1)) x) := by
      funext x
      have term : (fun j : ℕ ↦ U j x) =
          (fun j : ℕ ↦ σ • PhysicalIterationState.move (state j) (state (j+1)) x) := by
        funext j
        change μ • ((s : ℝ) • PhysicalIterationState.move (state j) (state (j+1)) x) =
          ((s : ℝ)*μ) • PhysicalIterationState.move (state j) (state (j+1)) x
        rw [smul_smul, mul_comm μ (s : ℝ)]
      exact congrArg₂ (fun y w : Y ↦ y + w) (congrFun hF0 x)
        (congrArg (fun seq : ℕ → Y ↦ ∑' j, seq j) term)
    change Endpoint.PrescribedMetricWitness g (fun x ↦ F 0 x + ∑' j, U j x) at limit
    exact (congrArg (Endpoint.PrescribedMetricWitness g) same).mp limit

/-- For source classes that elect all block prices together, choose the
actual family once with next-grade observation prices. This uses the
same fixed-family endpoint as an installation that elects its later
blocks after seeing its first reference. -/
theorem exists_pricedFamily_constructed_endpoint [CompactSpace M] [T2Space M]
    (A : BufferedScalarAtlas ι n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    ∃ price : ℝ, 0 < price ∧ PhysicalEndpointAtPrice A g auxiliary price ∧
      ∀ comparison velocity : ℕ → ℝ≥0, ∃ B : ℕ → TransferBlock,
        (∀ r, (B r).grade = Checks.outputGrade (blockExponent r) ∧
          (B r).ε = blockExponent r/2048 ∧ (B r).comparisonPrice = comparison r ∧
          (B r).velocityPrice = velocity r) ∧
        ∀ (c : ι → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1),
          ∀ r i z, z ∈ A.observationSet c s i → ExitObservation
            (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B r) (B (r+1)).grade (A.nativeCharts c s i) z := by
  obtain ⟨price,hprice,assembly⟩ := exists_fixedBlock_constructed_endpoint A hA g auxiliary
  exact ⟨price,hprice,assembly,exists_physicalBlockFamily A⟩

/-- Use an attained first entrance whose reference is the zero-displacement
position. This form permits all later coefficients and blocks to have been
selected from the terminal installation, with the original first entry kept. -/
theorem PhysicalEndpointAtPrice.of_firstEntrance
    {A : BufferedScalarAtlas ι n M} {g auxiliary : Reference.Draft.Metric n M} {price : ℝ}
    (assemble : PhysicalEndpointAtPrice A g auxiliary price)
    (B : ℕ → TransferBlock) (grades : ∀ r, (B r).grade = Checks.outputGrade (blockExponent r))
    (heps : ∀ r, (B r).ε = blockExponent r/2048)
    (β analytic : ℕ → ℝ) (ha : ∀ r, 0 < analytic r) (hβ0 : ∀ r, 0 ≤ β r)
    (hβ : ∀ r, 2*β r ≤ blockExponent r/4096) (ρ : ℝ) (hρ : 0 < ρ)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    (observe : ∀ r i z, z ∈ A.observationSet c s i → ExitObservation
      (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B r) (B (r+1)).grade (A.nativeCharts c s i) z)
    (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (Fstar : M → Y) (hstar : ContMDiff IM IY ∞ Fstar)
    (h : ℝ) (hp : 0 < h) (h1 : h < 1)
    (entrance : BlockEntrance (PhysicalIterationStandard A c s hs B g Fstar ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
      (physicalUniformThreshold A B analytic ρ hρ) ρ 0 (PhysicalIterationState.first h hp h1))
    (produce : OnePhysicalCorrection A B g Fstar c s hs μ β analytic ρ)
    {a : ℕ} (project : Y →L[ℝ] E a) {cb db : ℝ}
    (chord : ‖project‖*(price*(ρ/4)) < cb) (separation : 2*(‖project‖*(price*(ρ/4))) < db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    Reference.Draft.heightMargins (fun x => project (Fstar x)) (fun x y => (riemannianEDist IM x y).toReal) cb db →
    ConstructedPhysicalEndpoint A B g Fstar c s hs μ β (physicalUniformThreshold A B analytic ρ hρ) ρ
      (PhysicalIterationState.first h hp h1) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height
  apply assemble B grades heps β analytic ha hβ0 hβ ρ hρ c s hs observe μ hμ hμ1 Fstar hstar
    (PhysicalIterationState.first h hp h1) entrance (PhysicalIterationState.first_low A c s h hp h1) produce project
    (cb := cb) (db := db) _ chord separation
  simpa only [PhysicalIterationState.first,installedPosition,smul_zero,add_zero] using height

/-- Choose the initial amplitude and debit tolerance before the installation.
The error in the true terminal prescribed metric yields a common material
scale. On that same reference and scale the finite one-step solution and
the reserved reference height yield the constructed endpoint, with no
additional series, jet-table or chart-transfer premise. -/
theorem PhysicalEndpointAtPrice.of_originalInstallation
    {A : BufferedScalarAtlas ι n M} {g auxiliary : Reference.Draft.Metric n M} {price : ℝ}
    (assemble : PhysicalEndpointAtPrice A g auxiliary price)
    (B : ℕ → TransferBlock) (grades : ∀ r, (B r).grade = Checks.outputGrade (blockExponent r))
    (heps : ∀ r, (B r).ε = blockExponent r/2048)
    (observe : ∀ (c : ι → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1),
      ∀ r i z, z ∈ A.observationSet c s i → ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs)
        (B r) (B (r+1)).grade (A.nativeCharts c s i) z)
    (β analytic : ℕ → ℝ) (ha : ∀ r, 0 < analytic r) (hβ0 : ∀ r, 0 ≤ β r)
    (hβ : ∀ r, 2*β r ≤ blockExponent r/4096) (ρ : ℝ) (hρ : 0 < ρ) :
    let h := physicalInitialAmplitude A B analytic ρ hρ
    let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
    let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (by norm_num)
    ∃ η : ℝ, 0 < η ∧ ∀ (F : ℕ → M → Y) (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
      (slope : ℕ → ℝ) (m J : ℕ) (μ : ℝ), (B 0).grade ≤ J → ContMDiff IM IY ∞ (F m) →
      0 < μ → μ ≤ 1 → (∀ i < m, 0 < slope i) →
      (∀ x p, |(originalResidual g (F 0) x p p - ∑ i ∈ Finset.range m, debit i x p p)/μ^2| ≤
        η*g.inner x p p) →
      (∀ i < m, ∀ x p, |ActualMetricHistory.stageError F debit slope i x p p| ≤
        initialStageTolerance μ slope m η i*g.inner x p p) →
      ∀ cap : ℝ, 0 < cap → ∃ (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
        ∀ c : ι → X, OnePhysicalCorrection A B g (F m) c s hs μ β analytic ρ →
        ∀ {a : ℕ} (project : Y →L[ℝ] E a) {cb db : ℝ},
        letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
        Reference.Draft.heightMargins (fun x => project (F m x)) (fun x y => (riemannianEDist IM x y).toReal) cb db →
        ‖project‖*(price*(ρ/4)) < cb → 2*(‖project‖*(price*(ρ/4))) < db →
        ConstructedPhysicalEndpoint A B g (F m) c s hs μ β (physicalUniformThreshold A B analytic ρ hρ) ρ
          (PhysicalIterationState.first h hp hsmall) := by
  intro h hp hsmall
  obtain ⟨η,hη,realize⟩ := exists_uniform_installed_physicalEntry A B g analytic ρ hρ ha
  refine ⟨η,hη,?_⟩
  intro F debit slope m J μ grade smooth hμ hμ1 hslope source errors cap hcap
  obtain ⟨s,scap,hs,initial⟩ := (realize F debit slope m J μ grade smooth hμ hμ1 hslope source errors).2 cap hcap
  refine ⟨s,scap,hs,?_⟩
  intro c produce a project cb db
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height chord separation
  exact assemble.of_firstEntrance B grades heps β analytic ha hβ0 hβ ρ hρ c s hs (observe c s hs)
    μ hμ hμ1 (F m) smooth h hp hsmall (initial c).entrance produce project chord separation height

end CriticalEmbedding.Convergence
end
