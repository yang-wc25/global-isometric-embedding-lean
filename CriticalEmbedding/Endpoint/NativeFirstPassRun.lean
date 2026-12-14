import CriticalEmbedding.Feedback.FirstExitSchedule
import CriticalEmbedding.Feedback.RecordedPacketContinuation
import CriticalEmbedding.Endpoint.MixedStageFeedbackEndpoint
import CriticalEmbedding.Endpoint.NativeFirstGridBudget

/-!
# A prescribed first exit on the installed physical series

Use the given physical edge and its measured successor to leave the first block.
Only positive blocks require another packet. Keep the actual displacement
and both exit measurements in the schedule whose series realizes the metric.
-/

noncomputable section

open Set Manifold Bundle Filter Topology GlobalEmbedding.Offline
open scoped BigOperators ContDiff NNReal ENNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1

universe u v

/-- Restrict the record itself at block zero. Even a finite recorded path
used outside the scheduler has to leave zero by the prescribed edge. -/
def prescribedFirstEdge {S : Type*} (record : ℕ → S → S → Prop) (start first : S)
    (r : ℕ) (p q : S) : Prop :=
  (0 < r → record r p q) ∧ (r = 0 → p = start ∧ q = first)

theorem LocalCorrectionSystem.Reached.original_records
    {S L : Type*} [PseudoMetricSpace L] {«D» : LocalCorrectionSystem S L}
    {record : ℕ → S → S → Prop} {start first p : S} {r : ℕ}
    (path : «D».Reached (prescribedFirstEdge record start first) start r p) :
    record 0 start first → «D».Reached record start r p := by
  intro firstLog
  have keep (j : ℕ) (x y : S) (saved : prescribedFirstEdge record start first j x y) :
      record j x y := by
    by_cases zero : j = 0
    · obtain ⟨hx, hy⟩ := saved.2 zero
      rw [zero, hx, hy]
      exact firstLog
    · exact saved.1 (Nat.pos_of_ne_zero zero)
  induction path with
  | initial => exact .initial
  | step _ raw saved ih => exact .step ih raw (keep _ _ _ saved)
  | exit _ raw saved residual placement ih => exact .exit ih raw (keep _ _ _ saved) residual placement

/-- The first exit fixes the later amplitude ceiling. A return to the
current block and a passage to the next one both decrease the amplitude. -/
theorem LocalCorrectionSystem.Reached.le_first_successor
    {S L : Type*} [PseudoMetricSpace L] {«D» : LocalCorrectionSystem S L}
    {record : ℕ → S → S → Prop} {start first p : S} {r : ℕ}
    (path : «D».Reached (prescribedFirstEdge record start first) start r p)
    (decrease : ∀ j x y, «D».raw j x y → «D».amplitude y ≤ «D».amplitude x) :
    0 < r → «D».amplitude p ≤ «D».amplitude first := by
  induction path with
  | initial => exact fun h ↦ (Nat.lt_irrefl _ h).elim
  | step _ raw _ ih => exact fun pos ↦ (decrease _ _ _ raw).trans (ih pos)
  | @exit j x y prior raw saved residual placement ih =>
    intro _
    by_cases zero : j = 0
    · exact le_of_eq (congrArg «D».amplitude (saved.2 zero).2)
    · exact (decrease _ _ _ raw).trans (ih (Nat.pos_of_ne_zero zero))

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {«ι» : Type v} [Fintype «ι»]

local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "MetricData" => Reference.Draft.Metric n M
local notation "State" => PhysicalIterationState (n := n) (M := M)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- Replay the very same recorded prefix under a larger entry cap.
The two tests for an exit read the unchanged successor and are reused
as given. No assertion about the first passing time is transported. -/
theorem LocalCorrectionSystem.Reached.lift_physical_cap
    {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X} {s : {a : ℝ // 0 < a}} {hs : (s : ℝ) ≤ 1}
    {b : ℕ → TransferBlock} {g : MetricData} {Fstar : M → V} {σ ρ : ℝ}
    {β cap upper : ℕ → ℝ} {record : ℕ → State → State → Prop} {start p : State} {r : ℕ}
    (path : (finiteExitSystem A c s hs b g Fstar σ β cap ρ).Reached record start r p)
    (larger : ∀ j, cap j ≤ upper j) :
    (finiteExitSystem A c s hs b g Fstar σ β upper ρ).Reached record start r p := by
  have liftStep (j : ℕ) (x y : State) (edge : PhysicalFiniteStep A c s hs b g Fstar σ β cap ρ j x y) :
      PhysicalFiniteStep A c s hs b g Fstar σ β upper ρ j x y :=
    ⟨edge.input, edge.entry.trans (larger j), edge.low, edge.amplitude,
      edge.exponent, edge.value, edge.correction⟩
  induction path with
  | initial => exact .initial
  | step _ raw saved ih => exact .step ih (liftStep _ _ _ raw) saved
  | exit _ raw saved residual placement ih =>
    exact .exit ih (liftStep _ _ _ raw) saved residual placement

/-- Use the recorded relation of the finite producer. The first physical
edge and its actual successor are supplied once, independently of the
record used at subsequent positive blocks. -/
private theorem native_first_recorded_schedule
    (A : BufferedScalarAtlas «ι» n M) (cut : ∀ i z, |A.cutoff i z| ≤ 1)
    (B : PhysicalTransferBlocks A)
    (grades : ∀ r, (B.block r).grade = Convergence.Checks.outputGrade (blockExponent r))
    (exps : ∀ r, (B.block r).ε = blockExponent r / 2048)
    (c : «ι» → X) (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1)
    (observe : ∀ r i z, z ∈ A.observationSet c s i → ExitObservation
      (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B.block r) (B.block (r+1)).grade
      (A.nativeCharts c s i) z)
    (g : MetricData) (Fstar : M → V) (smooth : ContMDiff IM IV ∞ Fstar)
    (σ : ℝ) (hσ : σ ≠ 0)
    (analytic β : ℕ → ℝ) (hα : ∀ r, 0 < analytic r) (hβ₀ : ∀ r, 0 ≤ β r)
    (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ℝ) (hp : 0 < h) (hs1 : h < 1) (first : State) (record : ℕ → State → State → Prop) :
    let cap := finiteExitCap A B analytic ρ hρ
    let start := PhysicalIterationState.first (n:=n) (M:=M) h hp hs1
    let «D» := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
    «D».raw 0 start first →
    «D».residual 0 first ≤ 1 → «D».placement 0 first ≤ 1 → h^(65/32 : ℝ) ≤ cap 1 →
    (∀ r, 0 < r → ∀ p, «D».Reached (prescribedFirstEdge record start first) start r p →
      «D».standard r p → p.amplitude ≤ h^(65/32 : ℝ) → p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
      (∃ q, «D».raw r p q ∧ record r p q)) →
    ∃ H : AttainedLocalRun «D» cap ρ start, H.entry 1 = 1 ∧ H.state 1 = first ∧
      ∀ j, prescribedFirstEdge record start first (stageIndex H.entry j) (H.state j) (H.state (j+1)) := by
  intro cap start «D» head residual placement nextCap later
  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let α := physicalUniformThreshold A B.block analytic ρ hρ
  let saved := prescribedFirstEdge record start first
  let W := «D».withRecordedSteps saved start
  have small := finiteExitCap_spec A B c s hs analytic hα ρ hρ
  have positive (r : ℕ) : 0 < B.analyticCap c s hs α r :=
    lt_min (physicalUniformThreshold_spec A B.block analytic ρ hρ hα r).1
      (unsmoothedTransferThreshold_spec G _).1
  have higher (r : ℕ) : (B.block r).grade ≤ (B.block (r+1)).grade := by
    rw [grades r, grades (r+1)]
    exact physicalOutputGrade_mono r
  have firstOp : PhysicalFiniteStep A c s hs B.block g Fstar σ β cap ρ 0 start first := head
  have zero : W.position start = W.reference := PhysicalIterationState.first_low A c s h hp hs1
  have initial : BlockEntrance W.standard W.amplitude W.position W.reference cap ρ 0 start :=
    ⟨⟨firstOp.input, LocalCorrectionSystem.Reached.initial⟩, hp, hs1, firstOp.entry,
      by rw [zero]; simp⟩
  have pass : passesNextGrade (W.residual 0) (W.placement 0) W.amplitude (cap 1) first := by
    refine ⟨residual, placement, ?_⟩
    change first.amplitude ≤ cap 1
    rw [firstOp.amplitude]
    exact nextCap
  have decreases (r : ℕ) (x y : State) (raw : «D».raw r x y) : «D».amplitude y ≤ «D».amplitude x := by
    have edge : PhysicalFiniteStep A c s hs B.block g Fstar σ β cap ρ r x y := raw
    change y.amplitude ≤ x.amplitude
    rw [edge.amplitude]
    calc
      _ ≤ x.amplitude ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge x.positive x.small.le (by norm_num)
      _ = x.amplitude := Real.rpow_one _
  let paid := PricedBlockStep W.raw W.standard W.amplitude W.position W.cost
  have pay (r : ℕ) (p q : State) (std : W.standard r p)
      (raw : PhysicalFiniteStep A c s hs B.block g Fstar σ β cap ρ r p q)
      (log : saved r p q) : paid r p q := by
    obtain ⟨_, _, next, amount, cost⟩ :=
      raw.priced smooth hσ grades (exps r) (hβ₀ r) (hβ r) (small r).2.2.1 (observe r)
    exact ⟨⟨raw, log⟩, std, ⟨next, LocalCorrectionSystem.Reached.step std.2 raw log⟩, amount, cost⟩
  have firstPaid : paid 0 start first :=
    pay 0 start first initial.1 firstOp ⟨fun p ↦ (Nat.lt_irrefl _ p).elim, fun _ ↦ ⟨rfl,rfl⟩⟩
  have step (r : ℕ) (pos : 0 < r) (p : State) (std : W.standard r p)
      (_ : 0 < W.amplitude p) (_ : W.amplitude p < 1) (fits : W.amplitude p ≤ cap r)
      (lowNorm : dist W.reference (W.position p) < ρ) : ∃ q, paid r p q := by
    change dist 0 (p.low A c s) < ρ at lowNorm
    have low : ‖p.low A c s‖ < ρ := (dist_zero_left (p.low A c s)) ▸ lowNorm
    have bound : p.amplitude ≤ first.amplitude :=
      LocalCorrectionSystem.Reached.le_first_successor («D»:=«D») (record:=record) (start:=start)
        (first:=first) (r:=r) (p:=p) std.2 decreases pos
    rw [firstOp.amplitude] at bound
    obtain ⟨q, raw, log⟩ := later r pos p std.2 std.1 bound fits low
    exact ⟨q, pay r p q std raw ⟨fun _ ↦ log, fun eq ↦ (Nat.ne_of_gt pos eq).elim⟩⟩
  let test := fun r ↦ passesNextGrade (W.residual r) (W.placement r) W.amplitude (cap (r+1))
  have high (r : ℕ) (_ : 0 < r) (p : State)
      (entered : BlockEntrance W.standard W.amplitude W.position W.reference cap ρ r p) :
      ∃ Cs Cn δ κ : ℝ, 0 < δ ∧ 0 < κ ∧
        ∀ {k y z}, Convergence.Checks.Continuing (paid r) (test r) p k y → paid r y z →
          W.residual r z ≤ Cs * W.amplitude y ^ (1/64:ℝ) ∧
          W.placement r z ≤ Cs * W.amplitude y ^ δ + Cn * W.amplitude y ^ κ := by
    have full : 10000 ≤ blockExponent r * ((B.block r).grade : ℝ) := by
      rw [grades r]
      exact physicalOutputGrade_price r
    exact physicalExitMeasurements_higher G (B.block r) (A.observationSet c s)
      (fun i ↦ (G.regular i).2.1) (fun i ↦ (G.regular i).2.2)
      (TransferAtlas.ofBufferedScalarAtlas_cutoff_le_one A cut c s hs)
      r (B.block (r+1)).grade (higher r) (exps r) full g Fstar smooth hσ (hβ₀ r) (hβ r) hρ.le
      PhysicalIterationState.position PhysicalIterationState.move PhysicalIterationState.amplitude
      PhysicalIterationState.width (paid r) (test r) p p.smooth p.positive p.small
      (entered.2.2.2.1.trans (small r).2.2.2) p.nonnegativeExponent entered.1.1.2 rfl
      (fun _ _ op ↦
        (show PhysicalFiniteStep A c s hs B.block g Fstar σ β cap ρ r _ _ from op.1.1).exitOperation
          hρ.le (observe r))
  have upgrade (r : ℕ) (p q : State) (op : paid r p q) (tensor : W.residual r q ≤ 1)
      (place : W.placement r q ≤ 1) : W.standard (r+1) q := by
    have edge : PhysicalFiniteStep A c s hs B.block g Fstar σ β cap ρ r p q := op.1.1
    refine ⟨⟨standardPhysicalClass_of_cutoff_measurements G (B.block (r+1)) g Fstar q.position
      smooth q.smooth σ q.amplitude q.width q.positive tensor place, ?_⟩,
      LocalCorrectionSystem.Reached.exit op.2.1.2 edge op.1.2 tensor place⟩
    rw [edge.exponent]
    exact previousExponentBound (Or.inr rfl) (hβ r)
  obtain ⟨H, entry, state⟩ := exists_attained_after_first W (B.analyticCap c s hs α)
    (B.loss c s hs) positive ρ hρ start first initial zero firstPaid pass step high upgrade
  exact ⟨H.forgetStepRecords, entry, state, fun j ↦ (H.edge j).2⟩

/-- Read the actual displacement and its cost from the same packet. The
first physical edge pays the first entry itself. Every later request is for a
reached state at its own amplitude, width and budget. -/
theorem native_first_pass_schedule
    (A : BufferedScalarAtlas «ι» n M) (cut : ∀ i z, |A.cutoff i z| ≤ 1)
    (B : PhysicalTransferBlocks A)
    (grades : ∀ r, (B.block r).grade = Convergence.Checks.outputGrade (blockExponent r))
    (exps : ∀ r, (B.block r).ε = blockExponent r / 2048)
    (c : «ι» → X) (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1)
    (observe : ∀ r i z, z ∈ A.observationSet c s i → ExitObservation
      (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B.block r) (B.block (r+1)).grade
      (A.nativeCharts c s i) z)
    (g : MetricData) (Fstar : M → V) (smooth : ContMDiff IM IV ∞ Fstar)
    (σ : ℝ) (hσ : σ ≠ 0)
    (analytic β : ℕ → ℝ) (hα : ∀ r, 0 < analytic r) (hβ₀ : ∀ r, 0 ≤ β r)
    (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ℝ) (hp : 0 < h) (hs1 : h < 1) (first : State) :
    let cap := finiteExitCap A B analytic ρ hρ
    let start := PhysicalIterationState.first (n:=n) (M:=M) h hp hs1
    let «D» := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
    let record := ExecutedPacketFamily A c s hs B.block g Fstar σ β
    «D».raw 0 start first →
    «D».residual 0 first ≤ 1 → «D».placement 0 first ≤ 1 → h^(65/32 : ℝ) ≤ cap 1 →
    (∀ r, 0 < r → ∀ p, «D».Reached (prescribedFirstEdge record start first) start r p →
      «D».standard r p → p.amplitude ≤ h^(65/32 : ℝ) → p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
      PhysicalQuarticPacketSolve A c s hs B.block g Fstar σ r (β r) p) →
    ∃ H : AttainedLocalRun «D» cap ρ start, H.entry 1 = 1 ∧ H.state 1 = first ∧
      ∀ j, prescribedFirstEdge record start first (stageIndex H.entry j) (H.state j) (H.state (j+1)) := by
  intro cap start «D» record head residual placement nextCap later
  apply native_first_recorded_schedule A cut B grades exps c s hs observe g Fstar smooth σ hσ
    analytic β hα hβ₀ hβ ρ hρ h hp hs1 first record head residual placement nextCap
  intro r pos p path std bound fits lowNorm
  obtain ⟨Q, fees⟩ := later r pos p path std bound fits lowNorm
  have higher : (B.block r).grade ≤ (B.block (r+1)).grade := by
    rw [grades r, grades (r+1)]
    exact physicalOutputGrade_mono r
  obtain ⟨q, raw, move⟩ := exists_step_of_priced_packet A c s hs B.block g Fstar σ smooth hσ
    β cap ρ r p (hβ₀ r) (hβ r) higher std fits lowNorm (Q:=Q) fees
  exact ⟨q, raw, Q, fees, move⟩

/-- Schedule the actual four weights at every positive block. The first
edge retains its own separately priced four-weight record. The charges
are those of the elected block family, including its actual next grade. -/
theorem native_first_weight_schedule
    (A : BufferedScalarAtlas «ι» n M) (cut : ∀ i z, |A.cutoff i z| ≤ 1)
    (B : PhysicalTransferBlocks A)
    (K fee : ℕ → Fin 4 → ℝ≥0)
    (shape : QuarticBlockPrices B
      (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent (r+1)))
        (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)))
    (c : «ι» → X) (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1)
    (observe : ∀ r i z, z ∈ A.observationSet c s i → ExitObservation
      (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B.block r) (B.block (r+1)).grade
      (A.nativeCharts c s i) z)
    (g : MetricData) (Fstar : M → V) (smooth : ContMDiff IM IV ∞ Fstar)
    (σ : ℝ) (hσ : σ ≠ 0)
    (analytic β : ℕ → ℝ) (hα : ∀ r, 0 < analytic r) (hβ₀ : ∀ r, 0 ≤ β r)
    (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ℝ) (hp : 0 < h) (hs1 : h < 1) (first : State) :
    let cap := finiteExitCap A B analytic ρ hρ
    let start := PhysicalIterationState.first (n:=n) (M:=M) h hp hs1
    let «D» := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
    let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β
    «D».raw 0 start first → record 0 start first →
    «D».residual 0 first ≤ 1 → «D».placement 0 first ≤ 1 → h^(65/32 : ℝ) ≤ cap 1 →
    (∀ r, 0 < r → ∀ p, «D».Reached (prescribedFirstEdge record start first) start r p →
      «D».Reached record start r p →
      «D».standard r p → p.amplitude ≤ h^(65/32 : ℝ) → p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
      (∃ W, PricedQuarticWeights A c s hs B.block g Fstar σ r (β r) p (K r) (fee r) W)) →
    ∃ H : AttainedLocalRun «D» cap ρ start, H.entry 1 = 1 ∧ H.state 1 = first ∧
      ∀ j, record (stageIndex H.entry j) (H.state j) (H.state (j+1)) := by
  intro cap start «D» record head firstWeights residual placement nextCap later
  have grades := fun r ↦ (shape r).1
  have exps := fun r ↦ (shape r).2.1
  have produce (r : ℕ) (pos : 0 < r) (p : State)
      (path : «D».Reached (prescribedFirstEdge record start first) start r p)
      (std : «D».standard r p) (bound : p.amplitude ≤ h^(65/32:ℝ)) (fits : p.amplitude ≤ cap r)
      (lowNorm : ‖p.low A c s‖ < ρ) : ∃ q, «D».raw r p q ∧ record r p q := by
    obtain ⟨W, prices⟩ := later r pos p path (path.original_records firstWeights) std bound fits lowNorm
    have higher : (B.block r).grade ≤ (B.block (r+1)).grade := by
      rw [grades r, grades (r+1)]
      exact physicalOutputGrade_mono r
    have comparison : quarticBlockComparisonPrice (B.block (r+1)).grade (K r) (fee r) ≤
        (B.block r).comparisonPrice := le_of_eq (by rw [grades (r+1), (shape r).2.2.1])
    obtain ⟨q, raw, move⟩ :=
      exists_step_of_priced_quartic_weights A c s hs B.block g Fstar σ smooth hσ
        β cap ρ K fee r p (hβ₀ r) (hβ r) higher (shape r).2.2.2.symm.le comparison
        std fits lowNorm (W:=W) prices
    exact ⟨q, raw, W, prices, move⟩
  obtain ⟨H, entry, state, logs⟩ :=
    native_first_recorded_schedule A cut B grades exps c s hs observe g Fstar smooth σ hσ
      analytic β hα hβ₀ hβ ρ hρ h hp hs1 first record head residual placement nextCap produce
  refine ⟨H, entry, state, ?_⟩
  intro j
  by_cases zero : stageIndex H.entry j = 0
  · obtain ⟨atStart, atFirst⟩ := (logs j).2 zero
    rw [zero, atStart, atFirst]
    exact firstWeights
  · exact (logs j).1 (Nat.pos_of_ne_zero zero)

/-- Use the distance induced by the auxiliary bundle in the series theorem
and in each height hypothesis. -/
@[reducible] private local instance (priority := 2500) firstPassRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

variable [CompactSpace M] [T2Space M]

/-- The height price and reserve precede the choice of blocks, their
allowances and the installation. This estimate works on the specified
run itself, with no second election of a sequence or of a first edge. -/
theorem exists_native_attained_series_price (g auxiliary : MetricData)
    (A : BufferedScalarAtlas «ι» n M) :
    ∃ price : ℝ, 0 < price ∧
      ∀ {a : ℕ} (project : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ reserve : ℝ, 0 < reserve ∧ (‖project‖ * price) * reserve < cb ∧
        2 * ((‖project‖ * price) * reserve) < db ∧
      ∀ (B : PhysicalTransferBlocks A),
        (∀ r, (B.block r).grade = Convergence.Checks.outputGrade (blockExponent r)) →
        (∀ r, (B.block r).ε = blockExponent r / 2048) →
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve →
      ∀ (analytic β : ℕ → ℝ), (∀ r, 0 < analytic r) → (∀ r, 0 ≤ β r) →
        (∀ r, 2 * β r ≤ blockExponent r / 4096) →
      ∀ (Fstar : M → V), ContMDiff IM IV ∞ Fstar →
      ∀ (c : «ι» → X) (s : {s : ℝ // 0 < s}) (hs : (s : ℝ) ≤ 1),
      ∀ (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (h : ℝ) (hp : 0 < h) (hs1 : h < 1),
        let σ := (s : ℝ) * μ
        let cap := finiteExitCap A B analytic ρ hρ
        let start := PhysicalIterationState.first (n:=n) (M:=M) h hp hs1
        let «D» := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
        letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
        Reference.Draft.heightMargins (project ∘ Fstar)
          (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
        ∀ H : AttainedLocalRun «D» cap ρ start,
          PrescribedMetricWitness g (installedQuarticSeries Fstar H.state s μ) := by
  obtain ⟨O, B₁, price, hprice, operator, low⟩ :=
    exists_moving_velocity_chart_price auxiliary A (criticalDim n)
  refine ⟨price, hprice, ?_⟩
  intro a project cb db hcb hdb
  obtain ⟨reserve, hr, hchord, hvalue⟩ := exists_projected_height_allowance
    (mul_nonneg (norm_nonneg project) hprice.le) hcb hdb
  refine ⟨reserve, hr, hchord, hvalue, ?_⟩
  intro B grades exps ρ hρ within analytic β hα hβ₀ hβ Fstar smooth c s hs μ hμ unit
    h hp hs1 σ cap start «D»
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height H
  let stage := stageIndex H.entry
  let amp := fun j ↦ (H.state j).amplitude
  let pos := fun j ↦ (s : ℝ) • (H.state j).position
  let vel := fun j ↦ (s : ℝ) • (H.state j).move (H.state (j+1))
  let F := fun j ↦ installedPosition Fstar (pos j) μ
  let U := fun j ↦ μ • vel j
  let t := fun j ↦ «D».cost (stage j) * amp j ^ (1 / 3 : ℝ)
  have edge (j : ℕ) : LocalPhysicalPairEdge A (B.block (stage j)) g Fstar (pos j) (pos (j+1))
      (vel j) (stage j) c s hs μ (amp j) («D».cost (stage j)) (β (stage j)) := by
    have raw : PhysicalFiniteStep A c s hs B.block g Fstar ((s:ℝ)*μ) β cap ρ
        (stage j) (H.state j) (H.state (j+1)) := H.edge j
    exact raw.localPhysicalPairEdge hμ.ne' grades (exps _) (hβ₀ _) (hβ _)
  have update (j : ℕ) (x : M) : F (j+1) x = F j x + U j x :=
    congrFun (installedPosition_step Fstar pos vel μ (fun i ↦ (edge i).update) j) x
  have zero : F 0 = Fstar := by
    funext x
    simp only [F, pos, H.initial, start, PhysicalIterationState.first, installedPosition,
      Pi.smul_apply, Pi.zero_apply, smul_zero, add_zero]
  have smooth₀ : ContMDiff IM IV ∞ (F 0) := by rw [zero]; exact smooth
  have hpos (j : ℕ) : 0 < amp j := (H.state j).positive
  have small (j : ℕ) : amp j ≤ 1 := (H.state j).small.le
  have charges := physicalUniformThreshold_spec A B.block analytic ρ hρ hα
  let α := physicalUniformThreshold A B.block analytic ρ hρ
  have positive (r : ℕ) : 0 < B.analyticCap c s hs α r :=
    lt_min (charges r).1
      (unsmoothedTransferThreshold_spec (TransferAtlas.ofBufferedScalarAtlas A c s hs) _).1
  have spec := localConstructionCap_spec (B.analyticCap c s hs α) «D».cost (B.loss c s hs) ρ hρ positive
  have movement (r : ℕ) : amp (H.entry r) ≤ movementThreshold («D».cost r) ρ hρ r :=
    (H.entrance r).2.2.2.1.trans (spec r).2.2.1
  have jets := chart_jets_of_moving_velocity A.chart A.smoothChart A.observationBody
    (fun i ↦ (A.compact_observationBody i).isClosed) A.observationBody_subset_source
    U s μ hμ.le H.entry H.strict H.zero amp «D».cost β hpos small «D».cost_nonneg hβ₀ hβ
    (fun j x ↦ (edge j).germs x)
  obtain ⟨ht, blocks, hsum, total⟩ := scheduled_movement_budget H.entry H.strict H.zero
    amp «D».cost (hpos 0) (H.state 0).small H.next «D».cost_nonneg ρ hρ movement
  have fees := ambient_budgets_of_physical_chart_weights auxiliary hprice.le operator
    (show 0 ≤ ρ / 4 by positivity) (le_refl (price * (ρ / 4)))
    s.property.le hs hμ.le unit t ht hsum total U
    (low U s μ hμ.le stage amp «D».cost β hpos small «D».cost_nonneg (fun j x ↦ (edge j).germs x))
  have used : ‖project‖ * (price * (ρ / 4)) ≤ (‖project‖ * price) * reserve := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hρ, within])
      (mul_nonneg (norm_nonneg _) hprice.le)
  have residual : FixedChartResidualBounds g F μ amp :=
    fixedChartResidual_of_standard_states A B.block g Fstar c s hs hμ.ne' stage H.state H.standard
  have limit := physicalSeries_embedding_of_derivative_budgets g auxiliary F U update smooth₀
    t (movementQuota ρ) (fun r ↦ Finset.Ico (H.entry r) (H.entry (r+1)))
    blockExponent blockExponent_zero blockExponent_succ ht (hasSum_movementQuota ρ).summable
    (scheduled_block_cover H.entry H.strict H.zero) blocks jets μ hμ amp (hpos 0) (H.state 0).small H.next
    (original_basis_bounds_of_fixed_chart g F μ hμ amp hpos residual)
    project (cb:=cb) (db:=db) _ _ fees.valueNonneg fees.derivativeSummable fees.valueSummable
    (mul_le_mul_of_nonneg_left fees.derivativeBudget (norm_nonneg project))
    (mul_le_mul_of_nonneg_left fees.valueBudget (norm_nonneg project)) fees.valueStep
    (by rw [zero]; exact height) (used.trans_lt hchord)
    ((mul_le_mul_of_nonneg_left used (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hvalue)
    fees.derivativeStep
  change PrescribedMetricWitness g (fun x ↦ F 0 x + ∑' j, U j x) at limit
  have atStart : F 0 = installedPosition Fstar ((s:ℝ) • start.position) μ := by
    simp only [F, pos, H.initial]
  rw [atStart] at limit
  rw [← physicalSeries_first_eq_installedQuarticSeries H Fstar s μ]
  exact limit

/-- The measured first successor is exactly the first positive block
entrance. The returned packet records, physical differences, exits and
metric witness all refer to this single schedule. -/
theorem exists_native_first_pass_run (g auxiliary : MetricData)
    (A : BufferedScalarAtlas «ι» n M) (cut : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧
      ∀ {a : ℕ} (project : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ reserve : ℝ, 0 < reserve ∧ (‖project‖ * price) * reserve < cb ∧
        2 * ((‖project‖ * price) * reserve) < db ∧
      ∀ (B : PhysicalTransferBlocks A),
        (∀ r, (B.block r).grade = Convergence.Checks.outputGrade (blockExponent r)) →
        (∀ r, (B.block r).ε = blockExponent r / 2048) →
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve →
      ∀ (analytic β : ℕ → ℝ), (∀ r, 0 < analytic r) → (∀ r, 0 ≤ β r) →
        (∀ r, 2 * β r ≤ blockExponent r / 4096) →
      ∀ (Fstar : M → V), ContMDiff IM IV ∞ Fstar →
      ∀ (c : «ι» → X) (s : {s : ℝ // 0 < s}) (hs : (s : ℝ) ≤ 1),
        (∀ r i z, z ∈ A.observationSet c s i → ExitObservation
          (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B.block r) (B.block (r+1)).grade
          (A.nativeCharts c s i) z) →
      ∀ (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (h : ℝ) (hp : 0 < h) (hs1 : h < 1) (first : State),
        let σ := (s : ℝ) * μ
        let cap := finiteExitCap A B analytic ρ hρ
        let start := PhysicalIterationState.first (n:=n) (M:=M) h hp hs1
        let «D» := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
        let record := ExecutedPacketFamily A c s hs B.block g Fstar σ β
        «D».raw 0 start first →
        «D».residual 0 first ≤ 1 → «D».placement 0 first ≤ 1 → h^(65/32 : ℝ) ≤ cap 1 →
        (∀ r, 0 < r → ∀ p, «D».Reached (prescribedFirstEdge record start first) start r p →
          «D».standard r p → p.amplitude ≤ h^(65/32 : ℝ) → p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
          PhysicalQuarticPacketSolve A c s hs B.block g Fstar σ r (β r) p) →
        letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
        Reference.Draft.heightMargins (project ∘ Fstar)
          (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
        ∃ H : AttainedLocalRun «D» cap ρ start, H.entry 1 = 1 ∧ H.state 1 = first ∧
          (∀ j, prescribedFirstEdge record start first (stageIndex H.entry j)
            (H.state j) (H.state (j+1))) ∧
          PrescribedMetricWitness g (installedQuarticSeries Fstar H.state s μ) := by
  obtain ⟨price, positive, uniform⟩ := exists_native_attained_series_price g auxiliary A
  refine ⟨price, positive, ?_⟩
  intro a project cb db hcb hdb
  obtain ⟨reserve, hr, hc, hv, use⟩ := uniform project hcb hdb
  refine ⟨reserve, hr, hc, hv, ?_⟩
  intro B grades exps ρ hρ within analytic β hα hβ₀ hβ Fstar smooth c s hs observe μ hμ unit
    h hp hs1 first σ cap start «D» record head residual placement nextCap later
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height
  obtain ⟨H, entry, state, receipts⟩ :=
    native_first_pass_schedule A cut B grades exps c s hs observe g Fstar smooth σ
      (mul_pos s.property hμ).ne' analytic β hα hβ₀ hβ ρ hρ h hp hs1 first
      head residual placement nextCap later
  exact ⟨H, entry, state, receipts,
    use B grades exps ρ hρ within analytic β hα hβ₀ hβ Fstar smooth c s hs μ hμ unit
      h hp hs1 height H⟩

/-- If the continuation fails to produce the prescribed metric, the
failed weight and component problems share a positive block index,
the original executed-weight record, the exact source and incoming
rows, and the original request and material caps at that state. -/
theorem exists_native_first_grid_run_or_failure (g auxiliary : MetricData)
    (A : BufferedScalarAtlas «ι» n M) (cut : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧
      ∀ {a : ℕ} (project : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ reserve : ℝ, 0 < reserve ∧ (‖project‖ * price) * reserve < cb ∧
        2 * ((‖project‖ * price) * reserve) < db ∧
      ∀ (κ : Type*) [DecidableEq κ] (K fee : ℕ → Fin 4 → ℝ≥0)
        (sampling : (r : ℕ) → PhysicalFeedbackParameters n r) (depth : ℕ → ℕ)
        (B : PhysicalTransferBlocks A),
        QuarticBlockPrices B
          (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent (r+1)))
            (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) →
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve →
      ∀ (request common : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r),
      let paid := nativeFirstGridBudget A B request common ρ hρ
      let h := installedQuarticAmplitude A B paid ρ hρ
      let spec := nativeFirstGridBudget_entrance A B request common req pos ρ hρ
      let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
      ∀ (Fstar : M → V) (smooth : ContMDiff IM IV ∞ Fstar)
        (c : «ι» → X) (s : {s : ℝ // 0 < s}) (hs : (s : ℝ) ≤ 1),
        (∀ r i z, z ∈ A.observationSet c s i → ExitObservation
          (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B.block r) (B.block (r+1)).grade
          (A.nativeCharts c s i) z) →
      ∀ (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1) (L α rowPrice : ℝ) (tail : ℕ → ℝ),
        (∀ r, 0 < tail r ∧ tail r ≤ paid r) → h ≤ tail 0 → h ≤ tail 1 →
        EndpointReferenceTable A B c s Fstar tail ρ hρ →
        InstalledReferenceRows A B.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) →
        EndpointCorrectionOrderReader A B (allQuarticOrders B depth) c s hs
          g Fstar μ L α h tail ρ hρ →
      let clipped := fun r ↦ min (min (tail r) (common r)) h
      let cap := finiteExitCap A B clipped ρ hρ
      let σ := (s : ℝ) * μ
      let β := fun r ↦ (sampling r).β
      let «D» := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
      let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β
      ∀ (previous : ℕ → ℝ) (first : State),
        PhysicalFiniteStep A c s hs B.block g Fstar σ β previous ρ 0 start first →
        record 0 start first → «D».residual 0 first ≤ 1 → «D».placement 0 first ≤ 1 →
        letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
        Reference.Draft.heightMargins (project ∘ Fstar)
          (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
        (∃ H : AttainedLocalRun «D» cap ρ start, H.entry 1 = 1 ∧ H.state 1 = first ∧
          (∀ j, record (stageIndex H.entry j) (H.state j) (H.state (j+1))) ∧
          PrescribedMetricWitness g (installedQuarticSeries Fstar H.state s μ)) ∨
        ∃ r p, 0 < r ∧ «D».Reached (prescribedFirstEdge record start first) start r p ∧
          «D».Reached record start r p ∧
          (finiteExitSystem A c s hs B.block g Fstar σ β (finiteExitCap A B tail ρ hρ) ρ).Reached
            record start r p ∧ «D».standard r p ∧
          p.amplitude ≤ finiteExitCap A B tail ρ hρ r ∧
          p.amplitude ≤ h^(65/32 : ℝ) ∧ p.amplitude ≤ h ∧ p.amplitude ≤ cap r ∧
          p.amplitude ≤ request r ∧ p.amplitude ≤ common r ∧ ‖p.low A c s‖ < ρ ∧
          PhysicalCorrectionOrderAt A c s B.block g Fstar μ L α ρ r (allQuarticOrders B depth r) p ∧
          QuarticFeedbackPassRows A B depth c s hs g Fstar μ ρ r p ∧
          IncomingReferenceRows A B.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p ∧
          FirstBlockFeedbackHessianAt A B (allQuarticOrders B depth) c s Fstar r p ∧
          (¬ ∃ W, PricedQuarticWeights A c s hs B.block g Fstar σ r (β r) p (K r) (fee r) W) ∧
          ¬ ∃ actual : FeedbackMaterialWindows A κ,
            Nonempty (FeedbackComponentWeights
              (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ unit r (sampling r) p actual)
              (B.block (r+1)).grade (K r) (fee r)) := by
  classical
  obtain ⟨price, positive, uniform⟩ := exists_native_attained_series_price g auxiliary A
  refine ⟨price, positive, ?_⟩
  intro a project cb db hcb hdb
  obtain ⟨reserve, hr, hc, hv, use⟩ := uniform project hcb hdb
  refine ⟨reserve, hr, hc, hv, ?_⟩
  intro κ inst K fee sampling depth B shape ρ hρ within request common req pos paid h spec start
    Fstar smooth c s hs observe μ hμ unit L α rowPrice tail bounded firstSlot secondSlot
    reference measured reader clipped cap σ β «D» record previous first head original residual placement
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height
  obtain ⟨valid, _, _, _, _, _, _⟩ :=
    nativeFirstGridBudget_clip A B request common req pos ρ hρ tail bounded firstSlot secondSlot
  obtain ⟨edge, nextCap⟩ := first_physical_step_on_native_grid
    (A:=A) (B:=B) (c:=c) (s:=s) (hs:=hs) (g:=g) (F:=Fstar) (μ:=σ) (β:=β) (previous:=previous)
    request common req pos ρ hρ tail bounded firstSlot secondSlot head rfl
  rw [edge.amplitude] at nextCap
  have narrow (r : ℕ) : clipped r ≤ tail r := (min_le_left _ _).trans (min_le_left _ _)
  have smaller := finiteExitCap_mono A B clipped tail ρ hρ narrow
  have graded := fun r ↦ (shape r).1
  have exps := fun r ↦ (shape r).2.1
  have paidβ : ∀ r, 0 ≤ β r := fun r ↦ (sampling r).beta_pos.le
  have width : ∀ r, 2 * β r ≤ blockExponent r / 4096 := fun r ↦ (sampling r).fine_width
  by_contra neither
  apply neither
  left
  have later (r : ℕ) (strict : 0 < r) (p : State)
      (path : «D».Reached (prescribedFirstEdge record start first) start r p)
      (seen : «D».Reached record start r p)
      (std : «D».standard r p) (advanced : p.amplitude ≤ h^(65/32 : ℝ)) (small : p.amplitude ≤ cap r)
      (low : ‖p.low A c s‖ < ρ) :
      ∃ W, PricedQuarticWeights A c s hs B.block g Fstar σ r (β r) p (K r) (fee r) W := by
    have all : p.amplitude ≤ clipped r := small.trans
      ((finiteExitCap_le_uniform A B clipped ρ hρ r).trans (min_le_left _ _))
    have old := small.trans (smaller r)
    have initial : p.amplitude ≤ h := all.trans (valid r).2.2.2
    have originalPath := LocalCorrectionSystem.Reached.lift_physical_cap
      (A:=A) (c:=c) (s:=s) (hs:=hs) (b:=B.block) (g:=g) (Fstar:=Fstar) (σ:=σ) (ρ:=ρ)
      (β:=β) (cap:=cap) (upper:=finiteExitCap A B tail ρ hρ) (record:=record)
      (start:=start) (p:=p) (r:=r) seen smaller
    have correction := reader.on_reached (r:=r) (p:=p) (record:=record) (β:=β)
      (hp:=spec.1) (hsmall:=spec.2.1) originalPath std old low.le
    have pass := quarticFeedbackPassRows_of_source (B:=B) (depth:=depth) hs correction
    have incoming := reference.at_amplitude measured (p:=p) (r:=r) initial old
    have hessian : FirstBlockFeedbackHessianAt A B (allQuarticOrders B depth) c s Fstar r p :=
      fun zero ↦ (Nat.ne_of_gt strict zero).elim
    by_contra unpriced
    apply neither
    right
    refine ⟨r,p,strict,path,seen,originalPath,std,old,advanced,initial,small,
      all.trans (valid r).2.1,all.trans (valid r).2.2.1,low,correction,pass,incoming,hessian,unpriced,?_⟩
    rintro ⟨actual, ⟨parts⟩⟩
    exact unpriced ⟨parts.weights, reached_priced_quartic_weights_of_components A B c s hs g Fstar smooth
      μ hμ unit r (sampling r) p (K r) (fee r) actual parts⟩
  obtain ⟨H, entry, state, logs⟩ :=
    native_first_weight_schedule A cut B K fee shape c s hs observe g Fstar smooth σ
      (mul_pos s.property hμ).ne' clipped β (fun r ↦ (valid r).1) paidβ width ρ hρ
      h spec.1 spec.2.1 first edge original residual placement nextCap later
  exact ⟨H, entry, state, logs,
    use B graded exps ρ hρ within clipped β (fun r ↦ (valid r).1) paidβ width
      Fstar smooth c s hs μ hμ unit h spec.1 spec.2.1 height H⟩

#print axioms LocalCorrectionSystem.Reached.lift_physical_cap
#print axioms native_first_weight_schedule
#print axioms exists_native_first_grid_run_or_failure

#print axioms LocalCorrectionSystem.Reached.original_records
#print axioms LocalCorrectionSystem.Reached.le_first_successor
#print axioms native_first_pass_schedule
#print axioms exists_native_attained_series_price
#print axioms exists_native_first_pass_run

end CriticalEmbedding.Endpoint
end
