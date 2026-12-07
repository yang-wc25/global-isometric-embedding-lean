import CriticalEmbedding.Convergence.BufferedPairMoments
import CriticalEmbedding.Convergence.PhysicalSeriesBudgetSchedule
import CriticalEmbedding.Endpoint.ManifoldCases
import CriticalEmbedding.Endpoint.MovingAtlasJets

/-!
# Physical endpoint of the finite local correction construction

The outer atlas fixes the height price. At each grade the analytic cap is
reduced enough to pay the movement series and the price of the outgoing
original-metric estimate. The finite continuation theorem then selects
the block entrances and the actual sequence of states. Both the velocity
table and the metric observation are read from the very edge traversed
by that sequence. The constructed series starts at the given installation.
-/

noncomputable section

open Set Filter Manifold Bundle Topology GlobalEmbedding.Offline
open scoped ContDiff BigOperators NNReal ENNReal

namespace CriticalEmbedding.Endpoint

open Convergence
open Convergence.Smoothing

universe u v w t

/-- The scale and residual tests of the finite construction. The metric-space
coordinate is the low norm in which the correction is available. A state can
hold the full physical position and all previously accumulated corrections. -/
structure LocalCorrectionSystem (S : Type w) (L : Type t) [PseudoMetricSpace L] where
  raw : ℕ → S → S → Prop
  standard : ℕ → S → Prop
  amplitude : S → ℝ
  position : S → L
  reference : L
  cost : ℕ → ℝ
  cost_nonneg : ∀ r, 0 ≤ cost r
  residual : ℕ → S → ℝ
  placement : ℕ → S → ℝ

variable {S : Type w} {L : Type t} [PseudoMetricSpace L]

/-- The finite producer is exactly the continuation interface of the
physical schedule. In particular its high estimates are only required along
prolongations starting at an admissible attained state. -/
abbrev LocalCorrectionSystem.Continuation (D : LocalCorrectionSystem S L)
    (cap : ℕ → ℝ) (ρ : ℝ) :=
  FiniteCorrectionContinuation D.raw D.standard D.amplitude D.position D.cost cap
    D.residual D.placement D.reference ρ

/-- The schedule returned by the finite construction. Its raw edges retain
the grade, incoming state and actual chosen successor. -/
structure AttainedLocalRun (D : LocalCorrectionSystem S L) (cap : ℕ → ℝ) (ρ : ℝ) (start : S) where
  entry : ℕ → ℕ
  state : ℕ → S
  zero : entry 0 = 0
  strict : StrictMono entry
  initial : state 0 = start
  entrance : ∀ r, BlockEntrance D.standard D.amplitude D.position D.reference cap ρ r
    (state (entry r))
  edge : ∀ j, D.raw (stageIndex entry j) (state j) (state (j + 1))
  standard : ∀ j, D.standard (stageIndex entry j) (state j)
  next : ∀ j, D.amplitude (state (j + 1)) = D.amplitude (state j) ^ (65 / 32 : ℝ)
  low : ∀ j, dist D.reference (D.position (state j)) < ρ / 4
  exit_test : ∀ j, passesNextGrade (D.residual (stageIndex entry j))
    (D.placement (stageIndex entry j)) D.amplitude (cap (stageIndex entry j + 1))
    (state (j + 1)) ↔ j + 1 = entry (stageIndex entry j + 1)
  increasing_grade : Tendsto (fun j ↦
    Convergence.Checks.observedGrade (blockExponent (stageIndex entry j))) atTop atTop

/-- The loss and movement bounds use the same incoming amplitude. -/
private def jointTransferCap (C A ρ : ℝ) (hρ : 0 < ρ) (r : ℕ) : ℝ :=
  (exists_joint_transfer_entry_cap C A
    (show 0 < movementQuota ρ r by unfold movementQuota; positivity)).choose

/-- Choose the block cap before any starting state, block length, correction
or native velocity is selected. -/
def localConstructionCap (analytic C A : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (r : ℕ) : ℝ :=
  min (analytic r) (min (movementThreshold (C r) ρ hρ r) (jointTransferCap (C r) (A r) ρ hρ r))

theorem localConstructionCap_spec (analytic C A : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hpos : ∀ r, 0 < analytic r) (r : ℕ) :
    let cap := localConstructionCap analytic C A ρ hρ r
    0 < cap ∧ cap ≤ analytic r ∧ cap ≤ movementThreshold (C r) ρ hρ r ∧
      ∀ x : ℝ, 0 < x → x ≤ cap →
        C r * x ^ (1 / 3 : ℝ) / (1 - x ^ ((1 / 3 : ℝ) * (65 / 32 - 1))) ≤ movementQuota ρ r ∧
        A r * x ^ (1 / 64 : ℝ) ≤ 1 := by
  have hj := (exists_joint_transfer_entry_cap (C r) (A r)
    (show 0 < movementQuota ρ r by unfold movementQuota; positivity)).choose_spec
  intro cap
  have h₁ : cap ≤ analytic r := min_le_left _ _
  have h₂ : cap ≤ movementThreshold (C r) ρ hρ r := (min_le_right ..).trans (min_le_left ..)
  have h₃ : cap ≤ jointTransferCap (C r) (A r) ρ hρ r := (min_le_right ..).trans (min_le_right ..)
  exact ⟨lt_min (hpos r) (lt_min (movementThreshold_spec (C r) ρ hρ r).1 hj.1),
    h₁, h₂, fun x hx h ↦ hj.2.2 x hx (h.trans h₃)⟩

/-- Apply the finite continuation theorem at the jointly paid caps. The
actual states and block entrances are outputs of this choice. -/
theorem exists_attained_local_run (D : LocalCorrectionSystem S L) (analytic loss : ℕ → ℝ)
    (hanalytic : ∀ r, 0 < analytic r) (ρ : ℝ) (hρ : 0 < ρ) (start : S)
    (hclass : D.standard 0 start) (h0 : 0 < D.amplitude start) (h1 : D.amplitude start < 1)
    (hentry : D.amplitude start ≤ localConstructionCap analytic D.cost loss ρ hρ 0)
    (href : D.position start = D.reference)
    (producer : D.Continuation (localConstructionCap analytic D.cost loss ρ hρ) ρ) :
    Nonempty (AttainedLocalRun D (localConstructionCap analytic D.cost loss ρ hρ) ρ start) := by
  let cap := localConstructionCap analytic D.cost loss ρ hρ
  have spec := localConstructionCap_spec analytic D.cost loss ρ hρ hanalytic
  obtain ⟨entry, state, hz, he, hs, ha, hop, hst, hn, _, hl, ht, hg⟩ :=
    exists_scheduled_history_of_local_corrections D.raw D.standard D.amplitude D.position
      D.cost cap D.residual D.placement D.reference hρ D.cost_nonneg (fun r ↦ (spec r).1)
      (fun r x hx h ↦ ((spec r).2.2.2 x hx h).1) start hclass h0 h1 hentry href
      producer.advance producer.higher producer.upgrade
  exact ⟨⟨entry, state, hz, he, hs, ha, hop, hst, hn, hl, ht, hg⟩⟩

section Physical

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "IM" => 𝓘(ℝ, X)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

/-- One series determined by an attained run, its installed initial state
and the physical displacement attached to each traversed raw edge. -/
def AttainedLocalRun.physicalSeries {D : LocalCorrectionSystem S L} {cap : ℕ → ℝ}
    {ρ : ℝ} {start : S} (H : AttainedLocalRun D cap ρ start)
    (position : S → M → V) (move : ℕ → S → S → M → V) (x : M) : V :=
  position start x + ∑' j, move (stageIndex H.entry j) (H.state j) (H.state (j + 1)) x

variable {ι : Type v} [Fintype ι]

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) localSeriesFormSeminorm
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

/-- A block family elected on the fixed physical smoothing atlas. Its estimate
works for every subsequent choice of chart origins and spatial scale. The
finite comparison is evaluated on the pair in physical coordinates. -/
structure PhysicalTransferBlocks (A : BufferedScalarAtlas ι n M) where
  block : ℕ → TransferBlock
  estimate : ∀ (r : ℕ) (c : ι → X) (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar W V₀ : M → V),
    ContMDiff IM IV ∞ Fstar → ContMDiff IM IV ∞ W → ContMDiff IM IV ∞ V₀ →
    ∀ μ h u v : ℝ, μ ≠ 0 → 0 < h →
    h ≤ unsmoothedTransferThreshold (TransferAtlas.ofBufferedScalarAtlas A c s hs) (block r) →
    0 < u → u ≤ 1 → 0 < v → v / u ≤ h ^ (block r).ε →
    TransferSourceTables (TransferAtlas.ofBufferedScalarAtlas A c s hs) (block r) g Fstar W μ h u →
    ∀ i, ∀ z ∈ tsupport (A.nativeCutoffs c s i),
      PhysicalPairCorrectionAt A s (block r) g Fstar W V₀ μ h u v (A.nativeCharts c s i) z →
      ∀ k ≤ (block r).grade, v ^ k * ‖iteratedFDeriv ℝ k (chartTensorField (A.nativeCharts c s i)
        (fun x ↦ (μ ^ 2)⁻¹ • Installation.originalResidual g (installedPosition Fstar W μ + μ • V₀) x))
        z‖ ≤ unsmoothedTransferPrice (TransferAtlas.ofBufferedScalarAtlas A c s hs) (block r) *
          h ^ (65 / 32 + 1 / 64 : ℝ)

/-- All chart and partition prices of these blocks come from the buffered
atlas. The input arrays are the selected order, exponent and the two finite
correction prices. -/
theorem exists_physical_transfer_blocks (A : BufferedScalarAtlas ι n M)
    (m : ℕ → ℕ) (ε : ℕ → ℝ) (R V₀ : ℕ → ℝ≥0) (hε : ∀ r, 0 < ε r)
    (hm : ∀ r, 4.88 ≤ ε r * (m r : ℝ)) :
    ∃ B : PhysicalTransferBlocks A, ∀ r,
      (B.block r).grade = m r ∧ (B.block r).ε = ε r ∧
      (B.block r).comparisonPrice = R r ∧ (B.block r).velocityPrice = V₀ r := by
  choose block hgrade he hR hV estimate using fun r ↦
    exists_buffered_physicalPair_transfer A (m r) (ε r) (hε r) (hm r) (R r) (V₀ r)
  exact ⟨⟨block, estimate⟩, fun r ↦ ⟨hgrade r, he r, hR r, hV r⟩⟩

/-- Finite output on one physical correction. The local chart for the
velocity may differ from the chart observing the smoothed correction.
Only that particular observation needs a finite correction estimate. -/
structure LocalPhysicalPairEdge (A : BufferedScalarAtlas ι n M) (block : TransferBlock)
    (g : Reference.Draft.Metric n M) (Fstar W Wnext velocity : M → V)
    (r : ℕ) (c : ι → X) (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1) (μ h C β : ℝ) where
  update : Wnext = W + velocity
  regular : ContMDiff IM IV ∞ velocity
  u : ℝ
  v : ℝ
  u_pos : 0 < u
  u_le_one : u ≤ 1
  v_pos : 0 < v
  ratio : v / u ≤ h ^ block.ε
  source : TransferSourceTables (TransferAtlas.ofBufferedScalarAtlas A c s hs)
    block g Fstar W μ h u
  germs : ∀ x : M, MovingVelocityGerm A.chart A.observationBody (μ • velocity) s μ r h C β x
  comparison : ∀ x : M, ∃ i, x ∈ (A.nativeCharts c s i).source ∧
    A.nativeCharts c s i x ∈ tsupport (A.nativeCutoffs c s i) ∧
    PhysicalPairCorrectionAt A s block g Fstar W velocity μ h u v
      (A.nativeCharts c s i) (A.nativeCharts c s i x)

/-- The analytic entrance cap also pays for the true smoothing tube at the
actual spatial scale. All caps are fixed before the raw operations. -/
def PhysicalTransferBlocks.analyticCap {A : BufferedScalarAtlas ι n M} (B : PhysicalTransferBlocks A)
    (c : ι → X) (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1) (analytic : ℕ → ℝ) (r : ℕ) : ℝ :=
  min (analytic r) (unsmoothedTransferThreshold (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B.block r))

def PhysicalTransferBlocks.loss {A : BufferedScalarAtlas ι n M} (B : PhysicalTransferBlocks A)
    (c : ι → X) (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1) (r : ℕ) : ℝ :=
  max 0 (unsmoothedTransferPrice (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B.block r))

/-- For an attained run evaluate each actual unsmoothed successor in its own
chosen observation chart. The two velocity arguments of the transfer and
the series are literally the same finite operation. -/
theorem outgoing_native_charts_of_physical_pair_edges
    (g : Reference.Draft.Metric n M) (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (D : LocalCorrectionSystem S L) (analytic β : ℕ → ℝ) (hanalytic : ∀ r, 0 < analytic r)
    (c : ι → X) (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1) (μ : ℝ) (hμ : 0 < μ)
    {ρ : ℝ} (hρ : 0 < ρ) {start : S}
    (H : AttainedLocalRun D (localConstructionCap (B.analyticCap c s hs analytic) D.cost
      (B.loss c s hs) ρ hρ) ρ start)
    (Fstar : M → V) (W : S → M → V) (velocity : ℕ → S → S → M → V)
    (hstar : ContMDiff IM IV ∞ Fstar) (hstart : ContMDiff IM IV ∞ (W start))
    (ops : ∀ r p q, D.raw r p q → Nonempty
      (LocalPhysicalPairEdge A (B.block r) g Fstar (W p) (W q) (velocity r p q)
        r c s hs μ (D.amplitude p) (D.cost r) (β r))) :
    let F := fun j ↦ installedPosition Fstar (W (H.state j)) μ
    OutgoingAtlasTransfer g F (A.nativeCharts c s) H.entry μ
      (fun j ↦ D.amplitude (H.state j)) (B.loss c s hs) := by
  intro F
  let T := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let h := fun j ↦ D.amplitude (H.state j)
  let stage := stageIndex H.entry
  let pos := fun j ↦ W (H.state j)
  let vel := fun j ↦ velocity (stage j) (H.state j) (H.state (j + 1))
  let op (j : ℕ) := Classical.choice (ops _ _ _ (H.edge j))
  have hα (r : ℕ) : 0 < B.analyticCap c s hs analytic r :=
    lt_min (hanalytic r) (unsmoothedTransferThreshold_spec T (B.block r)).1
  have h0 : 0 < h 0 := by simpa only [H.zero] using (H.entrance 0).2.1
  have h1 : h 0 < 1 := by simpa only [H.zero] using (H.entrance 0).2.2.1
  have hp (j : ℕ) : 0 < h j := by
    rw [amplitude_closed_form h h0 H.next]
    exact Real.rpow_pos_of_pos h0 _
  have entry (r : ℕ) : h (H.entry r) ≤ unsmoothedTransferThreshold T (B.block r) := by
    have ha := (localConstructionCap_spec _ D.cost (B.loss c s hs) ρ hρ hα r).2.1
    exact ((H.entrance r).2.2.2.1.trans ha).trans (min_le_right _ _)
  have step (j : ℕ) : pos (j + 1) = pos j + vel j := (op j).update
  have regular := accumulatedPosition_smooth pos vel
    (show ContMDiff IM IV ∞ (pos 0) by simpa only [pos, H.initial] using hstart)
    (fun j ↦ (op j).regular) step
  intro x
  refine Eventually.of_forall fun j ↦ ?_
  obtain ⟨i, hx, hz, corr⟩ := (op j).comparison x
  let e := A.nativeCharts c s i
  have hsmall := transferThreshold_of_block_entry T (B.block (stage j)) h h0 h1.le H.next
    (stageIndex_entered H.entry H.zero j) (entry (stage j))
  have jet := B.estimate (stage j) c s hs g Fstar (pos j) (vel j) hstar (regular j)
    (op j).regular μ (h j) (op j).u (op j).v hμ.ne' (hp j) hsmall
    (op j).u_pos (op j).u_le_one (op j).v_pos (op j).ratio (op j).source
    i (e x) hz corr 0 (Nat.zero_le _)
  have hnext : installedPosition Fstar (pos j) μ + μ • vel j = F (j + 1) :=
    (installedPosition_step Fstar pos vel μ step j).symm
  rw [hnext] at jet
  have ident : chartTensorField e (fun p ↦ (μ ^ 2)⁻¹ • Installation.originalResidual g (F (j + 1)) p) =
      chartHistoryTensor g μ (F (j + 1)) e := chartTensorField_smul e _ _
  have actual : ‖chartHistoryTensor g μ (F (j + 1)) e (e x)‖ ≤
      unsmoothedTransferPrice T (B.block (stage j)) * h j ^ (65 / 32 + 1 / 64 : ℝ) := by
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at jet
    change ‖chartTensorField e
      (fun p ↦ (μ ^ 2)⁻¹ • Installation.originalResidual g (F (j+1)) p) (e x)‖ ≤
      unsmoothedTransferPrice T (B.block (stage j)) * h j ^ (65 / 32 + 1 / 64 : ℝ) at jet
    rw [ident] at jet
    exact jet
  exact ⟨i, hx, actual.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (hp j).le _))⟩

/-- Specification of the endpoint at a price fixed solely by the atlas
and auxiliary metric. The readout gives a positive admissible radius
before the spatial scale, installation and finite corrections are chosen.
The physical gauge in which the velocity is measured may change at each
step and point. The residual lives in the actual scale-dependent native atlas. -/
def LocalPhysicalSeriesConstruction (S : Type w) (L : Type t) [PseudoMetricSpace L]
    (g auxiliary : Reference.Draft.Metric n M) (A : BufferedScalarAtlas ι n M) (price : ℝ) : Prop :=
  ∀ {a : ℕ} (project : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
  ∃ capRadius : ℝ, 0 < capRadius ∧ (‖project‖ * price) * capRadius < cb ∧
    2 * ((‖project‖ * price) * capRadius) < db ∧
    ∀ (m : ℕ → ℕ) (ε : ℕ → ℝ) (R Q : ℕ → ℝ≥0)
      (hε : ∀ r, 0 < ε r) (hm : ∀ r, 4.88 ≤ ε r * (m r : ℝ)),
    ∃ B : PhysicalTransferBlocks A, (∀ r, (B.block r).grade = m r ∧ (B.block r).ε = ε r ∧
      (B.block r).comparisonPrice = R r ∧ (B.block r).velocityPrice = Q r) ∧
    ∀ (ρ : ℝ) (hρ : 0 < ρ) (hreserve : ρ ≤ capRadius)
      (D : LocalCorrectionSystem S L) (analytic β : ℕ → ℝ) (hα : ∀ r, 0 < analytic r)
      (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
      (c : ι → X) (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1)
      (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1),
      let cap := localConstructionCap (B.analyticCap c s hs analytic) D.cost (B.loss c s hs) ρ hρ
      ∀ (start : S) (hc : D.standard 0 start) (hp : 0 < D.amplitude start)
        (h1 : D.amplitude start < 1) (ha : D.amplitude start ≤ cap 0)
        (href : D.position start = D.reference) (producer : D.Continuation cap ρ)
        (Fstar : M → V) (W : S → M → V) (velocity : ℕ → S → S → M → V)
        (hstar : ContMDiff IM IV ∞ Fstar) (hstart : ContMDiff IM IV ∞ (W start))
        (ops : ∀ r p q, D.raw r p q → Nonempty
          (LocalPhysicalPairEdge A (B.block r) g Fstar (W p) (W q) (velocity r p q)
            r c s hs μ (D.amplitude p) (D.cost r) (β r))),
        letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
        Reference.Draft.heightMargins (fun x ↦ project (installedPosition Fstar (W start) μ x))
          (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
        ∃ H : AttainedLocalRun D cap ρ start, PrescribedMetricWitness g
          (H.physicalSeries (fun p ↦ installedPosition Fstar (W p) μ)
            (fun r p q ↦ μ • velocity r p q))

/-- One price and one height allowance work with every choice of physical
blocks, state type and low metric space. In particular the low space may
be the compact chart jets of a subsequently chosen centre and scale. -/
def UniformLocalPhysicalSeriesConstruction.{wS,wL}
    (g auxiliary : Reference.Draft.Metric n M) (A : BufferedScalarAtlas ι n M) (price : ℝ) : Prop :=
  ∀ {a : ℕ} (project : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
  ∃ capRadius : ℝ, 0 < capRadius ∧ (‖project‖ * price) * capRadius < cb ∧
    2 * ((‖project‖ * price) * capRadius) < db ∧
    ∀ (B : PhysicalTransferBlocks A) (S : Type wS) (L : Type wL) [PseudoMetricSpace L],
    ∀ (ρ : ℝ) (hρ : 0 < ρ) (hreserve : ρ ≤ capRadius)
      (D : LocalCorrectionSystem S L) (analytic β : ℕ → ℝ) (hα : ∀ r, 0 < analytic r)
      (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
      (c : ι → X) (s : {a : ℝ // 0 < a}) (hs : (s : ℝ) ≤ 1)
      (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1),
      let cap := localConstructionCap (B.analyticCap c s hs analytic) D.cost (B.loss c s hs) ρ hρ
      ∀ (start : S) (hc : D.standard 0 start) (hp : 0 < D.amplitude start)
        (h1 : D.amplitude start < 1) (ha : D.amplitude start ≤ cap 0)
        (href : D.position start = D.reference) (producer : D.Continuation cap ρ)
        (Fstar : M → V) (W : S → M → V) (velocity : ℕ → S → S → M → V)
        (hstar : ContMDiff IM IV ∞ Fstar) (hstart : ContMDiff IM IV ∞ (W start))
        (ops : ∀ r p q, D.raw r p q → Nonempty
          (LocalPhysicalPairEdge A (B.block r) g Fstar (W p) (W q) (velocity r p q)
            r c s hs μ (D.amplitude p) (D.cost r) (β r))),
        letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
        Reference.Draft.heightMargins (fun x ↦ project (installedPosition Fstar (W start) μ x))
          (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
        ∃ H : AttainedLocalRun D cap ρ start, PrescribedMetricWitness g
          (H.physicalSeries (fun p ↦ installedPosition Fstar (W p) μ)
            (fun r p q ↦ μ • velocity r p q))

/-- Assemble a selected physical schedule without assuming any infinite
sequence, uniform transition price, common velocity window or chart
observation estimate. The atlas geometry supplies the latter prices. The
finite producer supplies the actual displacement, the two finite correction
bounds and the finite prolongation estimates. -/
theorem exists_uniform_local_physical_pair_series.{wS,wL} [CompactSpace M] [T2Space M]
    (g auxiliary : Reference.Draft.Metric n M) (A : BufferedScalarAtlas ι n M) :
    ∃ price : ℝ, 0 < price ∧ UniformLocalPhysicalSeriesConstruction.{u,v,wS,wL} g auxiliary A price := by
  obtain ⟨O, B₁, price, hprice, operator, low⟩ :=
    exists_moving_velocity_chart_price auxiliary A (criticalDim n)
  refine ⟨price, hprice, ?_⟩
  intro a project cb db hcb hdb
  obtain ⟨reserve, hr, hchord, hvalue⟩ := exists_projected_height_allowance
    (mul_nonneg (norm_nonneg project) hprice.le) hcb hdb
  refine ⟨reserve, hr, hchord, hvalue, ?_⟩
  intro B S L instL ρ hρ hreserve D analytic β hα hβ₀ hβ c s hs μ hμ hμ₁ cap
    start hc hp h1 ha href producer Fstar W velocity hstar hstart ops
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height
  let T := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let α := B.analyticCap c s hs analytic
  let A₀ := B.loss c s hs
  have hα' (r : ℕ) : 0 < α r :=
    lt_min (hα r) (unsmoothedTransferThreshold_spec T (B.block r)).1
  obtain ⟨H⟩ := exists_attained_local_run D α A₀ hα' ρ hρ start hc hp h1 ha href producer
  let stage := stageIndex H.entry
  let h := fun j ↦ D.amplitude (H.state j)
  let pos := fun j ↦ W (H.state j)
  let vel := fun j ↦ velocity (stage j) (H.state j) (H.state (j + 1))
  let F := fun j ↦ installedPosition Fstar (pos j) μ
  let U := fun j ↦ μ • vel j
  let t := fun j ↦ D.cost (stage j) * h j ^ (1 / 3 : ℝ)
  let op (j : ℕ) := Classical.choice (ops _ _ _ (H.edge j))
  have ps (j : ℕ) : pos (j + 1) = pos j + vel j := (op j).update
  have fs (j : ℕ) (x : M) : F (j + 1) x = F j x + U j x :=
    congrFun (installedPosition_step Fstar pos vel μ ps j) x
  have fzero : F 0 = installedPosition Fstar (W start) μ := by simp only [F, pos, H.initial]
  have smooth₀ : ContMDiff IM IV ∞ (F 0) := by
    rw [fzero]
    exact hstar.add ((show ContDiff ℝ ∞ (fun z : V ↦ μ • z) from
      contDiff_id.const_smul μ).contMDiff.comp hstart)
  have h0 : 0 < h 0 := by simpa only [h, H.initial] using hp
  have h₁ : h 0 < 1 := by simpa only [h, H.initial] using h1
  have hpos (j : ℕ) : 0 < h j := by
    rw [amplitude_closed_form h h0 H.next]
    exact Real.rpow_pos_of_pos h0 _
  have hsmall (j : ℕ) : h j ≤ 1 := by
    rw [amplitude_closed_form h h0 H.next]
    exact Real.rpow_le_one h0.le h₁.le (by positivity)
  have spec := localConstructionCap_spec α D.cost A₀ ρ hρ hα'
  have movement (r : ℕ) : h (H.entry r) ≤ movementThreshold (D.cost r) ρ hρ r :=
    (H.entrance r).2.2.2.1.trans (spec r).2.2.1
  have paid (r : ℕ) : A₀ r * h (H.entry r) ^ (1 / 64 : ℝ) ≤ 1 :=
    ((spec r).2.2.2 _ (H.entrance r).2.1 (H.entrance r).2.2.2.1).2
  have hout := outgoing_native_charts_of_physical_pair_edges g A B D analytic β hα c s hs μ hμ
    hρ H Fstar W velocity hstar hstart ops
  have residual := originalResidual_basis_of_outgoing_atlas g F T.chart T.maximal
    H.entry H.zero μ hμ h A₀ h0 h₁ H.next (fun _ ↦ le_max_left _ _) paid hout
  have jets := chart_jets_of_moving_velocity A.chart A.smoothChart A.observationBody
    (fun i ↦ (A.compact_observationBody i).isClosed) A.observationBody_subset_source
    U s μ hμ.le H.entry H.strict H.zero h D.cost β hpos hsmall D.cost_nonneg hβ₀ hβ
    (fun j x ↦ (op j).germs x)
  obtain ⟨ht, hblock, hsum, htotal⟩ := scheduled_movement_budget H.entry H.strict H.zero
    h D.cost h0 h₁ H.next D.cost_nonneg ρ hρ movement
  have fees := ambient_budgets_of_physical_chart_weights auxiliary hprice.le operator
    (show 0 ≤ ρ / 4 by positivity) (le_refl (price * (ρ / 4)))
    s.property.le hs hμ.le hμ₁ t ht hsum htotal U
    (low U s μ hμ.le stage h D.cost β hpos hsmall D.cost_nonneg (fun j x ↦ (op j).germs x))
  have hcharge : ‖project‖ * (price * (ρ / 4)) ≤ (‖project‖ * price) * reserve := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hρ, hreserve])
      (mul_nonneg (norm_nonneg _) hprice.le)
  have hlim := physicalSeries_embedding_of_derivative_budgets g auxiliary F U fs smooth₀
    t (movementQuota ρ) (fun r ↦ Finset.Ico (H.entry r) (H.entry (r + 1)))
    blockExponent blockExponent_zero blockExponent_succ ht (hasSum_movementQuota ρ).summable
    (scheduled_block_cover H.entry H.strict H.zero) hblock jets μ hμ h h0 h₁ H.next residual
    project _ _ fees.valueNonneg fees.derivativeSummable fees.valueSummable
    (mul_le_mul_of_nonneg_left fees.derivativeBudget (norm_nonneg project))
    (mul_le_mul_of_nonneg_left fees.valueBudget (norm_nonneg project)) fees.valueStep
    (by simpa only [fzero] using height) (hcharge.trans_lt hchord)
    ((mul_le_mul_of_nonneg_left hcharge (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hvalue)
    fees.derivativeStep
  refine ⟨H, ?_⟩
  change PrescribedMetricWitness g (fun x ↦ F 0 x + ∑' j, U j x) at hlim
  rw [fzero] at hlim
  exact hlim

/-- Select blocks with the prescribed source grade and charges and instantiate
the already priced endpoint on a fixed local state and low metric space. -/
theorem UniformLocalPhysicalSeriesConstruction.specialize
    {g auxiliary : Reference.Draft.Metric n M} {A : BufferedScalarAtlas ι n M} {price : ℝ}
    (allBlocks : UniformLocalPhysicalSeriesConstruction.{u,v,w,t} g auxiliary A price) :
    LocalPhysicalSeriesConstruction S L g auxiliary A price := by
  intro a project cb db hcb hdb
  obtain ⟨radius, hr, hc, hd, serve⟩ := allBlocks project hcb hdb
  refine ⟨radius, hr, hc, hd, ?_⟩
  intro m ε R Q hε hm
  obtain ⟨B, selected⟩ := exists_physical_transfer_blocks A m ε R Q hε hm
  exact ⟨B, selected, serve B S L⟩

/-- Choose the endpoint price for a fixed state type and low metric space. -/
theorem exists_local_physical_pair_series [CompactSpace M] [T2Space M]
    (g auxiliary : Reference.Draft.Metric n M) (A : BufferedScalarAtlas ι n M) :
    ∃ price : ℝ, 0 < price ∧ LocalPhysicalSeriesConstruction S L g auxiliary A price := by
  obtain ⟨price, hprice, works⟩ := exists_uniform_local_physical_pair_series.{u,v,w,t} g auxiliary A
  exact ⟨price, hprice, UniformLocalPhysicalSeriesConstruction.specialize (S := S) (L := L) works⟩

/-- For an arbitrary compact smooth source choose the finite physical atlas
as well. Its cutoffs have absolute value at most one, so the same atlas is
available to the higher-grade finite-exit estimates. -/
theorem exists_atlas_uniform_local_physical_pair_series.{wS,wL} [CompactSpace M] [T2Space M]
    (g auxiliary : Reference.Draft.Metric n M) :
    ∃ (I : Finset M) (A : BufferedScalarAtlas I n M) (price : ℝ),
      (∀ i z, |A.cutoff i z| ≤ 1) ∧ 0 < price ∧
        UniformLocalPhysicalSeriesConstruction.{u,u,wS,wL} g auxiliary A price := by
  obtain ⟨I, A, cutoff⟩ := exists_unit_bufferedScalarAtlas (n := n) (M := M)
  obtain ⟨price, hprice, works⟩ := exists_uniform_local_physical_pair_series.{u,u,wS,wL} g auxiliary A
  exact ⟨I, A, price, cutoff, hprice, works⟩

/-- The fixed-space specialization with an automatically chosen buffered atlas. -/
theorem exists_atlas_local_physical_pair_series [CompactSpace M] [T2Space M]
    (g auxiliary : Reference.Draft.Metric n M) :
    ∃ (I : Finset M) (A : BufferedScalarAtlas I n M) (price : ℝ),
      (∀ i z, |A.cutoff i z| ≤ 1) ∧ 0 < price ∧
        LocalPhysicalSeriesConstruction S L g auxiliary A price := by
  obtain ⟨I, A, price, cutoff, hprice, works⟩ :=
    exists_atlas_uniform_local_physical_pair_series.{u,w,t} g auxiliary
  exact ⟨I, A, price, cutoff, hprice,
    UniformLocalPhysicalSeriesConstruction.specialize (S := S) (L := L) works⟩

end Physical

end CriticalEmbedding.Endpoint
