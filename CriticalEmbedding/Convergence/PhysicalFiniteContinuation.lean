import CriticalEmbedding.Convergence.PhysicalLowNeighbourhood
import CriticalEmbedding.Convergence.PhysicalExitUpgrade

/-!
# The finite physical return produces the global continuation interface

A state stores the smooth accumulated displacement, its actual amplitude,
and the exponent of its inherited width.  The low space is the genuine
compact-chart C³ space.  Both exit measurements are the supremum of the
actual original-metric and position jets of this same state.

Only the existence of one finite correction remains an analytic input.
Its witness supplies a value estimate and the paired comparison/velocity
estimate on the fixed observation supports.  Current-grade propagation,
movement prices, finite-prolongation estimates, and the next-grade upgrade
are all proved below from that witness.  In particular the input does not
contain an infinite continuation or independent higher-history estimates.
-/

noncomputable section

open Manifold Bundle Set Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Convergence

open Correction.Phase1 Installation Smoothing
set_option autoImplicit false

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

-- These are the existing operator-norm structures, recorded once before
-- elaborating the dependent chart tables below.
local instance : NormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ))

local instance : NormedSpace ℝ (ChartForm X) :=
  inferInstanceAs (NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ))

/-- The elected output grade pays the numerical margin used by the high
transfer, with its ceiling and the three extra derivatives retained. -/
theorem physicalOutputGrade_price (r : ℕ) :
    10000 ≤ blockExponent r * (Checks.outputGrade (blockExponent r) : ℝ) := by
  have hM : 10000 / blockExponent r ≤ (Checks.outputGrade (blockExponent r) : ℝ) := by
    have hc := Nat.le_ceil (10000 / blockExponent r)
    unfold Checks.outputGrade
    push_cast
    linarith
  have hh := (div_le_iff₀ (blockExponent_pos r)).mp hM
  nlinarith only [hh]

theorem physicalOutputGrade_mono (r : ℕ) :
    Checks.outputGrade (blockExponent r) ≤ Checks.outputGrade (blockExponent (r + 1)) := by
  have smaller : blockExponent (r + 1) ≤ blockExponent r := by
    rw [blockExponent_succ]
    linarith only [blockExponent_pos r]
  unfold Checks.outputGrade
  exact Nat.add_le_add_right (Nat.ceil_mono (div_le_div_of_nonneg_left
    (by norm_num : (0 : ℝ) ≤ 10000) (blockExponent_pos (r + 1)) smaller)) 3

/-- The atlas elects the partition and transition prices through the next
output grade, while the moment kernel retains the current grade.  Every
price here precedes chart origins, the material scale, and any input map. -/
theorem exists_physicalBlockFamily (A : BufferedScalarAtlas «ι» n M)
    (comparison velocity : ℕ → ℝ≥0) :
    ∃ b : ℕ → TransferBlock,
      (∀ r, (b r).grade = Checks.outputGrade (blockExponent r) ∧
        (b r).ε = blockExponent r / 2048 ∧ (b r).comparisonPrice = comparison r ∧
        (b r).velocityPrice = velocity r) ∧
      ∀ (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1),
        ∀ r a z, z ∈ A.observationSet c s a →
          ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r)
            (b (r + 1)).grade (A.nativeCharts c s a) z := by
  choose P T hP hT prices using fun r ↦
    A.exists_native_observation_prices (Checks.outputGrade (blockExponent (r + 1)) + 1)
  have margin (r : ℕ) : 4.88 ≤ (blockExponent r / 2048) *
      (Checks.outputGrade (blockExponent r) : ℝ) := by
    nlinarith only [physicalOutputGrade_price r]
  let b (r : ℕ) : TransferBlock :=
    ⟨Checks.outputGrade (blockExponent r), Fintype.card «ι», blockExponent r / 2048,
      div_pos (blockExponent_pos r) (by norm_num), margin r, ⟨P r, hP r⟩,
      ⟨T r, zero_le_one.trans (hT r)⟩, comparison r, velocity r⟩
  refine ⟨b, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro c s hs r a z hz
  have table := prices r c s hs a z hz
  exact ⟨Finset.card_le_univ _, fun i hi k hk ↦ (table i hi).1 k hk,
    fun i hi k hk hm ↦ (table i hi).2 k hk hm⟩

/-- Keep the block that was priced before the raw reference was built,
and select the later prices after that reference is available. Only that
first block's own geometric observation table is needed to preserve it. -/
theorem exists_physicalBlockFamily_with_first (A : BufferedScalarAtlas «ι» n M)
    (first : TransferBlock) (comparison velocity : ℕ → ℝ≥0)
    (firstGrade : first.grade = Checks.outputGrade (blockExponent 0))
    (firstExponent : first.ε = blockExponent 0 / 2048)
    (firstComparison : first.comparisonPrice = comparison 0)
    (firstVelocity : first.velocityPrice = velocity 0)
    (firstObservation : ∀ (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1),
      ∀ a z, z ∈ A.observationSet c s a →
        ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs) first
          (Checks.outputGrade (blockExponent 1)) (A.nativeCharts c s a) z) :
    ∃ b : ℕ → TransferBlock, b 0 = first ∧
      (∀ r, (b r).grade = Checks.outputGrade (blockExponent r) ∧
        (b r).ε = blockExponent r / 2048 ∧ (b r).comparisonPrice = comparison r ∧
        (b r).velocityPrice = velocity r) ∧
      ∀ (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1),
        ∀ r a z, z ∈ A.observationSet c s a →
          ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r)
            (b (r + 1)).grade (A.nativeCharts c s a) z := by
  obtain ⟨tail, numerical, observation⟩ := exists_physicalBlockFamily A comparison velocity
  let b (r : ℕ) : TransferBlock := if r = 0 then first else tail r
  have atNext (r : ℕ) : b (r + 1) = tail (r + 1) := by simp [b]
  have nextGrade (r : ℕ) : (b (r + 1)).grade = Checks.outputGrade (blockExponent (r + 1)) := by
    rw [atNext]
    exact (numerical (r + 1)).1
  refine ⟨b, by simp [b], ?_, ?_⟩
  · intro r
    by_cases hr : r = 0
    · subst r
      simpa only [b, if_pos rfl] using
        And.intro firstGrade ⟨firstExponent, firstComparison, firstVelocity⟩
    · simpa only [b, if_neg hr] using numerical r
  · intro c s hs r a z hz
    by_cases hr : r = 0
    · subst r
      rw [nextGrade]
      simpa only [b, if_pos rfl, zero_add] using firstObservation c s hs a z hz
    · simpa [b, hr] using
        observation c s hs r a z hz

/-- There are no future operations in a physical state. Its smooth map and
two real scales are finite data. Positive amplitudes below one include every
state obtained by the manuscript's update. -/
structure PhysicalIterationState where
  position : M → Y
  smooth : ContMDiff IM IY ∞ position
  amplitude : ℝ
  positive : 0 < amplitude
  small : amplitude < 1
  incomingExponent : ℝ
  nonnegativeExponent : 0 ≤ incomingExponent

namespace PhysicalIterationState

def width (p : PhysicalIterationState (n := n) (M := M)) : ℝ :=
  p.amplitude ^ p.incomingExponent

theorem width_pos (p : PhysicalIterationState (n := n) (M := M)) : 0 < p.width :=
  Real.rpow_pos_of_pos p.positive _

theorem width_le_one (p : PhysicalIterationState (n := n) (M := M)) : p.width ≤ 1 :=
  Real.rpow_le_one p.positive.le p.small.le p.nonnegativeExponent

def low (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : {v : ℝ // 0 < v})
    (p : PhysicalIterationState (n := n) (M := M)) : A.JetSpace c s 0 3 Y :=
  A.lowPosition c s p.position p.smooth

/-- The displacement is identified by its two actual endpoints. -/
def move (p q : PhysicalIterationState (n := n) (M := M)) : M → Y := q.position - p.position

theorem move_smooth (p q : PhysicalIterationState (n := n) (M := M)) :
    ContMDiff IM IY ∞ (move p q) := q.smooth.sub p.smooth

theorem install (p q : PhysicalIterationState (n := n) (M := M)) :
    q.position = p.position + move p q := by
  unfold move
  abel

def next (p : PhysicalIterationState (n := n) (M := M)) (r : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (U : M → Y) (hU : ContMDiff IM IY ∞ U) : PhysicalIterationState (n := n) (M := M) where
  position := p.position + U
  smooth := p.smooth.add hU
  amplitude := p.amplitude ^ (65 / 32 : ℝ)
  positive := Real.rpow_pos_of_pos p.positive _
  small := Real.rpow_lt_one p.positive.le p.small (by norm_num)
  incomingExponent := (blockExponent r + 2 * β) / (65 / 32 : ℝ)
  nonnegativeExponent := div_nonneg (by linarith only [blockExponent_pos r, hβ]) (by norm_num)

theorem next_move (p : PhysicalIterationState (n := n) (M := M)) (r : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (U : M → Y) (hU : ContMDiff IM IY ∞ U) : move p (p.next r β hβ U hU) = U := by
  change (p.position + U) - p.position = U
  abel

theorem next_width (p : PhysicalIterationState (n := n) (M := M)) (r : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (U : M → Y) (hU : ContMDiff IM IY ∞ U) :
    (p.next r β hβ U hU).width = p.amplitude ^ (blockExponent r + 2 * β) := carryWidth p.positive

def first (h : ℝ) (hp : 0 < h) (hs : h < 1) : PhysicalIterationState (n := n) (M := M) :=
  ⟨0, contMDiff_const, h, hp, hs, 0, le_rfl⟩

theorem first_low (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : {v : ℝ // 0 < v})
    (h : ℝ) (hp : 0 < h) (hs : h < 1) : (first h hp hs).low A c s = 0 :=
  A.lowPosition_zero c s contMDiff_const

end PhysicalIterationState

local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- The current class consists of actual tensor/position tables and the
inherited exponent's numerical bound. The two scale bounds are state data. -/
def PhysicalIterationStandard (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
    (g : MetricData) (Fstar : M → Y) (μ : ℝ) (r : ℕ)
    (p : PhysicalIterationState (n := n) (M := M)) : Prop :=
  StandardPhysicalClass (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) g Fstar p.position μ p.amplitude p.width ∧
    p.incomingExponent ≤ blockExponent r * ((64 / 129) * (1 + 1 / 4096))

def physicalIterationResidual (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
    (g : MetricData) (Fstar : M → Y) (μ : ℝ) (r : ℕ)
    (p : PhysicalIterationState (n := n) (M := M)) : ℝ :=
  physicalResidualMeasurement (TransferAtlas.ofBufferedScalarAtlas A c s hs) (A.observationSet c s) (b (r + 1)).grade
    g Fstar p.position μ p.amplitude p.width

def physicalIterationPlacement (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock) (r : ℕ)
    (p : PhysicalIterationState (n := n) (M := M)) : ℝ :=
  physicalPositionMeasurement (TransferAtlas.ofBufferedScalarAtlas A c s hs) (A.observationSet c s) (b (r + 1)).grade p.position p.width

/-- The raw relation contains the original finite correction's estimates,
and its actual local domain of definition. No output standard class, low
movement estimate, or exit estimate is stipulated here. -/
structure PhysicalFiniteStep (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
    (g : MetricData) (Fstar : M → Y) (μ : ℝ) (β threshold : ℕ → ℝ) (ρ : ℝ) (r : ℕ)
    (p q : PhysicalIterationState (n := n) (M := M)) : Prop where
  input : PhysicalIterationStandard A c s hs b g Fstar μ r p
  entry : p.amplitude ≤ threshold r
  low : ‖p.low A c s‖ < ρ
  amplitude : q.amplitude = p.amplitude ^ (65 / 32 : ℝ)
  exponent : q.incomingExponent = (blockExponent r + 2 * β r) / (65 / 32 : ℝ)
  value : ∀ x, ‖PhysicalIterationState.move p q x‖ ≤
    (b r).velocityPrice * p.amplitude ^ (2 / 5 : ℝ)
  correction : ∀ a, ∀ z ∈ A.observationSet c s a,
    ExitCorrectionAt (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) (b (r + 1)).grade g Fstar p.position (PhysicalIterationState.move p q)
      μ p.amplitude p.width q.width ((TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a) z

theorem ExitCorrectionAt.mono {A : TransferAtlas n M «ι»} {b : TransferBlock} {m k : ℕ}
    {g : MetricData} {Fstar W U : M → Y} {μ h u v : ℝ} {e : OpenPartialHomeomorph M X} {z : X}
    (corr : ExitCorrectionAt A b m g Fstar W U μ h u v e z) (hk : k ≤ m) :
    ExitCorrectionAt A b k g Fstar W U μ h u v e z :=
  ⟨fun i hi ↦ corr.1 i (hi.trans hk), fun i hi ↦ corr.2 i (by omega)⟩

namespace PhysicalFiniteStep

theorem outgoing {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : {v : ℝ // 0 < v}} {hs : (s : ℝ) ≤ 1} {b : ℕ → TransferBlock}
    {g : MetricData} {Fstar : M → Y} {μ : ℝ} {β threshold : ℕ → ℝ} {ρ : ℝ} {r : ℕ}
    {p q : PhysicalIterationState (n := n) (M := M)}
    (op : PhysicalFiniteStep A c s hs b g Fstar μ β threshold ρ r p q) :
    q.width = (p.amplitude : ℝ) ^ (blockExponent r + 2 * β r) := by
  unfold PhysicalIterationState.width
  rw [op.amplitude, op.exponent]
  exact carryWidth p.positive

/-- The output's full current-grade class is a theorem of the actual
comparison and velocity bounds. The exponent belongs to the same block. -/
theorem standard {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : {v : ℝ // 0 < v}} {hs : (s : ℝ) ≤ 1} {b : ℕ → TransferBlock}
    {g : MetricData} {Fstar : M → Y} {μ : ℝ} {β threshold : ℕ → ℝ} {ρ : ℝ} {r : ℕ}
    {p q : PhysicalIterationState (n := n) (M := M)}
    (hstar : ContMDiff IM IY ∞ Fstar) (hμ : μ ≠ 0)
    (heps : (b r).ε = blockExponent r / 2048) (hβ₀ : 0 ≤ β r)
    (hβ : 2 * β r ≤ blockExponent r / 4096) (hm : (b r).grade ≤ (b (r + 1)).grade)
    (thresholdClass : threshold r ≤ classPropagationThreshold (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r))
    (observe : ∀ a, ∀ z ∈ A.observationSet c s a,
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) (b (r + 1)).grade ((TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a) z)
    (op : PhysicalFiniteStep A c s hs b g Fstar μ β threshold ρ r p q) :
    PhysicalIterationStandard A c s hs b g Fstar μ r q := by
  have covers (a : «ι») : atlasTaylorWindow (TransferAtlas.ofBufferedScalarAtlas A c s hs).part (TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a (TransferAtlas.ofBufferedScalarAtlas A c s hs).radius ⊆ A.observationSet c s a :=
    subset_closure.trans (A.native_window_subset_cutoff c s hs a)
  have correction : ∀ a, ∀ z ∈ atlasTaylorWindow (TransferAtlas.ofBufferedScalarAtlas A c s hs).part (TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a (TransferAtlas.ofBufferedScalarAtlas A c s hs).radius,
      ExitCorrectionAt (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) (b r).grade g Fstar p.position (PhysicalIterationState.move p q)
        μ p.amplitude p.width (p.amplitude ^ (blockExponent r + 2 * β r)) ((TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a) z := by
    intro a z hz
    have h := (op.correction a z (covers a hz)).mono hm
    rwa [op.outgoing] at h
  have propagated := standardPhysicalClass_next (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) g Fstar p.position
    (PhysicalIterationState.move p q) hstar p.smooth (p.move_smooth q) hμ r heps p.positive
    (op.entry.trans thresholdClass) hβ₀ hβ p.nonnegativeExponent op.input.2 op.input.1
    (fun a z hz ↦ (observe a z (covers a hz)).current (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) hm) correction
  refine ⟨?_, ?_⟩
  · simpa only [← p.install q, ← op.amplitude, ← op.outgoing] using propagated
  · rw [op.exponent]
    exact previousExponentBound (Or.inl rfl) hβ

/-- The raw finite step pays its own low distance. Its velocity is exactly
the derivative of the endpoint difference, not a separate representative. -/
theorem priced {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : {v : ℝ // 0 < v}} {hs : (s : ℝ) ≤ 1} {b : ℕ → TransferBlock}
    {g : MetricData} {Fstar : M → Y} {μ : ℝ} {β threshold : ℕ → ℝ} {ρ : ℝ} {r : ℕ}
    {p q : PhysicalIterationState (n := n) (M := M)}
    (hstar : ContMDiff IM IY ∞ Fstar) (hμ : μ ≠ 0)
    (grades : ∀ j, (b j).grade = Checks.outputGrade (blockExponent j))
    (heps : (b r).ε = blockExponent r / 2048) (hβ₀ : 0 ≤ β r)
    (hβ : 2 * β r ≤ blockExponent r / 4096)
    (thresholdClass : threshold r ≤ classPropagationThreshold (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r))
    (observe : ∀ a, ∀ z ∈ A.observationSet c s a,
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) (b (r + 1)).grade ((TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a) z)
    (op : PhysicalFiniteStep A c s hs b g Fstar μ β threshold ρ r p q) :
    PricedBlockStep (PhysicalFiniteStep A c s hs b g Fstar μ β threshold ρ)
      (PhysicalIterationStandard A c s hs b g Fstar μ) PhysicalIterationState.amplitude
      (PhysicalIterationState.low A c s) (fun j ↦ (b j).velocityPrice) r p q := by
  have hm : (b r).grade ≤ (b (r + 1)).grade := by
    rw [grades r, grades (r + 1)]
    exact physicalOutputGrade_mono r
  have dest := op.standard hstar hμ heps hβ₀ hβ hm thresholdClass observe
  have velocity (a : «ι») (z : X) (hz : z ∈ A.observationSet c s a)
      (j : ℕ) (hj : j ≤ Checks.outputGrade (blockExponent (r + 1)) + 2) :
      (p.amplitude ^ (blockExponent r + 2 * β r)) ^ j *
        ‖iteratedFDeriv ℝ j (fderiv ℝ (PhysicalIterationState.move p q ∘ (A.nativeCharts c s a).symm)) z‖ ≤
          (b r).velocityPrice * p.amplitude ^ (2 / 5 : ℝ) := by
    rw [norm_iteratedFDeriv_fderiv]
    have h := (op.correction a z hz).2 j (by simpa only [grades] using hj)
    rwa [op.outgoing] at h
  exact A.pricedBlockStep_of_finite_velocity c s
    (PhysicalFiniteStep A c s hs b g Fstar μ β threshold ρ)
    (PhysicalIterationStandard A c s hs b g Fstar μ) PhysicalIterationState.amplitude
    PhysicalIterationState.position PhysicalIterationState.smooth (fun j ↦ (b j).velocityPrice)
    r p q op op.input dest op.amplitude (PhysicalIterationState.move p q) (p.move_smooth q)
    (p.install q) hβ₀ hβ p.positive p.small.le (b r).velocityPrice.property op.value velocity

/-- The protected low norm and the incoming standardized table produce all
the finite analytic inputs for the compact high-history estimate. -/
theorem exitOperation {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : {v : ℝ // 0 < v}} {hs : (s : ℝ) ≤ 1} {b : ℕ → TransferBlock}
    {g : MetricData} {Fstar : M → Y} {μ : ℝ} {β threshold : ℕ → ℝ} {ρ : ℝ} {r : ℕ}
    {p q : PhysicalIterationState (n := n) (M := M)} (hρ : 0 ≤ ρ)
    (observe : ∀ a, ∀ z ∈ A.observationSet c s a,
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) (b (r + 1)).grade ((TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a) z)
    (op : PhysicalFiniteStep A c s hs b g Fstar μ β threshold ρ r p q) :
    PhysicalExitOperation (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) (A.observationSet c s) r (b (r + 1)).grade g Fstar μ (β r) ρ
      PhysicalIterationState.position PhysicalIterationState.move PhysicalIterationState.amplitude
      PhysicalIterationState.width p q := by
  have low := (A.lowPosition_norm_le_iff c s p.position p.smooth hρ).mp op.low.le
  have window : ∀ a, ∀ k ≤ 3, ∀ z ∈ atlasTaylorWindow (TransferAtlas.ofBufferedScalarAtlas A c s hs).part (TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a (TransferAtlas.ofBufferedScalarAtlas A c s hs).radius,
      ‖iteratedFDeriv ℝ k (p.position ∘ ((TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a).symm) z‖ ≤ ρ := by
    intro a k hk z hz
    exact low a k hk z (A.native_window_subset_cutoff c s hs a (subset_closure hz))
  exact ⟨p.install q, p.move_smooth q, op.amplitude, op.outgoing,
    op.input.1.sourceTables (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r), op.input.1.exitLowClass (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) window,
    fun a z hz k hk ↦ low a (k + 1) (by omega) z hz, observe, op.correction⟩

end PhysicalFiniteStep

/-- A finite correction creates one priced successor of the very same
state. The analytic producer supplies only its actual smooth displacement. -/
private theorem physicalFiniteAdvance
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : {v : ℝ // 0 < v})
    (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock) (g : MetricData)
    (Fstar : M → Y) (μ : ℝ) (β threshold : ℕ → ℝ) (ρ : ℝ)
    (hstar : ContMDiff IM IY ∞ Fstar) (hμ : μ ≠ 0)
    (grades : ∀ j, (b j).grade = Checks.outputGrade (blockExponent j))
    (r : ℕ) (heps : (b r).ε = blockExponent r / 2048)
    (hβ₀ : 0 ≤ β r) (hβ : 2 * β r ≤ blockExponent r / 4096)
    (thresholdClass : threshold r ≤
      classPropagationThreshold (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r))
    (observe : ∀ (a : «ι») (z : X), z ∈ A.observationSet c s a →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r)
        (b (r + 1)).grade ((TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a) z)
    (p : PhysicalIterationState (n := n) (M := M))
    (hp : PhysicalIterationStandard A c s hs b g Fstar μ r p)
    (ht : p.amplitude ≤ threshold r) (near : ‖p.low A c s‖ < ρ)
    (produce : ∃ U : M → Y, ContMDiff IM IY ∞ U ∧
      (∀ x, ‖U x‖ ≤ (b r).velocityPrice * p.amplitude ^ (2 / 5 : ℝ)) ∧
      ∀ (a : «ι») (z : X), z ∈ A.observationSet c s a →
        ExitCorrectionAt (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r)
          (b (r + 1)).grade g Fstar p.position U μ p.amplitude p.width
          (p.amplitude ^ (blockExponent r + 2 * β r))
          ((TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a) z) :
    ∃ q, PricedBlockStep (PhysicalFiniteStep A c s hs b g Fstar μ β threshold ρ)
      (PhysicalIterationStandard A c s hs b g Fstar μ) PhysicalIterationState.amplitude
      (PhysicalIterationState.low A c s) (fun j ↦ (b j).velocityPrice) r p q := by
  obtain ⟨U, hU, value, correction⟩ := produce
  let q : PhysicalIterationState (n := n) (M := M) := p.next r (β r) hβ₀ U hU
  have move : PhysicalIterationState.move p q = U := p.next_move r (β r) hβ₀ U hU
  have out : q.width = p.amplitude ^ (blockExponent r + 2 * β r) :=
    p.next_width r (β r) hβ₀ U hU
  have op : PhysicalFiniteStep A c s hs b g Fstar μ β threshold ρ r p q :=
    ⟨hp, ht, near, rfl, rfl, by simpa only [move] using value,
      by simpa only [move, out] using correction⟩
  exact ⟨q, op.priced hstar hμ grades heps hβ₀ hβ thresholdClass observe⟩

/-- Higher prices are obtained from the attained finite history, with its
actual final outgoing width and original unsmoothed residual. -/
private theorem physicalFiniteHigher
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : {v : ℝ // 0 < v})
    (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock) (g : MetricData)
    (Fstar : M → Y) (μ : ℝ) (β threshold : ℕ → ℝ) (ρ : ℝ)
    (hA : ∀ i w, |A.cutoff i w| ≤ 1) (hstar : ContMDiff IM IY ∞ Fstar)
    (hμ : μ ≠ 0) (hρ : 0 ≤ ρ)
    (grades : ∀ j, (b j).grade = Checks.outputGrade (blockExponent j))
    (r : ℕ) (heps : (b r).ε = blockExponent r / 2048)
    (hβ₀ : 0 ≤ β r) (hβ : 2 * β r ≤ blockExponent r / 4096)
    (thresholdExit : threshold r ≤
      physicalExitThreshold (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r))
    (observe : ∀ (a : «ι») (z : X), z ∈ A.observationSet c s a →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r)
        (b (r + 1)).grade ((TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a) z)
    (start : PhysicalIterationState (n := n) (M := M))
    (entrance : BlockEntrance (PhysicalIterationStandard A c s hs b g Fstar μ)
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0 threshold ρ r start) :
    ∃ Cs Cn δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ {k : ℕ} {y z : State},
      Checks.Continuing
        (PricedBlockStep (PhysicalFiniteStep A c s hs b g Fstar μ β threshold ρ)
          (PhysicalIterationStandard A c s hs b g Fstar μ) PhysicalIterationState.amplitude
          (PhysicalIterationState.low A c s) (fun j ↦ (b j).velocityPrice) r)
        (passesNextGrade (physicalIterationResidual A c s hs b g Fstar μ r)
          (physicalIterationPlacement A c s hs b r) PhysicalIterationState.amplitude
          (threshold (r + 1))) start k y →
      PricedBlockStep (PhysicalFiniteStep A c s hs b g Fstar μ β threshold ρ)
        (PhysicalIterationStandard A c s hs b g Fstar μ) PhysicalIterationState.amplitude
        (PhysicalIterationState.low A c s) (fun j ↦ (b j).velocityPrice) r y z →
      physicalIterationResidual A c s hs b g Fstar μ r z ≤
        Cs * y.amplitude ^ (1 / 64 : ℝ) ∧
      physicalIterationPlacement A c s hs b r z ≤
        Cs * y.amplitude ^ δ + Cn * y.amplitude ^ κ := by
  have hm : (b r).grade ≤ (b (r + 1)).grade := by
    rw [grades r, grades (r + 1)]
    exact physicalOutputGrade_mono r
  have highgrade : 10000 ≤ blockExponent r * ((b r).grade : ℝ) := by
    rw [grades r]
    exact physicalOutputGrade_price r
  exact physicalExitMeasurements_higher (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r)
    (A.observationSet c s)
    (fun a ↦ ((TransferAtlas.ofBufferedScalarAtlas A c s hs).regular a).2.1)
    (fun a ↦ ((TransferAtlas.ofBufferedScalarAtlas A c s hs).regular a).2.2)
    (TransferAtlas.ofBufferedScalarAtlas_cutoff_le_one A hA c s hs)
    r (b (r + 1)).grade hm heps highgrade g Fstar hstar hμ hβ₀ hβ hρ
    PhysicalIterationState.position PhysicalIterationState.move PhysicalIterationState.amplitude
    PhysicalIterationState.width
    (PricedBlockStep (PhysicalFiniteStep A c s hs b g Fstar μ β threshold ρ)
      (PhysicalIterationStandard A c s hs b g Fstar μ) PhysicalIterationState.amplitude
      (PhysicalIterationState.low A c s) (fun j ↦ (b j).velocityPrice) r)
    (passesNextGrade (physicalIterationResidual A c s hs b g Fstar μ r)
      (physicalIterationPlacement A c s hs b r) PhysicalIterationState.amplitude
      (threshold (r + 1)))
    start start.smooth start.positive start.small (entrance.2.2.2.1.trans thresholdExit)
    start.nonnegativeExponent entrance.1.2 rfl
    (fun p q hop ↦ hop.1.exitOperation hρ observe)

/-- The two passing measurements upgrade the class of the same successor. -/
private theorem physicalFiniteUpgrade
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : {v : ℝ // 0 < v})
    (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock) (g : MetricData)
    (Fstar : M → Y) (μ : ℝ) (β threshold : ℕ → ℝ) (ρ : ℝ)
    (hstar : ContMDiff IM IY ∞ Fstar) (r : ℕ)
    (hβ : 2 * β r ≤ blockExponent r / 4096) (p q : State)
    (op : PhysicalFiniteStep A c s hs b g Fstar μ β threshold ρ r p q)
    (tensor : physicalIterationResidual A c s hs b g Fstar μ r q ≤ 1)
    (position : physicalIterationPlacement A c s hs b r q ≤ 1) :
    PhysicalIterationStandard A c s hs b g Fstar μ (r + 1) q := by
  refine ⟨standardPhysicalClass_of_cutoff_measurements
    (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b (r + 1)) g Fstar q.position
    hstar q.smooth μ q.amplitude q.width q.positive tensor position, ?_⟩
  rw [op.exponent]
  exact previousExponentBound (Or.inr rfl) hβ

/-- The concrete continuation protocol: every remaining analytic existence
request is for a single finite correction at an actual smooth state in the
protected low neighbourhood. All three scheduler fields are derived. -/
theorem physicalFiniteContinuation_of_corrections
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1)
    (b : ℕ → TransferBlock) (g : MetricData) (Fstar : M → Y) (μ : ℝ)
    (hA : ∀ i w, |A.cutoff i w| ≤ 1) (hstar : ContMDiff IM IY ∞ Fstar) (hμ : μ ≠ 0)
    (grades : ∀ r, (b r).grade = Checks.outputGrade (blockExponent r))
    (heps : ∀ r, (b r).ε = blockExponent r / 2048)
    (β threshold : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (thresholdClass : ∀ r, threshold r ≤ classPropagationThreshold (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r))
    (thresholdExit : ∀ r, threshold r ≤ physicalExitThreshold (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r))
    (observe : ∀ r a z, z ∈ A.observationSet c s a →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) (b (r + 1)).grade ((TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a) z)
    (produce : ∀ r (p : State), PhysicalIterationStandard A c s hs b g Fstar μ r p →
      p.amplitude ≤ threshold r → ‖p.low A c s‖ < ρ →
      ∃ U : M → Y, ContMDiff IM IY ∞ U ∧
        (∀ x, ‖U x‖ ≤ (b r).velocityPrice * p.amplitude ^ (2 / 5 : ℝ)) ∧
        ∀ a, ∀ z ∈ A.observationSet c s a,
          ExitCorrectionAt (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) (b (r + 1)).grade g Fstar p.position U μ p.amplitude p.width
            (p.amplitude ^ (blockExponent r + 2 * β r)) ((TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a) z) :
    FiniteCorrectionContinuation (PhysicalFiniteStep A c s hs b g Fstar μ β threshold ρ)
      (PhysicalIterationStandard A c s hs b g Fstar μ) PhysicalIterationState.amplitude
      (PhysicalIterationState.low A c s) (fun r ↦ (b r).velocityPrice) threshold
      (physicalIterationResidual A c s hs b g Fstar μ) (physicalIterationPlacement A c s hs b)
      0 ρ := by
  refine ⟨?_, ?_, ?_⟩
  · intro r p hp _ _ ht near
    change dist (0 : A.JetSpace c s 0 3 Y) (p.low A c s) < ρ at near
    have near' : ‖p.low A c s‖ < ρ := (dist_zero_left (p.low A c s)) ▸ near
    exact physicalFiniteAdvance A c s hs b g Fstar μ β threshold ρ hstar hμ grades r
      (heps r) (hβ₀ r) (hβ r) (thresholdClass r) (observe r) p hp ht near'
      (produce r p hp ht near')
  · intro r start entrance
    exact physicalFiniteHigher A c s hs b g Fstar μ β threshold ρ hA hstar hμ hρ.le grades r
      (heps r) (hβ₀ r) (hβ r) (thresholdExit r) (observe r) start entrance
  · intro r p q hop tensor position
    exact physicalFiniteUpgrade A c s hs b g Fstar μ β threshold ρ hstar r (hβ r)
      p q hop.1 tensor position

/-- The first genuine state has zero accumulated displacement and incoming
width one. Only the installed reference's actual finite residual table is
needed to start its tensor class. -/
theorem physicalIterationStandard_first
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1)
    (b : ℕ → TransferBlock) (g : MetricData) (Fstar : M → Y) (μ : ℝ)
    (hstar : ContMDiff IM IY ∞ Fstar)
    (h : ℝ) (hp : 0 < h) (hsmall : h < 1)
    (initialError : ∀ (a : «ι») (z : X),
      z ∈ atlasTaylorWindow (TransferAtlas.ofBufferedScalarAtlas A c s hs).part
        (TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a
        (TransferAtlas.ofBufferedScalarAtlas A c s hs).radius →
      ∀ (k : ℕ), k ≤ (b 0).grade → ‖iteratedFDeriv ℝ k
        (chartHistoryTensor (n := n) (M := M) g μ Fstar
          ((TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a) : X → ChartForm X) z‖ ≤ h) :
    PhysicalIterationStandard A c s hs b g Fstar μ 0 (PhysicalIterationState.first h hp hsmall) := by
  refine ⟨?_, ?_⟩
  · change StandardPhysicalClass (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b 0)
      g Fstar (0 : M → Y) μ h (h ^ (0 : ℝ))
    rw [Real.rpow_zero]
    have initial := standardPhysicalClass_initial (TransferAtlas.ofBufferedScalarAtlas A c s hs)
      (b 0) g Fstar hstar μ hp initialError
    have zeroMap : (fun _ : M ↦ (0 : Y)) = (0 : M → Y) := rfl
    rw [zeroMap] at initial
    exact initial
  · change (0 : ℝ) ≤ _
    exact mul_nonneg (blockExponent_pos 0).le (by norm_num)

#print axioms exists_physicalBlockFamily
#print axioms PhysicalFiniteStep.standard
#print axioms PhysicalFiniteStep.priced
#print axioms physicalFiniteContinuation_of_corrections
#print axioms physicalIterationStandard_first

end CriticalEmbedding.Convergence
end
