import CriticalEmbedding.Convergence.PhysicalFiniteContinuation

/-!
# One entrance allowance before the physical scale is chosen

The finite atlas fixes one physical buffer radius.  Its native realizations
all retain that radius and the elected numerical transition prices.  The
joint moment constant and the two propagation thresholds now use explicit
formulas; equality of radii therefore gives equality of these thresholds.

This is stronger than selecting a positive threshold separately at each
scale.  The allowance below is fixed before the chart origins, physical
scale, slope, installed reference or any later operation is supplied.
-/

noncomputable section

open Manifold Bundle Set Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Smoothing Installation Correction.Phase1

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

/-- An arbitrary representative used only to write the numerical radius
price. All of its thresholds are equal to those of every native realization. -/
private def thresholdAtlas (A : BufferedScalarAtlas ι n M) : TransferAtlas n M ι :=
  TransferAtlas.ofBufferedScalarAtlas A (fun _ ↦ 0) ⟨1, zero_lt_one⟩ le_rfl

theorem native_transferMomentPrice_eq (A : BufferedScalarAtlas ι n M) (b : TransferBlock)
    (c d : ι → X) (s t : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (ht : (t : ℝ) ≤ 1) :
    transferMomentPrice (TransferAtlas.ofBufferedScalarAtlas A c s hs) b =
      transferMomentPrice (TransferAtlas.ofBufferedScalarAtlas A d t ht) b := rfl

theorem native_unsmoothedThreshold_eq (A : BufferedScalarAtlas ι n M) (b : TransferBlock)
    (c d : ι → X) (s t : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (ht : (t : ℝ) ≤ 1) :
    unsmoothedTransferThreshold (TransferAtlas.ofBufferedScalarAtlas A c s hs) b =
      unsmoothedTransferThreshold (TransferAtlas.ofBufferedScalarAtlas A d t ht) b :=
  unsmoothedTransferThreshold_of_radius _ b _ rfl

theorem native_classThreshold_eq (A : BufferedScalarAtlas ι n M) (b : TransferBlock)
    (c d : ι → X) (s t : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (ht : (t : ℝ) ≤ 1) :
    classPropagationThreshold (TransferAtlas.ofBufferedScalarAtlas A c s hs) b =
      classPropagationThreshold (TransferAtlas.ofBufferedScalarAtlas A d t ht) b :=
  classPropagationThreshold_of_radius _ b _ rfl

theorem native_exitThreshold_eq (A : BufferedScalarAtlas ι n M) (b : TransferBlock)
    (c d : ι → X) (s t : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (ht : (t : ℝ) ≤ 1) :
    physicalExitThreshold (TransferAtlas.ofBufferedScalarAtlas A c s hs) b =
      physicalExitThreshold (TransferAtlas.ofBufferedScalarAtlas A d t ht) b :=
  physicalExitThreshold_of_radius _ b _ rfl

/-- The four actual entrance requirements use a single allowance. The
finite-return producer supplies `analytic`; none of the other terms involves
the installed map or its high derivatives. -/
def physicalUniformThreshold (A : BufferedScalarAtlas ι n M) (b : ℕ → TransferBlock)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (r : ℕ) : ℝ :=
  min (analytic r) (min (movementThreshold (b r).velocityPrice ρ hρ r)
    (min (classPropagationThreshold (thresholdAtlas A) (b r))
      (physicalExitThreshold (thresholdAtlas A) (b r))))

theorem physicalUniformThreshold_spec (A : BufferedScalarAtlas ι n M) (b : ℕ → TransferBlock)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ r, 0 < analytic r) (r : ℕ) :
    0 < physicalUniformThreshold A b analytic ρ hρ r ∧
      physicalUniformThreshold A b analytic ρ hρ r < 1 ∧
      physicalUniformThreshold A b analytic ρ hρ r ≤ analytic r ∧
      physicalUniformThreshold A b analytic ρ hρ r ≤ movementThreshold (b r).velocityPrice ρ hρ r := by
  have positive := lt_min (ha r) (lt_min (movementThreshold_spec (b r).velocityPrice ρ hρ r).1
    (lt_min (classPropagationThreshold_spec (thresholdAtlas A) (b r)).1
      (physicalExitThreshold_pos (thresholdAtlas A) (b r))))
  have movement : physicalUniformThreshold A b analytic ρ hρ r ≤
      movementThreshold (b r).velocityPrice ρ hρ r := (min_le_right _ _).trans (min_le_left _ _)
  exact ⟨positive, movement.trans_lt (movementThreshold_spec (b r).velocityPrice ρ hρ r).2.1,
    min_le_left _ _, movement⟩

/-- One and the same selected scalar pays the current class and the higher
exit estimate in every native recentering and dilation of the atlas. -/
theorem physicalUniformThreshold_native (A : BufferedScalarAtlas ι n M) (b : ℕ → TransferBlock)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (c : ι → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (r : ℕ) :
    physicalUniformThreshold A b analytic ρ hρ r ≤
        classPropagationThreshold (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) ∧
      physicalUniformThreshold A b analytic ρ hρ r ≤
        physicalExitThreshold (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) := by
  have hc := classPropagationThreshold_of_radius (thresholdAtlas A) (b r)
    (TransferAtlas.ofBufferedScalarAtlas A c s hs) rfl
  have he := physicalExitThreshold_of_radius (thresholdAtlas A) (b r)
    (TransferAtlas.ofBufferedScalarAtlas A c s hs) rfl
  rw [← hc, ← he]
  exact ⟨((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩

/-- This allowance pays the entire geometric movement series of a block,
not merely its first step. -/
theorem physicalUniformThreshold_movement (A : BufferedScalarAtlas ι n M) (b : ℕ → TransferBlock)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ r, 0 < analytic r)
    (r : ℕ) {h : ℝ} (hh : 0 < h) (ht : h ≤ physicalUniformThreshold A b analytic ρ hρ r) :
    (b r).velocityPrice * h ^ (1 / 3 : ℝ) /
      (1 - h ^ ((1 / 3 : ℝ) * (65 / 32 - 1))) ≤ movementQuota ρ r :=
  (movementThreshold_spec (b r).velocityPrice ρ hρ r).2.2 h hh
    (ht.trans (physicalUniformThreshold_spec A b analytic ρ hρ ha r).2.2.2)

/-- The actual smoothing tube stays inside the same fixed buffer at every
allowed incoming width, independently of the scale and the input map. -/
theorem physicalUniformThreshold_buffer (A : BufferedScalarAtlas ι n M) (b : ℕ → TransferBlock)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (r : ℕ) {h u : ℝ}
    (hh : 0 < h) (ht : h ≤ physicalUniformThreshold A b analytic ρ hρ r)
    (hu : 0 < u) (hu1 : u ≤ 1) :
    0 < u * h ^ (b r).ε ∧ u * h ^ (b r).ε ≤ 1 ∧ 2 * (u * h ^ (b r).ε) ≤ A.radius := by
  have paid := (physicalUniformThreshold_native A b analytic ρ hρ
    (fun _ ↦ 0) ⟨1, zero_lt_one⟩ le_rfl r).2
  exact (coupledMomentWidth_spec A.radius_pos (b r).ε_pos).2.2 h u hh
    ((ht.trans paid).trans (min_le_right _ _)) hu hu1

/-- The initial amplitude is selected before any physical scale, slope or
installed map. The installation must realize this actual original-metric
tolerance; shrinking a radius is not used to pay its zeroth-order deficit. -/
def physicalInitialAmplitude (A : BufferedScalarAtlas ι n M) (b : ℕ → TransferBlock)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) : ℝ :=
  min (1 / 2) (physicalUniformThreshold A b analytic ρ hρ 0)

theorem physicalInitialAmplitude_spec (A : BufferedScalarAtlas ι n M) (b : ℕ → TransferBlock)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ r, 0 < analytic r) :
    0 < physicalInitialAmplitude A b analytic ρ hρ ∧
      physicalInitialAmplitude A b analytic ρ hρ ≤ 1 / 2 ∧
      physicalInitialAmplitude A b analytic ρ hρ ≤ physicalUniformThreshold A b analytic ρ hρ 0 :=
  ⟨lt_min (by norm_num) (physicalUniformThreshold_spec A b analytic ρ hρ ha 0).1,
    min_le_left _ _, min_le_right _ _⟩

/-- Later block prices and source allowances may be booked after the
reference is attained. Agreement at block zero leaves the preinstalled
initial amplitude exactly unchanged. -/
theorem physicalInitialAmplitude_initial_congr (A : BufferedScalarAtlas ι n M)
    (b b' : ℕ → TransferBlock) (analytic analytic' : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hb : b 0 = b' 0) (ha : analytic 0 = analytic' 0) :
    physicalInitialAmplitude A b analytic ρ hρ = physicalInitialAmplitude A b' analytic' ρ hρ := by
  simp only [physicalInitialAmplitude, physicalUniformThreshold, hb, ha]

/-- All finite-continuation fields use the uniformly prepaid threshold.
The one-operation existence input only requires its own analytic cap. -/
theorem physicalContinuation_at_uniform_threshold
    (A : BufferedScalarAtlas ι n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (b : ℕ → TransferBlock) (analytic β : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (grades : ∀ r, (b r).grade = Checks.outputGrade (blockExponent r))
    (heps : ∀ r, (b r).ε = blockExponent r / 2048)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (c : ι → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1)
    (g : MetricData) (Fstar : M → Y) (hstar : ContMDiff IM IY ∞ Fstar) (σ : ℝ) (hσ : σ ≠ 0)
    (observe : ∀ r a z, z ∈ A.observationSet c s a →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) (b (r + 1)).grade
        (A.nativeCharts c s a) z)
    (produce : ∀ r (p : PhysicalIterationState (n := n) (M := M)),
      PhysicalIterationStandard A c s hs b g Fstar σ r p → p.amplitude ≤ analytic r →
      ‖p.low A c s‖ < ρ → ∃ U : M → Y, ContMDiff IM IY ∞ U ∧
        (∀ x, ‖U x‖ ≤ (b r).velocityPrice * p.amplitude ^ (2 / 5 : ℝ)) ∧
        ∀ a, ∀ z ∈ A.observationSet c s a,
          ExitCorrectionAt (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) (b (r + 1)).grade
            g Fstar p.position U σ p.amplitude p.width
              (p.amplitude ^ (blockExponent r + 2 * β r)) (A.nativeCharts c s a) z) :
    let threshold := physicalUniformThreshold A b analytic ρ hρ
    FiniteCorrectionContinuation (PhysicalFiniteStep A c s hs b g Fstar σ β threshold ρ)
      (PhysicalIterationStandard A c s hs b g Fstar σ) PhysicalIterationState.amplitude
      (PhysicalIterationState.low A c s) (fun r ↦ (b r).velocityPrice) threshold
      (physicalIterationResidual A c s hs b g Fstar σ) (physicalIterationPlacement A c s hs b) 0 ρ := by
  intro threshold
  exact physicalFiniteContinuation_of_corrections A c s hs b g Fstar σ hA hstar hσ grades heps
    β threshold ρ hρ hβ₀ hβ
    (fun r ↦ (physicalUniformThreshold_native A b analytic ρ hρ c s hs r).1)
    (fun r ↦ (physicalUniformThreshold_native A b analytic ρ hρ c s hs r).2) observe
    (fun r p hp ht near ↦ produce r p hp (ht.trans (min_le_left _ _)) near)

#print axioms native_unsmoothedThreshold_eq
#print axioms native_classThreshold_eq
#print axioms physicalUniformThreshold_spec
#print axioms physicalUniformThreshold_native
#print axioms physicalInitialAmplitude_spec
#print axioms physicalContinuation_at_uniform_threshold

end CriticalEmbedding.Convergence
end
