import CriticalEmbedding.Reference.C1Realization
import CriticalEmbedding.Feedback.RecordedPacketContinuation
import CriticalEmbedding.Endpoint.ManifoldCases

/-! Amplitude is nonincreasing along a recorded finite exit trajectory. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2UnconditionalGaussianEntrance

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1

universe u v

/-! ## Section 1: Monotonicity of Amplitude Along Reached States -/

/-- Every state reached from `start` along `finiteExitSystem` has amplitude at most
`start.amplitude`, because each `PhysicalFiniteStep` raises the amplitude (`∈ (0, 1)`)
to the exponent `65 / 32 ≥ 1`. -/
theorem reached_amplitude_le_initial {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {«ι» : Type v} [Fintype «ι»]
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → E n) (s : {r : ℝ // 0 < r})
    (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (Fstar : M → E (criticalDim n)) (σ : ℝ) (β cap : ℕ → ℝ) (ρ : ℝ)
    (record : ℕ → PhysicalIterationState (n := n) (M := M) →
      PhysicalIterationState (n := n) (M := M) → Prop)
    (start : PhysicalIterationState (n := n) (M := M)) :
    ∀ {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)},
      (finiteExitSystem A c s hs b g Fstar σ β cap ρ).Reached record start r p →
      p.amplitude ≤ start.amplitude := by
  intro r p hreach
  induction hreach with
  | initial => exact le_rfl
  | @step _ p _ _ hop _ ih =>
    have hstep : _ ≤ p.amplitude := by
      rw [hop.amplitude]
      exact (Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le (by norm_num)).trans
        (by rw [Real.rpow_one])
    exact hstep.trans ih
  | @exit _ p _ _ hop _ _ _ ih =>
    have hstep : _ ≤ p.amplitude := by
      rw [hop.amplitude]
      exact (Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le (by norm_num)).trans
        (by rw [Real.rpow_one])
    exact hstep.trans ih

end CriticalEmbedding.Feedback.Neon2UnconditionalGaussianEntrance
