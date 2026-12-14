import CriticalEmbedding.Feedback.RecordedPacketContinuation
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows

/-!
# Keep the installed first packet and prescribe the later exponents

A change of the initial exponent could change the width stored in the
first output. Instead the initial exponent stays fixed, and the new
schedule governs only strictly positive stages. The transferred trace
below ends at the first output.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing Installation Correction.Phase1

variable {n : ℕ} (P : ∀ r, PhysicalFeedbackParameters n r) (tail : ℕ → ℝ)

/-- The first edge uses its own physical width. -/
def packetRunSlope (r : ℕ) : ℝ := if r = 0 then (P 0).β else tail r

theorem packetRunSlope_zero : packetRunSlope P tail 0 = (P 0).β := rfl

theorem packetRunSlope_positive {r : ℕ} (pos : 0 < r) : packetRunSlope P tail r = tail r :=
  if_neg pos.ne'

theorem packetRunSlope_bounds
    (later : ∀ r, 0 < tail r ∧ 2*tail r ≤ blockExponent r/4096) :
    (∀ r, 0 ≤ packetRunSlope P tail r) ∧
    (∀ r, 2*packetRunSlope P tail r ≤ blockExponent r/4096) := by
  constructor
  · intro r
    cases r with
    | zero => exact (P 0).beta_pos.le
    | succ r => exact (later (r+1)).1.le
  · intro r
    cases r with
    | zero => exact (P 0).fine_width
    | succ r => exact (later (r+1)).2

variable {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]

/-- The same family, displacement, raw edge, two exit tests and cap
test give an executed first exit for the new sequence of slopes. -/
theorem packetRunSlope_first
    {atlas : BufferedScalarAtlas idx n M} {centers : idx → CriticalEmbedding.E n}
    {s : {v : ℝ // 0 < v}} {small : (s:ℝ) ≤ 1} {blocks : ℕ → TransferBlock}
    {g : Reference.Draft.Metric n M} {F : M → CriticalEmbedding.E (criticalDim n)}
    {σ guard : ℝ} {cap : ℕ → ℝ} {start first : PhysicalIterationState (n:=n) (M:=M)}
    {family : QuarticPacketFamily n M}
    (priced : PricedPacketFamily atlas centers s small blocks g F σ 0 (P 0).β start family)
    (movement : start.move first = family.displacement (Real.sqrt start.amplitude)) :
    let old := finiteExitSystem atlas centers s small blocks g F σ (fun r ↦ (P r).β) cap guard
    let run := finiteExitSystem atlas centers s small blocks g F σ (packetRunSlope P tail) cap guard
    let packet := ExecutedPacketFamily atlas centers s small blocks g F σ (packetRunSlope P tail)
    old.raw 0 start first →
    passesNextGrade (old.residual 0) (old.placement 0) old.amplitude (cap 1) first →
    PricedPacketFamily atlas centers s small blocks g F σ 0 (packetRunSlope P tail 0) start family ∧
      start.move first = family.displacement (Real.sqrt start.amplitude) ∧
      packet 0 start first ∧ run.raw 0 start first ∧
      passesNextGrade (run.residual 0) (run.placement 0) run.amplitude (cap 1) first ∧
      run.Reached packet start 1 first := by
  intro old run packet edge passed
  have operation : PhysicalFiniteStep atlas centers s small blocks g F σ
      (fun r ↦ (P r).β) cap guard 0 start first := edge
  have kept : run.raw 0 start first :=
    ⟨operation.input,operation.entry,operation.low,operation.amplitude,operation.exponent,
      operation.value,operation.correction⟩
  have saved : packet 0 start first := ⟨family,priced,movement⟩
  exact ⟨priced,movement,saved,kept,passed,
    LocalCorrectionSystem.Reached.exit .initial kept saved passed.1 passed.2.1⟩

#print axioms packetRunSlope_zero
#print axioms packetRunSlope_positive
#print axioms packetRunSlope_bounds
#print axioms packetRunSlope_first

end CriticalEmbedding.Endpoint
end
