import CriticalEmbedding.Endpoint.QuarticWeightEndpoint
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows

/-!
# Recovering the stage of an executed input from the physical scale

A repeated block and an exit have disjoint incoming exponent ranges.
Thus any recorded path ending at a state with an advancing input
certifies both exit inequalities for that state. This also applies to
a fixed prior charged edge without requiring uniqueness of its weights.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

namespace CriticalEmbedding.Convergence

open Endpoint Smoothing Installation Correction.Phase1

universe u v
variable {n : ℕ} {M : Type u} {idx : Type v}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]

variable {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
  {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {blocks : ℕ → TransferBlock}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {σ guard : ℝ} {cap : ℕ → ℝ} {t r : ℕ}

/-- The threshold is the lower endpoint of the advancing band.
Strict positivity of beta excludes that endpoint. -/
def PhysicalIterationState.previousBlock (resultState : PhysicalIterationState (n:=n) (M:=M)) (r : ℕ) : ℕ :=
  if blockExponent r * (64/129) < resultState.incomingExponent then r-1 else r

theorem PhysicalFiniteStep.input_bands
    {sourceState resultState : PhysicalIterationState (n:=n) (M:=M)}
    (sampling : (i : ℕ) → PhysicalFeedbackParameters n i)
    (step : PhysicalFiniteStep ag c s hs blocks g Fstar σ (fun i ↦ (sampling i).β)
      cap guard t sourceState resultState) :
    0 < resultState.incomingExponent ∧
    resultState.incomingExponent < blockExponent t * (64/129) ∧
    blockExponent (t+1) * (64/129) < resultState.incomingExponent := by
  rw [step.exponent,blockExponent_succ]
  have pos := blockExponent_pos t
  have extra := (sampling t).beta_pos
  have fine := (sampling t).fine_width
  exact ⟨by linarith only [pos,extra],by linarith only [pos,fine],by linarith only [extra]⟩

theorem PhysicalFiniteStep.input_index
    {sourceState resultState : PhysicalIterationState (n:=n) (M:=M)}
    (sampling : (i : ℕ) → PhysicalFeedbackParameters n i)
    (step : PhysicalFiniteStep ag c s hs blocks g Fstar σ (fun i ↦ (sampling i).β)
      cap guard t sourceState resultState)
    (whereAt : r = t ∨ r = t+1) :
    resultState.previousBlock r = t ∧ sourceState.amplitude = resultState.amplitude^(32/65:ℝ) ∧
    (r = t ↔ resultState.incomingExponent < blockExponent r * (64/129)) ∧
    (r = t+1 ↔ blockExponent r * (64/129) < resultState.incomingExponent) := by
  obtain ⟨_,same,advanced⟩ := PhysicalFiniteStep.input_bands sampling step
  have amplitude : sourceState.amplitude = resultState.amplitude^(32/65:ℝ) := by
    rw [step.amplitude,← Real.rpow_mul sourceState.positive.le,
      show (65/32:ℝ)*(32/65) = 1 by norm_num,Real.rpow_one]
  rcases whereAt with stay | exit
  · subst r
    have previous : resultState.previousBlock t = t := by
      unfold PhysicalIterationState.previousBlock
      rw [if_neg same.le.not_gt]
    exact ⟨previous,amplitude,⟨fun _ ↦ same,fun _ ↦ rfl⟩,
      ⟨fun h ↦ (Nat.ne_of_lt (Nat.lt_succ_self t) h).elim,fun h ↦ (same.le.not_gt h).elim⟩⟩
  · subst r
    have previous : resultState.previousBlock (t+1) = t := by
      unfold PhysicalIterationState.previousBlock
      rw [if_pos advanced,Nat.add_sub_cancel]
    exact ⟨previous,amplitude,
      ⟨fun h ↦ (Nat.ne_of_gt (Nat.lt_succ_self t) h).elim,fun h ↦ (advanced.le.not_gt h).elim⟩,
      ⟨fun _ ↦ advanced,fun _ ↦ rfl⟩⟩

/-- All candidate physical inputs with the prescribed successor agree
on their block and amplitude. Their positions and fees can differ. -/
theorem PhysicalFiniteStep.same_input_scale
    {sourceState resultState : PhysicalIterationState (n:=n) (M:=M)}
    (sampling : (i : ℕ) → PhysicalFeedbackParameters n i)
    (step : PhysicalFiniteStep ag c s hs blocks g Fstar σ (fun i ↦ (sampling i).β)
      cap guard t sourceState resultState)
    (whereAt : r = t ∨ r = t+1) {j : ℕ} {other : PhysicalIterationState (n:=n) (M:=M)}
    (second : PhysicalFiniteStep ag c s hs blocks g Fstar σ (fun i ↦ (sampling i).β) cap guard j other resultState)
    (otherAt : r = j ∨ r = j+1) :
    t = j ∧ sourceState.amplitude = other.amplitude := by
  have first := PhysicalFiniteStep.input_index sampling step whereAt
  have last := PhysicalFiniteStep.input_index sampling second otherAt
  exact ⟨first.1.symm.trans last.1,first.2.1.trans last.2.1.symm⟩

/-- An advancing price violation can retain the chosen predecessor and
its charged weights. Reading the reached path supplies both exit tests
on the fixed successor without replacing the charged edge. -/
theorem PhysicalFiniteStep.exit_tests_of_reached
    {sourceState resultState : PhysicalIterationState (n:=n) (M:=M)}
    (sampling : (i : ℕ) → PhysicalFeedbackParameters n i)
    (step : PhysicalFiniteStep ag c s hs blocks g Fstar σ (fun i ↦ (sampling i).β)
      cap guard t sourceState resultState)
    {record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
      PhysicalIterationState (n:=n) (M:=M) → Prop}
    {start : PhysicalIterationState (n:=n) (M:=M)} :
    let sys := finiteExitSystem ag c s hs blocks g Fstar σ (fun i ↦ (sampling i).β) cap guard
    sys.Reached record start (t+1) resultState → sys.residual t resultState ≤ 1 ∧ sys.placement t resultState ≤ 1 := by
  intro sys reached
  have detect (i : ℕ) (a : PhysicalIterationState (n:=n) (M:=M)) (path : sys.Reached record start i a) (pos : 0 < i)
      (large : blockExponent i * (64/129) < a.incomingExponent) :
      sys.residual (i-1) a ≤ 1 ∧ sys.placement (i-1) a ≤ 1 := by
    cases path with
    | initial => exact (Nat.lt_irrefl 0 pos).elim
    | step _ raw _ =>
      change PhysicalFiniteStep ag c s hs blocks g Fstar σ
        (fun j ↦ (sampling j).β) cap guard i _ a at raw
      have upper := (PhysicalFiniteStep.input_bands sampling raw).2.1
      exact (lt_asymm large upper).elim
    | exit _ _ _ residual placement => exact ⟨residual,placement⟩
  exact detect (t+1) resultState reached (Nat.succ_pos t) (PhysicalFiniteStep.input_bands sampling step).2.2

#print axioms PhysicalIterationState.previousBlock
#print axioms PhysicalFiniteStep.input_bands
#print axioms PhysicalFiniteStep.input_index
#print axioms PhysicalFiniteStep.same_input_scale
#print axioms PhysicalFiniteStep.exit_tests_of_reached

end CriticalEmbedding.Convergence
end
