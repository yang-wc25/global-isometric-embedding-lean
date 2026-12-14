import CriticalEmbedding.Convergence.PhysicalFeedbackWindows

/-!
# The radial material width on the incoming physical state

The observer enlarged by the fixed radial factor fits the smoothing
kernel. Its two sampling bands use the same loss, including at stages
reached by repeating a step. All estimates are before any room choice.
-/

noncomputable section
open Function Set Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

variable {n r : ℕ}

/-- Use this loss with flight 32 to recover the purchased room length. -/
theorem PhysicalFeedbackParameters.radial_loss (P : PhysicalFeedbackParameters n r) :
    let loss := blockExponent r/640-P.β
    P.η ≤ loss ∧ 0 < blockExponent r/2-P.β-loss ∧
      blockExponent r/2-P.β-loss = blockExponent r/2-blockExponent r/640 := by
  intro loss
  have determinant := P.determinant_loss
  have cost : 0 ≤ 2*(n:ℝ)*P.β :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) P.beta_pos.le
  unfold physicalFeedbackMargin at determinant
  dsimp only [loss]
  exact ⟨by linarith only [cost,determinant,P.fine_width,blockExponent_pos r],
    by linarith only [blockExponent_pos r],by ring⟩

/-- The square root of either band, divided by the common observer
width, is small by the two sampling exponents. This also covers every
intermediate offset of the material density. -/
theorem PhysicalFeedbackParameters.radial_band_ratio (P : PhysicalFeedbackParameters n r)
    {a : ℝ} (pos : 0 < a) (small : a ≤ 1) {v : ℝ}
    (band : v = blockExponent r ∨ v = blockExponent r+2*P.β) :
    let w := 33*a^(blockExponent r/2-blockExponent r/640)/128
    ∀ d : ℝ, d ≤ Real.sqrt (a^v) → d/w ≤ (128/33)*a^(P.β+P.η) := by
  intro w d upper
  have lower : blockExponent r ≤ v := by
    rcases band with eq | eq
    · exact eq.ge
    · rw [eq]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) P.beta_pos.le)
  have power : d ≤ a^((P.β+P.η)+(blockExponent r/2-blockExponent r/640)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul pos.le] at upper
    exact upper.trans (Real.rpow_le_rpow_of_exponent_ge pos small
      (by linarith only [lower,P.radial_loss.1]))
  have wp : 0 < w := div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos pos _)) (by norm_num)
  apply (div_le_iff₀ wp).mpr
  rw [Real.rpow_add pos] at power
  dsimp only [w]
  exact power.trans_eq (by ring)

variable {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]
  {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
  {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {blocks : ℕ → TransferBlock}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {σ : ℝ} {p : PhysicalIterationState (n:=n) (M:=M)}

/-- The lower estimate pays the material density tests. The upper
estimate admits the actual width to the smoothing jet table. -/
theorem PhysicalIterationStandard.radial_observer_width
    (std : PhysicalIterationStandard ag c s hs blocks g Fstar σ r p)
    (exp : (blocks r).ε = blockExponent r/2048) (P : PhysicalFeedbackParameters n r) :
    let w := 33*p.amplitude^(blockExponent r/2-blockExponent r/640)/128
    (1+32)*p.amplitude^(blockExponent r/2-P.β-P.η)/128 ≤ w ∧
      w ≤ p.width*p.amplitude^(blocks r).ε := by
  intro w
  have wide := Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le
    (show blockExponent r/2-blockExponent r/640 ≤ blockExponent r/2-P.β-P.η by
      linarith only [P.radial_loss.1])
  have gap := std.feedback_margin exp
  unfold physicalFeedbackMargin at gap
  have narrow := Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le
    (show p.incomingExponent+(blocks r).ε ≤ blockExponent r/2-blockExponent r/640 by
      linarith only [gap,blockExponent_pos r])
  dsimp only [w]
  constructor
  · linarith only [wide]
  · rw [PhysicalIterationState.width,← Real.rpow_add p.positive]
    have hp := Real.rpow_pos_of_pos p.positive (blockExponent r/2-blockExponent r/640)
    linarith only [narrow,hp]

end CriticalEmbedding.Convergence
end
