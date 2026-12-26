import CriticalEmbedding.Coefficients.NativeComparisonPrices

/-! The scalar flight-loss conditions depend only on the physical feedback parameters. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Convergence

variable {n : ℕ}

/-- The displacement test accepts the quantitative interpolation interval;
the original two-band test remains available with its original loss. -/
def materialWindowLoss {n stage : ℕ} (interpolation : Bool)
    (par : PhysicalFeedbackParameters n stage) (band loss : ℝ) : Prop :=
  if interpolation then sampledFeedbackBand true par (band-2*par.β-2*loss)
  else loss≤2*par.η

theorem materialWindowLoss.band {n stage : ℕ} {interpolation : Bool}
    (par : PhysicalFeedbackParameters n stage) {band loss : ℝ}
    (choice : band=blockExponent stage ∨ band=blockExponent stage+2*par.β)
    (paid : materialWindowLoss interpolation par band loss) :
    sampledFeedbackBand true par (band-2*par.β-2*loss) := by
  cases interpolation with
  | false => exact gaussian_flight_exponent par choice paid
  | true => exact paid

theorem physical_fixed_flight_loss {stage:ℕ} (par:PhysicalFeedbackParameters n stage) :
    let loss:=blockExponent stage/640-par.β
    par.η≤loss ∧ materialWindowLoss true par (blockExponent stage) loss ∧
      blockExponent stage/2-par.β-loss=blockExponent stage/2-blockExponent stage/640 := by
  intro loss
  have nβ:0≤2*(n:ℝ)*par.β:=mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le
  have det:=par.determinant_loss
  dsimp only [physicalFeedbackMargin] at det
  refine ⟨?_,?_,?_⟩
  · dsimp only [loss]
    linarith only [det,nβ,par.fine_width,blockExponent_pos stage]
  · change blockExponent stage-blockExponent stage/256≤blockExponent stage-2*par.β-2*loss
    dsimp only [loss]
    linarith only [blockExponent_pos stage]
  · dsimp only [loss]
    ring

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
