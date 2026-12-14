import CriticalEmbedding.Feedback.PrimaryHermiteBudget
import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages
import CriticalEmbedding.Feedback.ActualTerminalClock

/-! Absolute prices of the two unentered visits. Each increment contains
one copy of its own clock and one copy of the whole prefix. The two
inverse factors are counted before comparing with the exit exponent. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Convergence
open scoped Classical BigOperators NNReal

variable {n k L : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

private theorem terminal_depth_gain (schedule : L = 2*nativeGridFeedbackDepth n k+1) :
    17/5+(1:ℝ)/160 < ((L-1:ℕ):ℝ)*(7*(blockExponent k/5120)) := by
  have slope := (nativeGridFeedbackDepth_spec n k).1
  unfold physicalFeedbackMargin at slope
  rw [schedule,Nat.add_sub_cancel]
  push_cast at slope ⊢
  linarith only [slope,blockExponent_le k]

/-- Even charging the entire spectral reserve leaves an absolute
exponent above 17/5 on the very same purchased Hermite schedule. -/
theorem RegisteredHermiteBudget.terminal_late_gap
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J dim a material degree : ℕ}
    {par : PhysicalFeedbackParameters n k} {power : Pos}
    (paid : RegisteredHermiteBudget ids 7 J L par dim power a material degree)
    (schedule : L = 2*nativeGridFeedbackDepth n k+1) :
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
      (fun _ => power)) : ℝ)
    let γ := registeredTerminalLateExponent par L
    17/5 < γ-4*C*(par.β+par.η) ∧ 17/5 < γ := by
  intro C γ
  let K := registeredPrimaryReserve ids 7 J L
  have loss : (K:ℝ)*par.β + ((L+1:ℕ):ℝ)*par.η + 4*C*(par.β+par.η) ≤ 1/160 :=
    paid.2.2.2.2.2 (L+1) le_rfl
  have spatial : 0 ≤ (K:ℝ)*par.β := mul_nonneg (Nat.cast_nonneg _) par.beta_pos.le
  have count : 0 ≤ 4*C*(par.β+par.η) :=
    mul_nonneg (mul_nonneg (by norm_num) (NNReal.coe_nonneg _))
      (add_nonneg par.beta_pos.le par.eta_pos.le)
  have gap : 17/5 < γ-4*C*(par.β+par.η) := by
    unfold γ registeredTerminalLateExponent
    linarith only [terminal_depth_gain schedule,loss,spatial]
  exact ⟨gap,gap.trans_le (sub_le_self _ count)⟩

/-- The first prices and all recurrence coefficients are fixed at
amplitude one. The last two terms retain their full number of gains. -/
theorem registered_terminal_late_pair (par : PhysicalFeedbackParameters n k)
    (positive : 1 ≤ L) (fee solution : Fin (L+1) → ℝ)
    (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial : ℝ) (start : 0 ≤ initial) :
    let gain := 7*(blockExponent k/5120)
    let unit := registeredFineValues fee 1 par.η gain initial
    let base := ∑ i, solution i*unit i.val
    0 ≤ base ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    let vals := registeredFineValues fee h par.η gain initial
    let term := fun i => solution i*h^(-par.η)*vals i.val
    (∀ i, 0 ≤ term i) ∧ ∀ i : Fin (L+1), L-1 ≤ i.val →
      (∑ j, term j)*term i ≤ base^2*h^(registeredTerminalLateExponent par L) :=
  registered_terminal_prefix_pair par L positive fee solution nf ns initial start

/-- Cancel the physical cube of the original clock before taking the
quadratic product. The upper bound on the actual amplitude is the
preselected mass times intensity. No positive lower bound is needed. -/
theorem registered_terminal_late_charge (par : PhysicalFeedbackParameters n k)
    (positive : 1 ≤ L) (fee solution : Fin (L+1) → ℝ)
    (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial : ℝ) (start : 0 ≤ initial)
    (mass intensity : ℝ≥0) (overlapCap : ℝ) {velocity : ℝ} (vn : 0 ≤ velocity) :
    let gain := 7*(blockExponent k/5120)
    let unit := registeredFineValues fee 1 par.η gain initial
    let base := ∑ i, solution i*unit i.val
    let radius := ((mass*intensity:ℝ≥0):ℝ)
    let cap := (radius*overlapCap*velocity)^2*base^2
    0 ≤ cap ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ mag : ℝ, 0 ≤ mag → mag ≤ radius →
    ∀ overlap : ℝ, 0 ≤ overlap → overlap ≤ overlapCap → ∀ d₂ : Pos,
    let vals := registeredFineValues fee h par.η gain initial
    let bill := fun i => solution i*h^(-par.η)*((d₂:ℝ)^3*vals i.val)
    let charge := fun i => |mag| *(overlap*(velocity*(bill i/(d₂:ℝ)^3)))
    (∀ i, 0 ≤ charge i) ∧ ∀ i : Fin (L+1), L-1 ≤ i.val →
      (∑ j, charge j)*charge i ≤ cap*h^(registeredTerminalLateExponent par L) :=
  registered_terminal_prefix_charge par L positive fee solution nf ns initial start mass intensity overlapCap vn

#print axioms RegisteredHermiteBudget.terminal_late_gap
#print axioms registered_terminal_late_pair
#print axioms registered_terminal_late_charge

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
