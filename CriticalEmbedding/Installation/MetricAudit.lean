import Lean

/-!
# Exact finite metric balance: phase-one algebra audit

This file checks the coefficientwise telescoping required by the pinned paper,
lines 2288–2295.  It does not construct an immersion, its second fundamental
form, or a bound for the error.  In its intended application `gram i` is the
same tensor coefficient of the actual map at stage `i` throughout the history.

Only the standard Lean runtime is imported, so this audit can be checked before
the shared Mathlib manifest and geometric interfaces are frozen.
-/

namespace CriticalEmbedding.Installation.MetricAudit

variable {R : Type u} [Lean.Grind.CommRing R]

/-- A finite sum over precisely the stages `0, ..., m-1`. -/
def stageSum (f : Nat → R) : Nat → R
  | 0 => 0
  | m + 1 => stageSum f m + f m

theorem stageSum_mul_left (c : R) (f : Nat → R) (m : Nat) :
    stageSum (fun i => c * f i) m = c * stageSum f m := by
  induction m with
  | zero => simp only [stageSum]; grind
  | succ m ih => simp only [stageSum]; grind

/-- Exact tensor balance, checked coefficientwise; the errors are not discarded. -/
theorem finite_metric_balance
    (gram debit err : Nat → R) (m : Nat)
    (hstage : ∀ i, i < m → gram (i + 1) - gram i - debit i = err i) :
    gram m = gram 0 + stageSum debit m + stageSum err m := by
  induction m with
  | zero => simp only [stageSum]; grind
  | succ m ih =>
    have hprev := ih (fun i hi => hstage i (Nat.lt_trans hi (Nat.lt_succ_self m)))
    have hlast := hstage m (Nat.lt_succ_self m)
    simp only [stageSum]
    grind

/-- The original prescribed tensor stays on the left of the exact identity. -/
theorem original_residual
    (target : R) (gram debit err : Nat → R) (m : Nat)
    (hstage : ∀ i, i < m → gram (i + 1) - gram i - debit i = err i) :
    target - gram m =
      (target - gram 0 - stageSum debit m) - stageSum err m := by
  have h := finite_metric_balance gram debit err m hstage
  grind

/-- Clearing the common terminal square leaves every older error with its scale
weight.  In the paper `scale i = mu_i^2`, `terminal = mu^2`, and
`weight i = P_i^(-2)` (with weight one at the terminal stage).
Neither a positivity estimate nor a geometric realization is asserted here. -/
theorem weighted_original_residual
    (target terminal : R) (gram debit scale weight err : Nat → R) (m : Nat)
    (hscale : ∀ i, i < m → scale i = terminal * weight i)
    (hstage : ∀ i, i < m →
      gram (i + 1) - gram i - debit i = scale i * err i) :
    target - gram m = (target - gram 0 - stageSum debit m) -
      terminal * stageSum (fun i => weight i * err i) m := by
  have hstage' : ∀ i, i < m →
      gram (i + 1) - gram i - debit i = terminal * (weight i * err i) := by
    intro i hi
    have hs := hscale i hi
    have he := hstage i hi
    grind
  have h := original_residual target gram debit
    (fun i => terminal * (weight i * err i)) m hstage'
  rw [stageSum_mul_left] at h
  exact h

end CriticalEmbedding.Installation.MetricAudit

#print axioms CriticalEmbedding.Installation.MetricAudit.stageSum_mul_left
#print axioms CriticalEmbedding.Installation.MetricAudit.finite_metric_balance
#print axioms CriticalEmbedding.Installation.MetricAudit.original_residual
#print axioms CriticalEmbedding.Installation.MetricAudit.weighted_original_residual
