import CriticalEmbedding.Feedback.HistoryCenterEntry

/-! # The selected square root relative to the purchased row scale

The measured normal rows have a derivative budget at the room width.
Use the selected square root as the observer scale and half the paid
center reserve as the relative allowance. Both are fixed before
reading a single solution profile.
-/

noncomputable section
open Set Function
open scoped BigOperators Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation
variable {n stage : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_measured_width (par : PhysicalFeedbackParameters n stage)
    {h : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    {u : Pos} (short : (u:ℝ) ≤ 1)
    {δ fraction drift : ℝ} (fp : 0 < fraction) (upper : δ ≤ 1)
    (bound : max drift (fraction/2)*(h^(blockExponent stage/2-par.β)/(u:ℝ)) ≤ fraction*δ/4) :
    let ell := Real.sqrt (h^(blockExponent stage+2*par.β))
    0 < ell ∧ ell ≤ (u:ℝ) ∧ ell/(u:ℝ) ≤ δ/2 ∧ ell ≤ δ ∧
      drift*(h^(blockExponent stage/2-par.β)/(u:ℝ)) ≤ fraction*δ/4 := by
  intro ell
  have up := u.property
  have ep : 0 < ell := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have range : ell ≤ h^(blockExponent stage/2-par.β) := by
    unfold ell
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp unit
    linarith only [par.beta_pos]
  have paid : ell/(u:ℝ) ≤ δ/2 := by
    apply le_of_mul_le_mul_left _ (half_pos fp)
    calc
      fraction/2*(ell/(u:ℝ)) ≤
          max drift (fraction/2)*(h^(blockExponent stage/2-par.β)/(u:ℝ)) :=
        mul_le_mul (le_max_right _ _) (div_le_div_of_nonneg_right range up.le)
          (div_nonneg ep.le up.le) ((half_pos fp).le.trans (le_max_right _ _))
      _ ≤ fraction*δ/4 := bound
      _ = fraction/2*(δ/2) := by ring
  have width := (div_le_iff₀ up).mp paid
  have nonneg : 0 ≤ δ/2 := (div_nonneg ep.le up.le).trans paid
  refine ⟨ep,width.trans (mul_le_of_le_one_left up.le (by linarith only [upper])),
    paid,(width.trans (mul_le_of_le_one_right nonneg short)).trans (by linarith only [nonneg]),?_⟩
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (div_nonneg (Real.rpow_nonneg hp.le _) up.le)).trans bound

#print axioms history_measured_width

end CriticalEmbedding.Feedback.PhysicalBand
