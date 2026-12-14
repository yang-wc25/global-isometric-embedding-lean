import CriticalEmbedding.Feedback.HistoryMixedCoefficients

/-! # Joint tests at the fine endpoint

The reference wavelength for the determinant can be the fixed fine
endpoint. It need not occur among the letters. All denominators remain
the actual physical wavelengths. This choice is made before the
two-coordinate angular tests.
-/

noncomputable section
open Set Function Manifold Bundle
open scoped BigOperators ContDiff Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation
variable {n stage levels : ℕ}

/-- The common fine endpoint and the fastest occupied wavelength are
two permissible reference scales for the initial choice of tests. -/
def historyReferenceScale (par : PhysicalFeedbackParameters n stage)
    (h : ℝ) (fixedFine : Bool) (occupied : ℝ) : ℝ :=
  if fixedFine then h^(blockExponent stage+2*par.β) else occupied

#print axioms historyReferenceScale

theorem history_reference_coefficients (par : PhysicalFeedbackParameters n stage)
    (pos : 0 < levels) {h : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    {Key : Type*} [DecidableEq Key] (word : Key →₀ ℤ)
    (active : word.support.Nonempty) (mass : (∑ a ∈ word.support, |(word a:ℝ)|) ≤ 4)
    (level : Key → ℕ) (wave : Key → ℝ)
    (high : ∀ a ∈ word.support, level a ≤ levels)
    (same : ∀ a ∈ word.support, wave a = (bandWidth par levels h (level a))^2)
    (fixedFine : Bool) :
    ∃ fast ∈ word.support,
      let ref := historyReferenceScale par h fixedFine (wave fast)
      let coeff := fun a => (word a:ℝ)*(ref / wave a)
      (∀ a ∈ word.support, 0 < ref ∧ ref ≤ wave a ∧
        h^(2*par.β) ≤ |coeff a| ∧ |coeff a| ≤ 4) ∧
      ∀ gain : ℝ, gain*(h^(2*par.β))^n*h^par.η = gain*h^par.detLoss := by
  obtain ⟨fast,hfast,bounds,price⟩ :=
    history_mixed_coefficients par pos hp unit word active mass level wave high same
  cases fixedFine with
  | false => exact ⟨fast,hfast,bounds,price⟩
  | true =>
    refine ⟨fast,hfast,?_⟩
    intro ref coeff
    have exactWidth : ref = (bandWidth par levels h levels)^2 := by
      rw [(band_endpoints (h:=h) par pos).2,Real.sq_sqrt (Real.rpow_nonneg hp.le _)] <;> rfl
    refine ⟨?_,price⟩
    intro a ha
    have ratio := history_wave_ratio par pos hp unit (high a ha) le_rfl
    have scale : 0 < wave a ∧ 0 < ref ∧ h^(2*par.β) ≤ ref/wave a ∧ ref/wave a ≤ 1 := by
      rw [same a ha,exactWidth]
      exact ratio
    obtain ⟨wa,rp,low,top⟩ := scale
    have integral : 1 ≤ |(word a:ℝ)| := by
      have nonzero := Finsupp.mem_support_iff.mp ha
      rcases lt_or_gt_of_ne nonzero with neg|positive
      · rw [abs_of_neg (by exact_mod_cast neg)]
        exact_mod_cast (show 1 ≤ -(word a) by omega)
      · rw [abs_of_pos (by exact_mod_cast positive)]
        exact_mod_cast (show 1 ≤ word a by omega)
    have upper : |(word a:ℝ)| ≤ 4 := (Finset.single_le_sum (f:=fun i => |(word i:ℝ)|)
      (fun i _ => abs_nonneg _) ha).trans mass
    refine ⟨rp,(div_le_one wa).mp top,?_⟩
    have nn := (div_pos rp wa).le
    unfold coeff
    rw [abs_mul,abs_of_nonneg nn]
    exact ⟨low.trans (le_mul_of_one_le_left nn integral),
      (mul_le_of_le_one_right (abs_nonneg _) top).trans upper⟩

#print axioms history_reference_coefficients

end CriticalEmbedding.Feedback.PhysicalBand
