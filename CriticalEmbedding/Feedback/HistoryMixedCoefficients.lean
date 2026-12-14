import CriticalEmbedding.Feedback.BandSchedule
import CriticalEmbedding.Feedback.BandPacket

/-! # Signed frequencies of the complete installed packet

The fastest letter is selected after cancellations.  Every surviving
signed coefficient then has modulus at least the ratio of the two
endpoint wavelengths of the original physical grid.  In particular
the determinant threshold is independent of the number of layers.
-/

noncomputable section
open Set Function Manifold Bundle
open scoped BigOperators ContDiff Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation
variable {n stage levels : ℕ}

/-- Include the initial wavelength at index zero as well as all
positive indices used by the successive corrections. -/
theorem history_wave_ratio (par : PhysicalFeedbackParameters n stage)
    (pos : 0 < levels) {h : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    {i j : ℕ} (le : i ≤ j) (high : j ≤ levels) :
    let wave := fun k => (bandWidth par levels h k)^2
    0 < wave i ∧ 0 < wave j ∧ h^(2*par.β) ≤ wave j / wave i ∧ wave j / wave i ≤ 1 := by
  intro wave
  have mono : Antitone wave := by
    intro a b ab
    have step := (step_range par pos).1
    unfold wave bandWidth
    rw [Real.sq_sqrt (Real.rpow_nonneg hp.le _),Real.sq_sqrt (Real.rpow_nonneg hp.le _)]
    apply Real.rpow_le_rpow_of_exponent_ge hp unit
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast ab) (by positivity))
  have starts := band_endpoints (h:=h) par pos
  have ratio : h^(2*par.β) * wave 0 = wave levels := by
    unfold wave
    rw [starts.1,starts.2,Real.sq_sqrt (Real.rpow_nonneg hp.le _),
      Real.sq_sqrt (Real.rpow_nonneg hp.le _),Real.rpow_add hp,mul_comm]
  have jp : 0 < wave j := pow_pos (band_range par pos hp unit j high).1 _
  have ip := jp.trans_le (mono le)
  refine ⟨ip,jp,(le_div_iff₀ ip).mpr ?_,(div_le_one ip).mpr (mono le)⟩
  exact (mul_le_mul_of_nonneg_left (mono (Nat.zero_le i)) (Real.rpow_nonneg hp.le _)).trans
    (ratio.trans_le (mono high))

#print axioms history_wave_ratio

/-- The full measure price of a registered pair only requires two
lower bounds on surviving coefficients.  One and the same fastest
wavelength supplies them for every pair in the word. -/
theorem history_mixed_coefficients (par : PhysicalFeedbackParameters n stage)
    (pos : 0 < levels) {h : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    {Key : Type*} [DecidableEq Key] (word : Key →₀ ℤ)
    (active : word.support.Nonempty) (mass : (∑ a ∈ word.support, |(word a:ℝ)|) ≤ 4)
    (level : Key → ℕ) (wave : Key → ℝ)
    (high : ∀ a ∈ word.support, level a ≤ levels)
    (same : ∀ a ∈ word.support, wave a = (bandWidth par levels h (level a))^2) :
    ∃ fast ∈ word.support,
      let coeff := fun a => (word a:ℝ)*(wave fast / wave a)
      (∀ a ∈ word.support, 0 < wave fast ∧ wave fast ≤ wave a ∧
        h^(2*par.β) ≤ |coeff a| ∧ |coeff a| ≤ 4) ∧
      ∀ gain : ℝ, gain*(h^(2*par.β))^n*h^par.η = gain*h^par.detLoss := by
  obtain ⟨fast,hf,last⟩ := Finset.exists_max_image word.support level active
  refine ⟨fast,hf,?_⟩
  intro coeff
  constructor
  · intro a ha
    have lower : 1 ≤ |(word a:ℝ)| := by
      have nz := Finsupp.mem_support_iff.mp ha
      rcases lt_or_gt_of_ne nz with neg|positive
      · rw [abs_of_neg (by exact_mod_cast neg)]
        exact_mod_cast (show 1 ≤ -(word a) by omega)
      · rw [abs_of_pos (by exact_mod_cast positive)]
        exact_mod_cast (show 1 ≤ word a by omega)
    have upper : |(word a:ℝ)| ≤ 4 := (Finset.single_le_sum (f:=fun i => |(word i:ℝ)|)
      (fun i _ => abs_nonneg _) ha).trans mass
    have ratio : 0 < wave a ∧ 0 < wave fast ∧ h^(2*par.β) ≤ wave fast / wave a ∧
        wave fast / wave a ≤ 1 := by
      rw [same a ha,same fast hf]
      exact history_wave_ratio par pos hp unit (last a ha) (high fast hf)
    obtain ⟨pa,pf,low,cap⟩ := ratio
    have nn := (div_pos pf pa).le
    refine ⟨pf,(div_le_one pa).mp cap,?_⟩
    unfold coeff
    rw [abs_mul,abs_of_nonneg nn]
    exact ⟨low.trans (le_mul_of_one_le_left nn lower),
      (mul_le_of_le_one_right (abs_nonneg _) cap).trans upper⟩
  · intro gain
    unfold PhysicalFeedbackParameters.detLoss
    rw [← Real.rpow_mul_natCast hp.le,mul_assoc,← Real.rpow_add hp]
    congr 2 <;> ring

#print axioms history_mixed_coefficients

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The labels, angles and wavelengths here are exactly those of
`PhysicalBand.total`, including its finite reindexing. -/
theorem history_total_coefficients (par : PhysicalFeedbackParameters n stage)
    (pos : 0 < levels) {h : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    (family : Fin levels → PhysicalBand n M)
    (same : ∀ i a, (family i).wavelength a = (bandWidth par levels h (i.val+1))^2)
    (word : Fin (Fintype.card (Label family)) →₀ ℤ)
    (active : word.support.Nonempty) (mass : (∑ a ∈ word.support, |(word a:ℝ)|) ≤ 4) :
    ∃ fast ∈ word.support,
      let coeff := fun a => (word a:ℝ)*(wave family fast / wave family a)
      (∀ a ∈ word.support, 0 < wave family fast ∧ wave family fast ≤ wave family a ∧
        h^(2*par.β) ≤ |coeff a| ∧ |coeff a| ≤ 4) ∧
      ∀ gain : ℝ, gain*(h^(2*par.β))^n*h^par.η = gain*h^par.detLoss :=
  history_mixed_coefficients par pos hp unit word active mass
    (fun a => (read family a).1.val+1) (wave family)
    (fun a _ => (read family a).1.isLt)
    (fun a _ => same (read family a).1 (read family a).2)

#print axioms history_total_coefficients

end CriticalEmbedding.Feedback.PhysicalBand
