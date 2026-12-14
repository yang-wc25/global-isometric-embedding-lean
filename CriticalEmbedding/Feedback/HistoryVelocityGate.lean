import CriticalEmbedding.Convergence.PhysicalFeedbackWindows
import CriticalEmbedding.Convergence.PhysicalQuarticFeedbackOrders
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-! # Uniform entry for all measured velocities

The primary budget pays for a change of width at every order. Here
the common fine width is no greater than each actual profile width.
One positive power of the angular margin pays the entire finite sum
of profile constants, with the exact layer and cell mass factors.
-/

noncomputable section
open Set Function
open scoped BigOperators NNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation

variable {n stage levels : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_velocity_gate (par : PhysicalFeedbackParameters n stage) (m depth : ℕ)
    (freq : ℝ) (base atom : Fin levels → ℝ) (an : ∀ t, 0 ≤ atom t) :
    let J := quarticFeedbackOrder m depth
    let τ := par.β+par.η
    ∃ limit : Pos, (limit:ℝ) < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ limit →
      ∀ (t : Fin levels) (d : Pos) (s mass : ℝ), s ≤ 1 →
      mass ≤ (((d:ℝ)*h^par.β)/(d:ℝ))^n*atom t →
      0 ≤ base t → 0 ≤ freq →
      ∀ C : ℝ≥0, 1 ≤ C →
      (1+(2:ℝ)^J*(2*freq))*((Real.sqrt s*Real.sqrt mass)*(base t*h^(-par.η))) ≤
        h^(-((J:ℝ≥0):ℝ)*τ)*(C:ℝ) := by
  intro J τ
  let tariff := fun t => (1+(2:ℝ)^J*(2*|freq|))*(Real.sqrt (atom t)*|base t|)
  have tn (t) : 0 ≤ tariff t := by unfold tariff; positivity
  obtain ⟨pos,unit,paid⟩ := fixedSourceThreshold_spec
    (Finset.sum_nonneg (s:=Finset.univ) (fun t _ => tn t)) par.eta_pos one_pos
  refine ⟨⟨_,pos⟩,unit,?_⟩
  intro h hp small t d s mass weight amount bn fn C one
  have h1 : h ≤ 1 := small.trans unit.le
  have sq : Real.sqrt s ≤ 1 := (Real.sqrt_le_sqrt weight).trans_eq Real.sqrt_one
  have hit : mass ≤ atom t := by
    have factor : ((d:ℝ)*h^par.β)/(d:ℝ) = h^par.β := by field_simp [d.property.ne']
    rw [factor] at amount
    exact amount.trans (mul_le_of_le_one_left (an t) (pow_le_one₀
      (Real.rpow_nonneg hp.le _) (Real.rpow_le_one hp.le h1 par.beta_pos.le)))
  have weightBound : Real.sqrt s*Real.sqrt mass ≤ Real.sqrt (atom t) :=
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) sq).trans (Real.sqrt_le_sqrt hit)
  have fee : (1+(2:ℝ)^J*(2*freq))*((Real.sqrt s*Real.sqrt mass)*base t) ≤ tariff t := by
    unfold tariff
    rw [abs_of_nonneg bn,abs_of_nonneg fn]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right weightBound bn) (by positivity)
  have enough : tariff t*h^par.η ≤ 1 := by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using paid h 1 hp small one_pos le_rfl 1 le_rfl
      (tariff t) (tn t) (Finset.single_le_sum (f:=tariff) (fun i _ => tn i) (Finset.mem_univ t))
  have full : (2:ℝ) ≤ J := by
    exact_mod_cast (show 2 ≤ J by unfold J quarticFeedbackOrder; omega)
  have slack : -((J:ℝ≥0):ℝ)*τ ≤ -(2*par.η) := by
    rw [NNReal.coe_natCast,neg_mul]
    have nn : 0 ≤ τ := add_nonneg par.beta_pos.le par.eta_pos.le
    apply neg_le_neg
    have part : par.η ≤ τ := le_add_of_nonneg_left par.beta_pos.le
    exact mul_le_mul full part par.eta_pos.le (by positivity)
  calc
    _ = ((1+(2:ℝ)^J*(2*freq))*((Real.sqrt s*Real.sqrt mass)*base t))*h^(-par.η) := by ring
    _ ≤ tariff t*h^(-par.η) := mul_le_mul_of_nonneg_right fee (Real.rpow_nonneg hp.le _)
    _ = tariff t*h^par.η*h^(-(2*par.η)) := by
      rw [mul_assoc (tariff t) (h^par.η),← Real.rpow_add hp,show par.η + -(2*par.η) = -par.η by ring]
    _ ≤ h^(-(2*par.η)) := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) enough
    _ ≤ h^(-((J:ℝ≥0):ℝ)*τ) := Real.rpow_le_rpow_of_exponent_ge hp h1 slack
    _ ≤ _ := le_mul_of_one_le_right (Real.rpow_nonneg hp.le _) (by exact_mod_cast one)

#print axioms history_velocity_gate

end CriticalEmbedding.Feedback.PhysicalBand
