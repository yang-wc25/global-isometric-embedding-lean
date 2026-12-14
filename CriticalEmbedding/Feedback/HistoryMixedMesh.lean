import CriticalEmbedding.Feedback.HistoryCenterEntry

/-! # One receiving mesh for all selected mixed words

The physical mesh remains the square root of the incoming block
power. Its full ball must fit both the atlas radius and every
determinant buffer. Choose the entry threshold after the common
spectral fraction and the largest charge, before the site.
-/

noncomputable section
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation
variable {n stage : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_mixed_mesh (par : PhysicalFeedbackParameters n stage)
    (radius fraction charge : Pos) :
    let e := blockExponent stage
    ∃ limit : Pos, ∀ h : ℝ, 0 < h → h ≤ (limit:ℝ) →
    ∀ b : Pos, (b:ℝ) = Real.sqrt (h^e) →
    (b:ℝ) ≤ 1 ∧ 2*materialGridRadius n b ≤ (radius:ℝ) ∧
    (∀ x : ℝ, x = e ∨ x = e+2*par.β → Real.sqrt (h^x) ≤ b) ∧
    ∀ Δ : ℝ, h^par.detLoss ≤ (charge:ℝ)*Δ → materialGridRadius n b ≤ (fraction:ℝ)*Δ := by
  intro e
  let fee := max 1 (charge:ℝ)
  let f := min (fraction:ℝ) ((radius:ℝ)/2)
  have one : 1 ≤ fee := le_max_left _ _
  have fp : 0 < f := lt_min fraction.property (half_pos radius.property)
  obtain ⟨limit,lp,unit,paid⟩ := history_center_gate par one fp
    (show 0 ≤ Real.sqrt (n:ℝ)+1 by positivity)
  refine ⟨⟨limit,lp⟩,?_⟩
  intro h hp small b width
  have h1 := (show h ≤ limit from small).trans unit
  have gain : e/640-par.β ≤ e/2 := by
    linarith only [show 0 < e from blockExponent_pos stage,par.beta_pos]
  let δ := materialCenterReserve h par.detLoss fee
  have bounds := materialCenterReserve_spec hp h1
    (show 0 ≤ par.detLoss from add_nonneg par.eta_pos.le
      (mul_nonneg (by positivity) par.beta_pos.le)) one
  have size : materialGridRadius n b ≤ f*δ := by
    unfold materialGridRadius
    rw [width,Real.sqrt_eq_rpow (h^e),← Real.rpow_mul hp.le,show e*(1/2) = e/2 by ring]
    exact paid h hp small _ gain
  refine ⟨?_,?_,?_,?_⟩
  · rw [width]
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one hp.le h1 (show 0 ≤ e from
      (blockExponent_pos stage).le))).trans_eq Real.sqrt_one
  · have narrow := size.trans ((mul_le_of_le_one_right fp.le bounds.2.1).trans
      (min_le_right _ _))
    linarith only [narrow]
  · intro x hx
    rw [width]
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_rpow_of_exponent_ge hp h1
    rcases hx with rfl|rfl
    · exact le_rfl
    · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) par.beta_pos.le)
  · intro Δ floor
    have dp : 0 < Δ := pos_of_mul_pos_right ((Real.rpow_pos_of_pos hp _).trans_le floor)
      charge.property.le
    have high : (charge:ℝ) ≤ 2*fee := (le_max_right _ _).trans
      (show fee ≤ 2*fee by linarith only [one])
    have fits : δ ≤ Δ := (div_le_iff₀ (by linarith only [one] : 0 < 2*fee)).mpr
      (floor.trans ((mul_le_mul_of_nonneg_right high dp.le).trans_eq (mul_comm _ _)))
    exact size.trans (mul_le_mul (min_le_left _ _) fits bounds.1.le fraction.property.le)

#print axioms history_mixed_mesh

end CriticalEmbedding.Feedback.PhysicalBand
