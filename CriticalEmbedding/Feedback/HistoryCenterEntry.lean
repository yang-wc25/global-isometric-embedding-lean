import CriticalEmbedding.Convergence.PhysicalMaterialCenterReadings

/-! # Price of transport to the observing grid

After registration the letter frequencies are still read at the
first owner's lattice point. Carry precisely that signed sum through
the chart differential. The row perturbation and the separate error
of each letter both fit the original determinant threshold.
-/

noncomputable section
open Set Function
open scoped BigOperators Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation
variable {n stage : ℕ}

theorem history_center_gate (par : PhysicalFeedbackParameters n stage)
    {fee : ℝ} (one : 1 ≤ fee) {factor : ℝ} (pos : 0 < factor)
    {cost : ℝ} (nn : 0 ≤ cost) :
    let e := blockExponent stage
    ∃ entry : ℝ, 0 < entry ∧ entry ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      ∀ p : ℝ, e/640-par.β ≤ p →
      cost*h^p ≤ factor*materialCenterReserve h par.detLoss fee := by
  intro e
  have room : 0 < e/640-par.β-par.detLoss := by
    have loss := par.determinant_loss
    unfold physicalFeedbackMargin at loss
    unfold e PhysicalFeedbackParameters.detLoss
    linarith only [par.fine_width,loss,blockExponent_pos stage]
  have fp := zero_lt_one.trans_le one
  have bound : 0 ≤ cost*(2*fee) := by positivity
  obtain ⟨ep,small,paid⟩ := fixedSourceThreshold_spec bound room pos
  refine ⟨_,ep,small.le,?_⟩
  intro h hp he p high
  have gain : h^(p-par.detLoss)*(cost*(2*fee)) ≤ factor := by
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hp
      (he.trans small.le) (show e/640-par.β-par.detLoss ≤ p-par.detLoss by linarith only [high])) bound).trans ?_
    simpa only [one_mul,pow_one] using
      paid h 1 hp he one_pos le_rfl 1 le_rfl _ bound le_rfl
  rw [Real.rpow_sub hp,div_mul_eq_mul_div] at gain
  have paid₁ := (div_le_iff₀ (Real.rpow_pos_of_pos hp par.detLoss)).mp gain
  unfold materialCenterReserve
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (by positivity : 0 < 2*fee)).mpr (by
    exact (show cost*h^p*(2*fee) = h^p*(cost*(2*fee)) by ring).trans_le paid₁)

#print axioms history_center_gate

theorem history_center_entry (par : PhysicalFeedbackParameters n stage)
    {graph row chart fraction drift movement : ℝ}
    (hg : 1 ≤ graph) (hr : 1 ≤ row) (hc : 1 ≤ chart)
    (hf : 0 < fraction) (hd : 0 ≤ drift) (hm : 0 ≤ movement) :
    let fee := graph*row*(chart+1)
    let e := blockExponent stage
    1 ≤ fee ∧ ∃ entry : ℝ, 0 < entry ∧ entry ≤ 1 ∧
    ∀ h : ℝ, 0 < h → h ≤ entry →
    let δ := materialCenterReserve h par.detLoss fee
    let reach := h^(e/2-par.β)
    let u := 33*h^(e/2-e/640)/128
    0 < δ ∧ δ ≤ 1 ∧ Real.sqrt (h^(e+2*par.β)) ≤ δ ∧
    drift*(reach/u) ≤ fraction*δ/4 ∧
    ∀ motion : ℝ, motion ≤ movement*reach →
    motion ≤ 1 ∧ ∀ registered original : ℝ,
    h^par.detLoss < registered → registered ≤ graph*original →
    row*(chart*(2*δ)+motion) ≤ original := by
  intro fee e
  have one : 1 ≤ fee := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hg hr) (by linarith only [hc])
  have coefficient : 0 ≤ drift*128/33 := by positivity
  obtain ⟨limit,lp,unit,small⟩ := history_center_gate par one (show (0:ℝ) < 1 by norm_num)
    (show 0 ≤ max 1 movement from zero_le_one.trans (le_max_left _ _))
  obtain ⟨limit₂,lp₂,_,angles⟩ := history_center_gate par one
    (show 0 < fraction/4 by positivity) coefficient
  refine ⟨one,_,lt_min lp lp₂,(min_le_left _ _).trans unit,?_⟩
  intro h hp he δ reach u
  have h₁ := he.trans (min_le_left _ _)
  have positive : 0 ≤ par.detLoss :=
    add_nonneg par.eta_pos.le (mul_nonneg (by positivity) par.beta_pos.le)
  have reserve := materialCenterReserve_spec hp (h₁.trans unit) positive one
  have large : e/640-par.β ≤ e/2-par.β := by
    linarith only [show 0 < e from blockExponent_pos stage]
  have gate : max 1 movement*reach ≤ δ := by
    simpa only [one_mul] using small h hp h₁ _ large
  refine ⟨reserve.1,reserve.2.1,?_,?_,?_⟩
  · rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    exact (Real.rpow_le_rpow_of_exponent_ge hp (h₁.trans unit)
      (show e/2-par.β ≤ (e+2*par.β)*(1/2) by linarith only [par.beta_pos])).trans
      ((le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) (le_max_left _ _)).trans gate)
  · have ratio : reach/u = (128/33)*h^(e/640-par.β) := by
      rw [show e/640-par.β = (e/2-par.β)-(e/2-e/640) by ring,Real.rpow_sub hp]
      unfold reach u
      ring
    rw [ratio]
    convert angles h hp (he.trans (min_le_right _ _)) _ le_rfl using 1 <;> ring
  · intro motion price
    have moved : motion ≤ δ := price.trans
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _)).trans gate)
    refine ⟨moved.trans reserve.2.1,?_⟩
    intro registered original tested bound
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hg)
    calc
      graph*(row*(chart*(2*δ)+motion)) ≤ graph*(row*(chart*(2*δ)+2*δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (by linarith only [moved,show 0 < δ from reserve.1]))
          (zero_le_one.trans hr)) (zero_le_one.trans hg)
      _ = (2*fee)*δ := by unfold fee; ring
      _ = h^par.detLoss := reserve.2.2.1.symm
      _ ≤ graph*original := tested.le.trans bound

#print axioms history_center_entry

end CriticalEmbedding.Feedback.PhysicalBand
