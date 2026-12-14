import CriticalEmbedding.Feedback.FineValues
import CriticalEmbedding.Convergence.PhysicalSamplingParameterChoice

/-! Read the actual finer-clock Hermite solution on the incoming clock.
The elected beta, every fee, and every solution coefficient are unchanged.
Only the comparison invoice uses twice the elected angular loss. This
does not construct a second state or choose a second Hermite solution.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence
open scoped BigOperators

variable {n stage : ℕ}

private theorem radial_double_eta_determinant (n stage : ℕ) (K : ℝ) (kn : 0 ≤ K) :
    let P := physicalSamplingParameters n stage K kn
    2*P.η + 2*(n:ℝ)*P.β ≤ physicalFeedbackMargin stage/4 := by
  intro P
  have eta := feedbackSamplingEta_spec n stage kn
  have den := (feedbackSamplingDenominator_bounds n kn).2.1
  have balance : P.η = feedbackSamplingDenominator n K * P.β :=
    physicalSamplingParameters_balance n stage K kn
  have paid : (36*(n:ℝ)+1)*P.β < P.η := by
    rw [balance]
    exact mul_lt_mul_of_pos_right den P.beta_pos
  have nb : 0 ≤ (n:ℝ)*P.β := mul_nonneg (Nat.cast_nonneg _) P.beta_pos.le
  have bound : P.η ≤ blockExponent stage/8192 := eta.2.1
  unfold physicalFeedbackMargin
  nlinarith only [paid,nb,P.beta_pos,bound,blockExponent_pos stage]

/-- A reader of the same state and the same beta. Its additional
angular allowance is paid by the actual original parameter selector. -/
def radialComparisonParameters (n stage : ℕ) (K : ℝ) (kn : 0 ≤ K) :
    PhysicalFeedbackParameters n stage where
  β := (physicalSamplingParameters n stage K kn).β
  η := 2*(physicalSamplingParameters n stage K kn).η
  beta_pos := (physicalSamplingParameters n stage K kn).beta_pos
  eta_pos := mul_pos (by norm_num) (physicalSamplingParameters n stage K kn).eta_pos
  fine_width := (physicalSamplingParameters n stage K kn).fine_width
  determinant_loss := radial_double_eta_determinant n stage K kn

theorem radial_comparison_parameters (n stage : ℕ) (K : ℝ) (kn : 0 ≤ K) :
    (radialComparisonParameters n stage K kn).β =
      (physicalSamplingParameters n stage K kn).β ∧
    (radialComparisonParameters n stage K kn).η =
      2*(physicalSamplingParameters n stage K kn).η := ⟨rfl,rfl⟩

/-- A sufficiently large already-booked loss inventory pays the
existing column reader's angular hypothesis. No new election is used. -/
theorem radial_comparison_angle_of_inventory (n stage : ℕ) (K : ℝ) (kn : 0 ≤ K)
    (large : 2500 ≤ K) :
    (radialComparisonParameters n stage K kn).η < blockExponent stage/400000 := by
  let P := physicalSamplingParameters n stage K kn
  have den : 0 < 320*(1+K) := by positivity
  have price : P.η*(320*(1+K)) ≤ blockExponent stage :=
    (le_div_iff₀ den).mp (feedbackSamplingEta_block n stage K)
  have cap : (800320:ℝ)*P.η ≤ blockExponent stage := by
    have le : (800320:ℝ) ≤ 320*(1+K) := by linarith only [large]
    exact (mul_le_mul_of_nonneg_right le P.eta_pos.le).trans
      (by simpa only [mul_comm] using price)
  change 2*P.η < blockExponent stage/400000
  linarith only [cap,blockExponent_pos stage]

/-- The target permits an absolute dimension threshold. This fallback
uses only that dimension and the original concrete sampling choice. -/
theorem radial_comparison_angle_of_dimension (n stage : ℕ) (K : ℝ) (kn : 0 ≤ K)
    (large : 320 ≤ n) :
    (radialComparisonParameters n stage K kn).η < blockExponent stage/400000 := by
  let P := physicalSamplingParameters n stage K kn
  have den : 0 < 4*(1+2*(n:ℝ)) := by positivity
  have price : P.η*(4*(1+2*(n:ℝ))) ≤ physicalFeedbackMargin stage :=
    (le_div_iff₀ den).mp (feedbackSamplingEta_spec n stage kn).2.2.1
  have hn : (320:ℝ) ≤ n := by exact_mod_cast large
  have cap : (2564:ℝ)*P.η ≤ physicalFeedbackMargin stage := by
    have le : (2564:ℝ) ≤ 4*(1+2*(n:ℝ)) := by linarith only [hn]
    exact (mul_le_mul_of_nonneg_right le P.eta_pos.le).trans
      (by simpa only [mul_comm] using price)
  change 2*P.η < blockExponent stage/400000
  unfold physicalFeedbackMargin at cap
  linarith only [cap,blockExponent_pos stage]

/-- The unit-amplitude account is independent of both exponents,
including the zero extension after the last purchased edge. -/
theorem radial_fine_unit {L : ℕ} (fee : Fin L → ℝ)
    (eta gain eta' gain' initial : ℝ) (i : ℕ) :
    registeredFineValues fee 1 eta gain initial i =
      registeredFineValues fee 1 eta' gain' initial i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [registeredFineValues,Real.one_rpow,mul_one,ih]

/-- Compare the two actual finite recurrences using the same fees.
The positive return gain is retained before paying the angular loss. -/
theorem radial_fine_values_reprice {L : ℕ} (fee : Fin L → ℝ)
    (nf : ∀ i, 0 ≤ fee i) (initial : ℝ) (ni : 0 ≤ initial)
    {h t eta gain : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (lo : 1 ≤ t) (en : 0 ≤ eta) (gainPaid : eta ≤ gain) :
    ∀ i ≤ L,
      0 ≤ registeredFineValues fee (h^t) eta gain initial i ∧
      registeredFineValues fee (h^t) eta gain initial i ≤
        registeredFineValues fee h (2*eta) gain initial i := by
  have zp : 0 < h^t := Real.rpow_pos_of_pos hp t
  have leftNN : 0 ≤ (h^t)^(-eta)*(h^t)^gain :=
    mul_nonneg (Real.rpow_nonneg zp.le _) (Real.rpow_nonneg zp.le _)
  have base : (h^t)^(-eta)*(h^t)^gain ≤ h^(-(2*eta))*h^gain := by
    rw [← Real.rpow_add zp,← Real.rpow_mul hp.le,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    have extra := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr gainPaid)
    nlinarith only [extra,en]
  intro i order
  obtain ⟨nn,original⟩ := registered_fine_prefix fee nf (h^t) eta gain initial ni i order
  have compared := (registered_fine_prefix fee nf h (2*eta) gain initial ni i order).2
  have unit : registeredFineValues fee 1 eta gain initial i =
      registeredFineValues fee 1 (2*eta) gain initial i :=
    radial_fine_unit fee eta gain (2*eta) gain initial i
  constructor
  · rw [original]
    exact mul_nonneg nn (pow_nonneg leftNN i)
  · rw [original,compared,← unit]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ leftNN base i) nn

/-- Each purchased profile, at its true physical width, is charged
to the comparison account on h. Zero fees and zero initial data remain
zero; no division by a solution coefficient or an amplitude occurs. -/
theorem radial_fine_profile_prices {L : ℕ} (par : PhysicalFeedbackParameters n stage)
    (fee solution : Fin L → ℝ) (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial : ℝ) (ni : 0 ≤ initial) {h t d : ℝ}
    (hp : 0 < h) (small : h ≤ 1) (lo : 1 ≤ t) (hi : t ≤ 2) (dn : 0 ≤ d) :
    let gain := 7*(blockExponent stage/5120)
    ∀ i : Fin L,
      solution i*(h^t)^(-par.η)*(d^3*registeredFineValues fee (h^t) par.η gain initial i.val) ≤
      solution i*h^(-(2*par.η))*(d^3*registeredFineValues fee h (2*par.η) gain initial i.val) := by
  intro gain i
  have eta : par.η ≤ physicalFeedbackMargin stage/4 :=
    (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
      par.determinant_loss
  have gainPaid : par.η ≤ gain := by
    unfold gain
    unfold physicalFeedbackMargin at eta
    linarith only [eta,blockExponent_pos stage]
  obtain ⟨nonnegative,price⟩ := radial_fine_values_reprice fee nf initial ni hp small
    lo par.eta_pos.le gainPaid i.val i.isLt.le
  have inverse : (h^t)^(-par.η) ≤ h^(-(2*par.η)) := by
    rw [← Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    nlinarith only [mul_le_mul_of_nonneg_right hi par.eta_pos.le]
  exact mul_le_mul (mul_le_mul_of_nonneg_left inverse (ns i))
    (mul_le_mul_of_nonneg_left price (pow_nonneg dn 3))
    (mul_nonneg (pow_nonneg dn 3) nonnegative)
    (mul_nonneg (ns i) (Real.rpow_nonneg hp.le _))

/-- The exact output invoice expected by the original column reader,
with the new physical solution and the original parameter choice. -/
theorem radial_comparison_profile_prices (n stage : ℕ) (K : ℝ) (kn : 0 ≤ K)
    {L : ℕ} (fee solution : Fin L → ℝ)
    (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial : ℝ) (ni : 0 ≤ initial) {h t d : ℝ}
    (hp : 0 < h) (small : h ≤ 1) (lo : 1 ≤ t) (hi : t ≤ 2) (dn : 0 ≤ d) :
    let P := physicalSamplingParameters n stage K kn
    let Q := radialComparisonParameters n stage K kn
    let gain := 7*(blockExponent stage/5120)
    ∀ i : Fin L,
      solution i*(h^t)^(-P.η)*(d^3*registeredFineValues fee (h^t) P.η gain initial i.val) ≤
      solution i*h^(-Q.η)*(d^3*registeredFineValues fee h Q.η gain initial i.val) :=
  radial_fine_profile_prices (physicalSamplingParameters n stage K kn)
    fee solution nf ns initial ni hp small lo hi dn

#print axioms radialComparisonParameters
#print axioms radial_comparison_parameters
#print axioms radial_comparison_angle_of_inventory
#print axioms radial_comparison_angle_of_dimension
#print axioms radial_fine_unit
#print axioms radial_fine_values_reprice
#print axioms radial_fine_profile_prices
#print axioms radial_comparison_profile_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
