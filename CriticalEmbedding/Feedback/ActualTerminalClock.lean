import CriticalEmbedding.Feedback.FineValues

/-! Absolute prices at an arbitrary visit. Each increment contains
one copy of its own clock and one copy of the whole prefix. The two
inverse factors are counted before comparing with the exit exponent. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Convergence
open scoped Classical BigOperators NNReal

variable {n k L : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

/-- The earliest unentered visit has index L-1. Its clock pays L inverse
factors, and the other clock in the polarized difference pays one more. -/
def registeredTerminalLateExponent (par : PhysicalFeedbackParameters n k) (L : ℕ) : ℝ :=
  ((L-1:ℕ):ℝ)*(7*(blockExponent k/5120)) - ((L+1:ℕ):ℝ)*par.η

private theorem terminal_clock_power (par : PhysicalFeedbackParameters n k)
    {h : ℝ} (hp : 0 < h) (positive : 1 ≤ L) :
    let gain := 7*(blockExponent k/5120)
    h^(-par.η)*(h^(-par.η)*(h^(-par.η)*h^gain)^(L-1)) =
      h^(registeredTerminalLateExponent par L) := by
  intro gain
  rw [← Real.rpow_add hp (-par.η) gain,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp,← Real.rpow_add hp]
  unfold registeredTerminalLateExponent gain
  rw [Nat.cast_sub positive,Nat.cast_add,Nat.cast_one]
  congr 1
  ring

private theorem terminal_clock_ratio (par : PhysicalFeedbackParameters n k)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1) :
    h^(-par.η)*h^(7*(blockExponent k/5120)) ≤ 1 := by
  have margin : par.η ≤ physicalFeedbackMargin k/4 :=
    (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
        par.determinant_loss
  rw [← Real.rpow_add hp]
  apply Real.rpow_le_one hp.le small
  unfold physicalFeedbackMargin at margin
  linarith only [margin,blockExponent_pos k]

/-- The first prices and all recurrence coefficients are fixed at
amplitude one. Each later term retains at least the specified number of gains. -/
theorem registered_terminal_prefix_pair (par : PhysicalFeedbackParameters n k)
    (tail : ℕ)
    (positive : 1 ≤ tail) (fee solution : Fin (L+1) → ℝ)
    (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial : ℝ) (start : 0 ≤ initial) :
    let gain := 7*(blockExponent k/5120)
    let unit := registeredFineValues fee 1 par.η gain initial
    let base := ∑ i, solution i*unit i.val
    0 ≤ base ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    let vals := registeredFineValues fee h par.η gain initial
    let term := fun i => solution i*h^(-par.η)*vals i.val
    (∀ i, 0 ≤ term i) ∧ ∀ i : Fin (L+1), tail-1 ≤ i.val →
      (∑ j, term j)*term i ≤ base^2*h^(registeredTerminalLateExponent par tail) := by
  intro gain unit base
  have bn : 0 ≤ base :=
    (registered_fine_values_sharp par fee solution nf ns 1 initial one_pos le_rfl start).2.1
  refine ⟨bn,?_⟩
  intro h hp small vals term
  have pre := registered_fine_prefix fee nf h par.η gain initial start
  obtain ⟨nn,_,all⟩ := registered_fine_values_sharp par fee solution nf ns h initial hp small start
  have tn (i : Fin (L+1)) : 0 ≤ term i :=
    mul_nonneg (mul_nonneg (ns i) (Real.rpow_nonneg hp.le _)) (nn i.val).1
  refine ⟨tn,?_⟩
  intro i late
  let ratio := h^(-par.η)*h^gain
  have rn : 0 ≤ ratio := mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _)
  have paid : solution i*unit i.val ≤ base :=
    Finset.single_le_sum (f:=fun j => solution j*unit j.val)
      (fun j _ => mul_nonneg (ns j) (pre _ j.isLt.le).1) (Finset.mem_univ i)
  have eq : vals i.val = unit i.val*ratio^i.val := (pre _ i.isLt.le).2
  have later : term i ≤ base*(h^(-par.η)*ratio^(tail-1)) := by
    calc
      _ = solution i*unit i.val*(h^(-par.η)*ratio^i.val) := by unfold term; rw [eq]; ring
      _ ≤ _ := mul_le_mul paid (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one rn (terminal_clock_ratio par hp small) late)
        (Real.rpow_nonneg hp.le _)) (mul_nonneg (Real.rpow_nonneg hp.le _) (pow_nonneg rn _)) bn
  have total : (∑ j, term j) ≤ base*h^(-par.η) := all
  apply (mul_le_mul total later (tn i) (mul_nonneg bn (Real.rpow_nonneg hp.le _))).trans_eq
  have power : h^(-par.η)*(h^(-par.η)*ratio^(tail-1)) = h^(registeredTerminalLateExponent par tail) :=
    terminal_clock_power par hp positive
  rw [← power]
  ring

/-- Cancel the physical cube of the original clock before taking the
quadratic product. The upper bound on the actual amplitude is the
preselected mass times intensity. No positive lower bound is needed. -/
theorem registered_terminal_prefix_charge (par : PhysicalFeedbackParameters n k)
    (tail : ℕ)
    (positive : 1 ≤ tail) (fee solution : Fin (L+1) → ℝ)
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
    (∀ i, 0 ≤ charge i) ∧ ∀ i : Fin (L+1), tail-1 ≤ i.val →
      (∑ j, charge j)*charge i ≤ cap*h^(registeredTerminalLateExponent par tail) := by
  intro gain unit base radius cap
  refine ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
  intro h hp small mag mn bounded overlap on₀ active d₂ vals bill charge
  let term := fun i => solution i*h^(-par.η)*vals i.val
  let A := |mag| *overlap*velocity
  have an : 0 ≤ A := mul_nonneg (mul_nonneg (abs_nonneg _) on₀) vn
  have price : A ≤ radius*overlapCap*velocity := by
    unfold A
    rw [abs_of_nonneg mn]
    exact mul_le_mul_of_nonneg_right (mul_le_mul bounded active on₀ (NNReal.coe_nonneg _)) vn
  have exactCharge (i : Fin (L+1)) : charge i = A*term i := by
    have exactBill : bill i/(d₂:ℝ)^3 = term i := by
      unfold bill term
      rw [mul_left_comm (solution i*h^(-par.η)),mul_div_cancel_left₀ _ (pow_ne_zero 3 d₂.property.ne')]
    unfold charge A
    rw [exactBill]
    ring
  obtain ⟨nn,pair⟩ := (registered_terminal_prefix_pair par tail positive fee solution nf ns initial start).2
    h hp small
  refine ⟨fun i => (mul_nonneg an (nn i)).trans_eq (exactCharge i).symm,?_⟩
  intro i late
  have bound : (∑ j, term j)*term i ≤ base^2*h^(registeredTerminalLateExponent par tail) := pair i late
  calc
    _ = A^2*((∑ j, term j)*term i) := by simp only [exactCharge,← Finset.mul_sum]; ring
    _ ≤ (radius*overlapCap*velocity)^2*(base^2*h^(registeredTerminalLateExponent par tail)) :=
      mul_le_mul (pow_le_pow_left₀ an price 2) bound
        (mul_nonneg (Finset.sum_nonneg fun j _ => nn j) (nn i)) (sq_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

#print axioms registeredTerminalLateExponent
#print axioms registered_terminal_prefix_pair
#print axioms registered_terminal_prefix_charge

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
