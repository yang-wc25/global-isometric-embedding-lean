import CriticalEmbedding.Feedback.FineValues

/-! Pay each real visit before the owner grid exists. One common threshold
absorbs all the finite step prices and also the last signed strain charge.
The sum over the coordinate attachments is taken before installing the
next value of the same recurrence. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Installation
open scoped BigOperators Classical
set_option maxHeartbeats 1700000

/-- The price uses an upper bound F/u for the derivative coefficient;
the factor d/ρ is bounded by 2u on the same room. -/
def registeredVisitFee {L : ℕ} (n : ℕ) (C P F : ℝ)
    (solution : Fin L → ℝ) (i : Fin L) : ℝ :=
  1 + 2 * (n:ℝ) * C * (1+P+2*F) * solution i

theorem registered_visit_payment {n N r L : ℕ} (par : PhysicalFeedbackParameters n r)
    (C P F : ℝ) (solution : Fin L → ℝ)
    (hc : 0 ≤ C) (hp : 0 ≤ P) (hf : 0 ≤ F) (hs : ∀ i, 0 ≤ solution i)
    (h initial : ℝ) (pos : 0 < h) (one : h ≤ 1) (beginAt : 0 ≤ initial)
    (i : Fin L) (u d ρ coefficient projection : ℝ)
    (pu : 0 < u) (pd : 0 ≤ d) (pr : 0 < ρ) (proj : projection ≤ P)
    (deriv : coefficient ≤ F/u) (thin : d/ρ ≤ 2*u)
    (width : d^2 ≤ 2*h^(7*(blockExponent r/5120)))
    (attach basisFee : Fin N → ℝ) (na : ∀ j, 0 ≤ attach j) (small : ∀ j, attach j ≤ 1) :
    let gain := 7*(blockExponent r/5120)
    let fee := registeredVisitFee N C P F solution
    let vals := registeredFineValues fee h par.η gain initial
    (∀ j, basisFee j ≤ C*(1+projection+coefficient/ρ*d)*d^2*
      solution i*h^(-par.η)*vals i.val) →
    (∑ j, attach j * basisFee j) ≤ vals i.succ.val := by
  intro gain fee vals charged
  have nf (p : Fin L) : 0 ≤ fee p := by
    have := hs p
    dsimp only [fee,registeredVisitFee]
    positivity
  have val : 0 ≤ vals i.val :=
    ((registered_fine_values_sharp par fee solution nf hs h initial pos one beginAt).1 i.val).1
  have transport : coefficient/ρ*d ≤ 2*F := by
    calc
      coefficient/ρ*d = coefficient*(d/ρ) := by ring
      _ ≤ (F/u)*(2*u) := mul_le_mul deriv thin (div_nonneg pd pr.le) (div_nonneg hf pu.le)
      _ = 2*F := by field_simp <;> ring
  have localCost : 1+projection+coefficient/ρ*d ≤ 1+P+2*F :=
    add_le_add (add_le_add le_rfl proj) transport
  let item := C*(1+P+2*F)*(2*h^gain)*solution i*h^(-par.η)*vals i.val
  have itemPos : 0 ≤ item := by
    have := hs i
    dsimp only [item]
    positivity
  have per (j : Fin N) : attach j * basisFee j ≤ item := by
    apply (mul_le_mul_of_nonneg_left (charged j) (na j)).trans
    apply le_trans _ (mul_le_of_le_one_left itemPos (small j))
    apply mul_le_mul_of_nonneg_left _ (na j)
    apply mul_le_mul_of_nonneg_right _ val
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg pos.le _)
    apply mul_le_mul_of_nonneg_right _ (hs i)
    exact mul_le_mul (mul_le_mul_of_nonneg_left localCost hc) width (sq_nonneg d)
      (mul_nonneg hc (by positivity))
  have step : vals i.succ.val = fee i*h^(-par.η)*h^gain*vals i.val :=
    registered_fine_values_succ fee h par.η gain initial i
  rw [step]
  calc
    _ ≤ ∑ _j : Fin N, item := Finset.sum_le_sum (fun j _ => per j)
    _ = (N:ℝ)*item := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ = (2*(N:ℝ)*C*(1+P+2*F)*solution i)*h^(-par.η)*h^gain*vals i.val := by
      dsimp only [item]; ring
    _ ≤ fee i*h^(-par.η)*h^gain*vals i.val := by
      refine mul_le_mul_of_nonneg_right ?_ val
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg pos.le gain)
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg pos.le (-par.η))
      exact le_add_of_nonneg_left zero_le_one

/-- The gate and the visit count are independent of the physical iterate.
7/5120 - 8/10000 - 1/32768 > 35/65536, so the finite visit loss is
absorbed without consuming the final 1/16 of reserve. -/
theorem registered_owner_visit_gate {n r L : ℕ}
    (par : PhysicalFeedbackParameters n r)
    (length : 4096 / blockExponent r ≤ (L:ℝ))
    (fee : Fin L → ℝ) (nf : ∀ i, 0 ≤ fee i)
    (initial exitCost target : ℝ) (beginAt : 0 ≤ initial)
    (charge : 0 ≤ exitCost) (live : 0 < target) :
    ∃ cap > (0:ℝ), cap < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ cap →
    let gain := 7*(blockExponent r/5120)
    let vals := registeredFineValues fee h par.η gain initial
    let earned := 35*blockExponent r/65536
    (∀ i : Fin L, vals i.succ.val ≤ h^earned * vals i.val) ∧
    (∀ j ≤ L, 0 ≤ vals j ∧ vals j ≤ (h^earned)^j * initial) ∧
    exitCost * vals L ≤ target * h^((2:ℝ)+1/8) := by
  let loss := blockExponent r / 32768
  have ep := blockExponent_pos r
  have smallE := blockExponent_le r
  have lp : 0 < loss := div_pos ep (by norm_num)
  have lq : loss ≤ 1/16 := by unfold loss; linarith only [smallE]
  let bank := (∑ i,fee i) + exitCost * initial
  have cash : 0 ≤ ∑ i, fee i := Finset.sum_nonneg fun i _ => nf i
  have cost := mul_nonneg charge beginAt
  have total : 0 ≤ bank := add_nonneg cash cost
  obtain ⟨pos,one,spend⟩ := fixedSourceThreshold_spec total lp (lt_min zero_lt_one live)
  refine ⟨fixedSourceThreshold bank loss (min 1 target),pos,one,?_⟩
  intro h ph below gain vals earned
  have unit := below.trans one.le
  have bought (B : ℝ) (nb : 0 ≤ B) (ok : B ≤ bank) : h^loss*B ≤ min 1 target := by
    simpa only [one_mul,pow_one] using spend h 1 ph below zero_lt_one le_rfl 1 le_rfl B nb ok
  have margin : par.η ≤ physicalFeedbackMargin r/4 :=
    (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
        par.determinant_loss
  have net : loss+earned ≤ -par.η+gain := by
    unfold physicalFeedbackMargin at margin
    dsimp only [loss,earned,gain]
    linarith only [margin,ep]
  have nn (j : ℕ) : 0 ≤ vals j :=
    ((registered_fine_values_sharp par fee fee nf nf h initial ph unit beginAt).1 j).1
  have each (i : Fin L) : vals i.succ.val ≤ h^earned*vals i.val := by
    have localFee : fee i ≤ bank :=
      (Finset.single_le_sum (s:=Finset.univ) (f:=fee) (fun j _ => nf j) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right cost)
    have control : h^loss*fee i ≤ 1 := (bought _ (nf i) localFee).trans (min_le_left _ _)
    have step : vals i.succ.val = fee i*h^(-par.η)*h^gain*vals i.val :=
      registered_fine_values_succ fee h par.η gain initial i
    rw [step]
    apply mul_le_mul_of_nonneg_right _ (nn _)
    calc
      _ = fee i*h^(-par.η+gain) := by rw [Real.rpow_add ph,mul_assoc]
      _ ≤ fee i*h^(loss+earned) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ph unit net) (nf i)
      _ = (h^loss*fee i)*h^earned := by rw [Real.rpow_add ph]; ring
      _ ≤ h^earned := mul_le_of_le_one_left (Real.rpow_nonneg ph.le _) control
  have all_prefixes (j : ℕ) (hj : j ≤ L) : 0 ≤ vals j ∧ vals j ≤ (h^earned)^j*initial := by
    refine ⟨nn j,?_⟩
    induction j with
    | zero => exact (show vals 0 = (h^earned)^0*initial by rw [pow_zero,one_mul];rfl).le
    | succ j ih =>
      let i : Fin L := ⟨j,hj⟩
      change vals i.succ.val ≤ _
      rw [pow_succ',mul_assoc]
      exact (each i).trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj))
        (Real.rpow_nonneg ph.le _))
  refine ⟨each,all_prefixes,?_⟩
  have enough : 1/16 + ((2:ℝ)+1/8) ≤ earned*(L:ℝ) := by
    have len := (div_le_iff₀ ep).mp length
    dsimp only [earned]
    linarith only [len]
  have finalFee : h^((1:ℝ)/16)*(exitCost*initial) ≤ target :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ph unit lq) cost).trans
      ((bought _ cost (le_add_of_nonneg_left cash)).trans (min_le_right _ _))
  calc
    _ ≤ exitCost*((h^earned)^L*initial) :=
      mul_le_mul_of_nonneg_left (all_prefixes L le_rfl).2 charge
    _ = h^(earned*(L:ℝ))*(exitCost*initial) := by rw [Real.rpow_mul_natCast ph.le];ring
    _ ≤ h^((1:ℝ)/16 + (2+1/8))*(exitCost*initial) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ph unit enough) cost
    _ = h^((1:ℝ)/16)*(exitCost*initial)*h^((2:ℝ)+1/8) := by rw [Real.rpow_add ph];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right finalFee (Real.rpow_nonneg ph.le _)

#print axioms registered_visit_payment
#print axioms registered_owner_visit_gate
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
