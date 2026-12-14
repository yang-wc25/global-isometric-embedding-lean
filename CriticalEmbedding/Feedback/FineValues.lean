import CriticalEmbedding.Convergence.PhysicalFeedbackWindows

/-! The exact finite Hermite recurrence and its split between the first
visit and the rest. No angular or spatial radius is charged here. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Installation
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
variable {n : ℕ}

/-- No maximum over realized fields enters this recurrence. -/
def registeredFineValues {L : ℕ} (fee : Fin L → ℝ) (h η gain initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | i+1 => if hi : i < L then (fee ⟨i,hi⟩ * h^(-η) * h^gain) *
      registeredFineValues fee h η gain initial i else 0

theorem registered_fine_values_succ {L : ℕ} (fee : Fin L → ℝ)
    (h η gain initial : ℝ) (i : Fin L) :
    registeredFineValues fee h η gain initial i.succ.val =
      fee i*h^(-η)*h^gain*registeredFineValues fee h η gain initial i.castSucc.val := by
  change registeredFineValues fee h η gain initial (i.val+1) = _
  rw [registeredFineValues,dif_pos i.isLt]
  rfl

#print axioms registered_fine_values_succ

/-- The amplitude dependence factors out of each prefix. -/
theorem registered_fine_prefix {L : ℕ} (fee : Fin L → ℝ)
    (nn : ∀ p, 0 ≤ fee p) (h η gain initial : ℝ) (start : 0 ≤ initial) :
    let unit := registeredFineValues fee 1 η gain initial
    let vals := registeredFineValues fee h η gain initial
    ∀ i ≤ L, 0 ≤ unit i ∧ vals i = unit i*(h^(-η)*h^gain)^i := by
  intro unit vals i
  induction i with
  | zero =>
    intro _
    rw [pow_zero,mul_one]
    exact ⟨start,rfl⟩
  | succ i ih =>
    intro hi
    obtain ⟨nu,eq⟩ := ih (Nat.le_of_succ_le hi)
    let p : Fin L := ⟨i,hi⟩
    have move : vals (i+1) = fee p*h^(-η)*h^gain*vals i :=
      registered_fine_values_succ fee h η gain initial p
    have advance : unit (i+1) = fee p*unit i := by
      have step := registered_fine_values_succ fee 1 η gain initial p
      simp only [Real.one_rpow,mul_one] at step
      exact step
    rw [move,advance,eq,pow_succ]
    exact ⟨mul_nonneg (nn p) nu,by ring⟩

#print axioms registered_fine_prefix
/-- The weaker determinant inequality already pays for the preceding
losses in a prefix. The current visit keeps precisely one inverse loss. -/
theorem registered_fine_values_sharp {k count : ℕ} (par : PhysicalFeedbackParameters n k)
    (fee solution : Fin count → ℝ) (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (h initial : ℝ) (hp : 0 < h) (small : h ≤ 1) (start : 0 ≤ initial) :
    let gain := 7*(blockExponent k/5120)
    let unit := registeredFineValues fee 1 par.η gain initial
    let vals := registeredFineValues fee h par.η gain initial
    let base := ∑ i, solution i*unit i.val
    (∀ i : ℕ, 0 ≤ vals i ∧ vals i ≤ unit i) ∧ 0 ≤ base ∧
      (∑ i, solution i*h^(-par.η)*vals i.val) ≤ base*h^(-par.η) := by
  intro gain unit vals base
  have margin : par.η ≤ physicalFeedbackMargin k/4 :=
    (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
        par.determinant_loss
  have net : 0 ≤ -par.η + gain := by
    unfold physicalFeedbackMargin at margin
    unfold gain
    linarith only [margin,blockExponent_pos k]
  have nn : 0 ≤ h^(-par.η)*h^gain :=
    mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _)
  have one : h^(-par.η)*h^gain ≤ 1 := by
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_one hp.le small net
  have pre := registered_fine_prefix fee nf h par.η gain initial start
  have per (i : ℕ) : 0 ≤ vals i ∧ vals i ≤ unit i := by
    by_cases hi : i ≤ count
    · obtain ⟨nu,eq⟩ := pre i hi
      have step : vals i = unit i*(h^(-par.η)*h^gain)^i := eq
      rw [step]
      exact ⟨mul_nonneg nu (pow_nonneg nn _),mul_le_of_le_one_right nu (pow_le_one₀ nn one)⟩
    cases i with
    | zero => exact (hi (Nat.zero_le _)).elim
    | succ i =>
      have off (s : ℝ) : registeredFineValues fee s par.η gain initial (i+1) = 0 := by
        rw [registeredFineValues,dif_neg (show ¬ i < count from hi)]
      exact ⟨(off h).symm.le,((off h).trans (off 1).symm).le⟩
  refine ⟨per,Finset.sum_nonneg (fun i _ => mul_nonneg (ns i) (pre _ i.isLt.le).1),?_⟩
  unfold base
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left (per i.val).2
    (mul_nonneg (ns i) (Real.rpow_nonneg hp.le _))).trans_eq
      (mul_right_comm (solution i) (h^(-par.η)) (unit i.val))

#print axioms registered_fine_values_sharp

/-- Every visit strictly after the initial one contributes the original
gain, even when a higher finite order is requested. The dimension and
the grade do not occur in the exponent. -/
theorem registered_fine_tail_sharp {k ℓ : ℕ} (par : PhysicalFeedbackParameters n k)
    (smallAngle : par.η < blockExponent k/400000)
    (fee solution : Fin (ℓ+1) → ℝ) (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (h initial : ℝ) (hp : 0 < h) (unit : h ≤ 1) (start : 0 ≤ initial) :
    let e := blockExponent k
    let gain := 7*(e/5120)
    let exactBill := registeredFineValues fee 1 par.η gain initial
    let vals := registeredFineValues fee h par.η gain initial
    let base := ∑ p : Fin (ℓ+1), solution p*exactBill p.val
    let bill := fun p => solution p*h^(-par.η)*vals p.val
    (∀ p, 0 ≤ bill p) ∧ 0 ≤ base ∧
    (∑ p, bill p) ≤ base*h^(-par.η) ∧
    (∑ p : Fin (ℓ+1) with 0 < p.val, bill p) ≤ base*h^(e/1024) := by
  intro e gain exactBill vals base bill
  obtain ⟨nn,pay,all⟩ := registered_fine_values_sharp par fee solution nf ns h initial hp unit start
  refine ⟨fun p => mul_nonneg (mul_nonneg (ns p) (Real.rpow_nonneg hp.le _)) (nn _).1,pay,all,?_⟩
  let b := h^(-par.η)*h^gain
  have ep : 0 < e := blockExponent_pos _
  have bn : 0 ≤ b := by unfold b;positivity
  have thin : b ≤ 1 := by
    unfold b
    rw [← Real.rpow_add hp]
    apply Real.rpow_le_one hp.le unit
    change par.η < e/400000 at smallAngle
    unfold gain
    linarith only [ep,smallAngle]
  have tail : h^(-par.η)*b ≤ h^(e/1024) := by
    unfold b
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_ge hp unit
    change par.η < e/400000 at smallAngle
    unfold gain
    linarith only [ep,smallAngle]
  have pre := registered_fine_prefix fee nf h par.η gain initial start
  unfold base
  rw [Finset.sum_mul]
  refine le_trans (b:=∑ p : Fin (ℓ+1) with 0 < p.val, solution p*exactBill p.val*h^(e/1024)) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p _ _ => mul_nonneg (mul_nonneg (ns p) (pre _ p.isLt.le).1) (Real.rpow_nonneg hp.le _)))
  apply Finset.sum_le_sum
  intro p hp'
  have later : 0 < p.val := (Finset.mem_filter.mp hp').2
  have identity : vals p.val = exactBill p.val*b^p.val := (pre _ p.isLt.le).2
  unfold bill
  rw [identity]
  calc
    _ = solution p*exactBill p.val*(h^(-par.η)*b^p.val) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (pow_le_of_le_one bn thin later.ne') (Real.rpow_nonneg hp.le _)).trans tail)
      (mul_nonneg (ns p) (pre _ p.isLt.le).1)

#print axioms registered_fine_tail_sharp

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
