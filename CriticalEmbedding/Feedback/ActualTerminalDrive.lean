import CriticalEmbedding.Feedback.FineValues

/-! An injected increment at edge i has already made i-2 visits.
The inverse at this edge pays one more loss and one more gain.
The two losses of the polarized source are counted separately. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence
open scoped Classical BigOperators

variable {n k L : ℕ}

/-- Absolute power of the forcing at an edge, also valid as a bound
on its incoming balance. At the first two edges the forcing is zero. -/
def registeredTerminalDriveExponent (par : PhysicalFeedbackParameters n k) (i : ℕ) : ℝ :=
  ((i-2:ℕ):ℝ)*(7*(blockExponent k/5120))-(i:ℝ)*par.η

/-- The amplitude-independent scalar iteration. The coefficients may
depend on the edge, including its exact purchased rectangle. -/
def registeredTerminalDrive (cost feed : Fin L → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => if hi : i < L then
      cost ⟨i,hi⟩*(registeredTerminalDrive cost feed i+feed ⟨i,hi⟩) else 0

private theorem terminal_drive_nonneg (cost feed : Fin L → ℝ)
    (nc : ∀ i, 0 ≤ cost i) (nf : ∀ i, 0 ≤ feed i) (i : ℕ) :
    0 ≤ registeredTerminalDrive cost feed i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [registeredTerminalDrive]
    split
    · exact mul_nonneg (nc _) (add_nonneg ih (nf _))
    · exact le_rfl

private theorem terminal_drive_exponents (par : PhysicalFeedbackParameters n k)
    (i : ℕ) :
    let gain := 7*(blockExponent k/5120)
    let rate := registeredTerminalDriveExponent par
    rate (i+1) ≤ -par.η+gain+rate i ∧ -3*par.η ≤ -par.η+rate i := by
  intro gain rate
  have margin : par.η ≤ physicalFeedbackMargin k/4 :=
    (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
        par.determinant_loss
  have enough : par.η ≤ gain := by
    unfold physicalFeedbackMargin at margin
    unfold gain
    linarith only [margin,blockExponent_pos k]
  have lowC : ((i+1-2:ℕ):ℝ) ≤ ((i-2+1:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  have highC : (i:ℝ) ≤ ((i-2+2:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  have low := mul_le_mul_of_nonneg_right lowC (par.eta_pos.le.trans enough)
  have high := mul_le_mul_of_nonneg_right highC par.eta_pos.le
  have reserve := mul_le_mul_of_nonneg_left enough (Nat.cast_nonneg (α:=ℝ) (i-2))
  unfold gain at low reserve
  unfold rate registeredTerminalDriveExponent gain
  push_cast at low high ⊢
  exact ⟨by linarith only [low],by linarith only [high,reserve]⟩

private theorem terminal_drive_step (par : PhysicalFeedbackParameters n k)
    (i : ℕ) {h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    {A B F value : ℝ} (an : 0 ≤ A) (bn : 0 ≤ B) (fn : 0 ≤ F)
    (cap : value ≤ (A+B)*h^(registeredTerminalDriveExponent par i)) :
    let gain := 7*(blockExponent k/5120)
    let rate := registeredTerminalDriveExponent par
    F*h^(-par.η)*h^gain*value ≤ F*(A+B)*h^(rate (i+1)) ∧
    h^(-par.η)*value ≤ (A+B)*h^(-3*par.η) := by
  intro gain rate
  have loss := Real.rpow_nonneg hp.le (-par.η)
  have raised := Real.rpow_nonneg hp.le gain
  have power := terminal_drive_exponents par i
  have both := add_nonneg an bn
  constructor
  · calc
      _ ≤ F*h^(-par.η)*h^gain*((A+B)*h^(rate i)) :=
        mul_le_mul_of_nonneg_left cap (mul_nonneg (mul_nonneg fn loss) raised)
      _ = F*(A+B)*h^(-par.η+gain+rate i) := by
        rw [Real.rpow_add hp,Real.rpow_add hp]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hp small power.1) (mul_nonneg fn both)
  · calc
      _ ≤ h^(-par.η)*((A+B)*h^(rate i)) := mul_le_mul_of_nonneg_left cap loss
      _ = (A+B)*h^(-par.η+rate i) := by rw [Real.rpow_add hp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small power.2) both

/-- A driven finite iteration retains exactly the absolute power of
the two unentered increments. The bought profile at every edge,
including the first active edge, loses at most three inverse powers
of the angular scale. Neither statement divides by a realized price. -/
theorem registered_terminal_driven_balance (par : PhysicalFeedbackParameters n k)
    (cost feed : Fin (L+1) → ℝ) (nc : ∀ i, 0 ≤ cost i) (nf : ∀ i, 0 ≤ feed i) :
    let gain := 7*(blockExponent k/5120)
    let rate := registeredTerminalDriveExponent par
    let unit := registeredTerminalDrive cost feed
    (∀ i, 0 ≤ unit i) ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ (balance : Fin (L+1+1) → ℝ) (injected : Fin (L+1) → ℝ),
      balance 0 = 0 →
      (∀ i, injected i ≤ feed i*h^(rate i.val)) →
      (∀ i : Fin (L+1), balance i.succ ≤ cost i*h^(-par.η)*h^gain*(balance i.castSucc+injected i)) →
      (∀ i, balance i ≤ unit i.val*h^(rate i.val)) ∧
      (∀ i : Fin (L+1), h^(-par.η)*(balance i.castSucc+injected i) ≤
        (unit i.val+feed i)*h^(-3*par.η)) ∧
      balance (Fin.last (L+1)) ≤ unit (L+1)*h^(((L-1:ℕ):ℝ)*gain-((L+1:ℕ):ℝ)*par.η) := by
  intro gain rate unit
  have nn : ∀ i, 0 ≤ unit i := terminal_drive_nonneg cost feed nc nf
  refine ⟨nn,?_⟩
  intro h hp small balance injected start source step
  have cap (i : Fin (L+1)) (prior : balance i.castSucc ≤ unit i.val*h^(rate i.val)) :
      balance i.castSucc+injected i ≤ (unit i.val+feed i)*h^(rate i.val) := by
    rw [add_mul]
    exact add_le_add prior (source i)
  have chain (s : Fin (L+1+1)) : balance s ≤ unit s.val*h^(rate s.val) := by
    induction s using Fin.induction with
    | zero =>
      rw [start]
      exact mul_nonneg (nn _) (Real.rpow_nonneg hp.le _)
    | succ i ih =>
      have atStep := terminal_drive_step par i.val hp small (nn i.val) (nf i) (nc i) (cap i ih)
      have next : unit (i.val+1) = cost i*(unit i.val+feed i) := by
        unfold unit
        rw [registeredTerminalDrive,dif_pos i.isLt] <;> rfl
      change balance i.succ ≤ unit (i.val+1)*h^(rate (i.val+1))
      rw [next]
      exact (step i).trans atStep.1
  refine ⟨chain,?_,?_⟩
  · intro i
    exact (terminal_drive_step par i.val hp small (nn i.val) (nf i) (nc i)
      (cap i (chain i.castSucc))).2
  · have last : balance (Fin.last (L+1)) ≤ unit (L+1)*h^(rate (L+1)) := chain _
    unfold rate registeredTerminalDriveExponent at last
    rw [show L+1-2 = L-1 by omega] at last
    exact last

#print axioms registeredTerminalDriveExponent
#print axioms registeredTerminalDrive
#print axioms registered_terminal_driven_balance

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
