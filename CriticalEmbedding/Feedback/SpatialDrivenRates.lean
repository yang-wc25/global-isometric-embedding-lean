import CriticalEmbedding.Feedback.ActualTerminalLatePower
import CriticalEmbedding.Feedback.ActualTerminalDrive

/-! Price the driven visits before multiplying by a chart or an
occupied-pair count. The exponent bounds hold on both clocks and on
every intermediate input between h and its square. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence
open scoped BigOperators NNReal

variable {n stage L : ℕ}
local notation "Pos" => {x : ℝ // 0 < x}

/-- Unit-amplitude charges. The terminal reader multiplies both the
balance with its factor two and the tail. -/
def drivenRoomPrice (cost feed solution : Fin (L+1) → ℝ)
    (position reader tail : ℝ) : ℝ≥0 :=
  let unit := registeredTerminalDrive cost feed
  let motion := position * ∑ i, solution i * (unit i.val + feed i)
  let residual := reader * (2*unit (L+1) + tail)
  (max motion residual).toNNReal

theorem driven_room_clocks (P : PhysicalFeedbackParameters n stage) {h t : ℝ}
    (hp : 0 < h) (small : h ≤ 1) (lo : 1 ≤ t) (hi : t ≤ 2) :
    let y := h^t
    y^(-P.η) ≤ y^(-3*P.η) ∧ y^(-3*P.η) ≤ h^(-(1/64:ℝ)) ∧
      ∀ γ : ℝ, 17/5 < γ → y^γ ≤ h^(73/64:ℝ) := by
  intro y
  have margin : P.η ≤ physicalFeedbackMargin stage/4 :=
    (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)) P.beta_pos.le)).trans
        P.determinant_loss
  have shrunk : y ≤ h := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp small lo
  refine ⟨Real.rpow_le_rpow_of_exponent_ge (Real.rpow_pos_of_pos hp _) (shrunk.trans small)
    (by linarith only [P.eta_pos]),?_,?_⟩
  · unfold y
    rw [← Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    unfold physicalFeedbackMargin at margin
    linarith only [margin,blockExponent_le stage,mul_le_mul_of_nonneg_right hi P.eta_pos.le]
  · intro γ gap
    exact (Real.rpow_le_rpow (Real.rpow_nonneg hp.le _) shrunk
      (by linarith only [gap] : 0 ≤ γ)).trans
        (Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [gap]))

#print axioms driven_room_clocks

/-- The raw cost of the same driven balance at its actual visit
indices. Neither estimate uses a count or packet transfer. -/
theorem RegisteredHermiteBudget.driven_room_rates
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J dim a material degree : ℕ}
    {P : PhysicalFeedbackParameters n stage} {power : Pos}
    (paid : RegisteredHermiteBudget ids 7 J L P dim power a material degree)
    (schedule : L = 2*nativeGridFeedbackDepth n stage+1)
    (cost feed solution : Fin (L+1) → ℝ) (position reader tail : ℝ)
    (nc : ∀ i, 0 ≤ cost i) (nf : ∀ i, 0 ≤ feed i) (ns : ∀ i, 0 ≤ solution i)
    (np : 0 ≤ position) (nr : 0 ≤ reader) (nt : 0 ≤ tail) :
    let K := drivenRoomPrice cost feed solution position reader tail
    let unit := registeredTerminalDrive cost feed
    let gain := 7*(blockExponent stage/5120)
    let rate := registeredTerminalDriveExponent P
    let γ := registeredTerminalLateExponent P L
    ∀ h t : ℝ, 0 < h → h ≤ 1 → 1 ≤ t → t ≤ 2 →
      let y := h^t
      ∀ (values : Fin (L+1+1) → ℝ) (injected : Fin (L+1) → ℝ),
      values 0 = 0 →
      (∀ i, injected i ≤ feed i*y^(rate i.val)) →
      (∀ i : Fin (L+1), values i.succ ≤ cost i*y^(-P.η)*y^gain*(values i.castSucc+injected i)) →
      let speed := position * ∑ i, solution i * (y^(-P.η)*(values i.castSucc+injected i))
      let total := reader*(2*unit (L+1)*y^γ + tail*y^γ)
      speed ≤ (K:ℝ)*h^(-(1/64:ℝ)) ∧
      reader*(2*values (Fin.last (L+1)) + tail*y^γ) ≤ total ∧
      0 ≤ total ∧ total ≤ (K:ℝ)*h^(73/64:ℝ) := by
  intro K unit gain rate γ h t hp small lo hi y values injected start source step speed total
  have yp : 0 < y := Real.rpow_pos_of_pos hp _
  have one : y ≤ 1 := Real.rpow_le_one hp.le small (zero_le_one.trans lo)
  have clocks := driven_room_clocks P hp small lo hi
  have drive := registered_terminal_driven_balance P cost feed nc nf
  have balance := drive.2 y yp one values injected start source step
  have reserve : max (position * ∑ i, solution i * (unit i.val+feed i))
      (reader * (2*unit (L+1)+tail)) ≤ (K:ℝ) := Real.le_coe_toNNReal _
  have edge (i : Fin (L+1)) :
      solution i*(y^(-P.η)*(values i.castSucc+injected i)) ≤
        solution i*(unit i.val+feed i)*h^(-(1/64:ℝ)) := by
    rw [mul_assoc (solution i) (unit i.val + feed i)]
    exact mul_le_mul_of_nonneg_left ((balance.2.1 i).trans
      (mul_le_mul_of_nonneg_left clocks.2.1 (add_nonneg (drive.1 _) (nf _)))) (ns i)
  refine ⟨?_,?_,?_,?_⟩
  · have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ edge i)
    rw [← Finset.sum_mul] at all
    unfold speed
    refine (mul_le_mul_of_nonneg_left all np).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans reserve)
      (Real.rpow_nonneg hp.le _)
  · have ended : values (Fin.last (L+1)) ≤ unit (L+1)*y^γ := balance.2.2
    unfold total
    rw [mul_assoc (2:ℝ) (unit (L+1))]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left ended (by norm_num)) le_rfl) nr
  · have clock : 0 ≤ y^γ := Real.rpow_nonneg yp.le _
    exact mul_nonneg nr (add_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (drive.1 _)) clock) (mul_nonneg nt clock))
  · have late : y^γ ≤ h^(73/64:ℝ) := clocks.2.2 γ (paid.terminal_late_gap schedule).2
    unfold total
    rw [← add_mul,← mul_assoc]
    exact mul_le_mul ((le_max_right _ _).trans reserve) late (Real.rpow_nonneg yp.le _) K.2

#print axioms RegisteredHermiteBudget.driven_room_rates

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
