import CriticalEmbedding.Feedback.ActualTerminalBalance

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Convergence
open scoped Classical BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n k L : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

/-- At step zero the complete source has already paid its input loss.
Each subsequent step earns one gain and pays one inverse. -/
def registeredTerminalFullExponent (par : PhysicalFeedbackParameters n k)
    (loss : ℝ) (i : ℕ) : ℝ :=
  (-par.η+7*(blockExponent k/5120))*(i:ℝ)-loss

private theorem terminal_full_factor (par : PhysicalFeedbackParameters n k)
    {h : ℝ} (hp : 0 < h) (loss : ℝ) (i : ℕ) :
    let gain := 7*(blockExponent k/5120)
    (h^(-par.η)*h^gain)^i*h^(-loss) = h^(registeredTerminalFullExponent par loss i) := by
  intro gain
  unfold registeredTerminalFullExponent
  rw [sub_eq_add_neg,← Real.rpow_add hp (-par.η) gain,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp]

/-- The source of the first harmonic solve is the complete retained row.
There are no later injections. Read the exact rectangle at every step,
including the two real sections at the end of the same solution. -/
theorem registered_terminal_full_read (par : PhysicalFeedbackParameters n k)
    (cost : Fin (L+1) → ℝ) (nc : ∀ s, 0 ≤ cost s)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (N G J : ℕ) (grade : J ≤ G)
    (initial loss : ℝ) (nn : 0 ≤ initial) :
    let gain := 7*(blockExponent k/5120)
    let unit := registeredFineValues cost 1 par.η gain initial
    let rate := registeredTerminalFullExponent par loss
    let rect := registeredPrimaryRectangles grid N G (L+1)
    let last := Fin.last (L+1)
    (∀ i : Fin (L+1+1), 0 ≤ unit i.val) ∧
    ∀ h : ℝ, 0 < h →
    ∀ (tests : Fin 2 → V) (balance : Fin (L+1+1) → SchwartzMap X (V →L[ℝ] ℂ)),
      RegisteredFineReading (rect 0) tests (balance 0) (initial*h^(-loss)) →
      (∀ i : Fin (L+1), ∀ value : ℝ,
        RegisteredFineReading (rect i.castSucc) tests (balance i.castSucc) value →
        RegisteredFineReading (rect i.succ) tests (balance i.succ)
          (cost i*h^(-par.η)*h^gain*value)) →
      (∀ i, RegisteredFineReading (rect i) tests (balance i) (unit i.val*h^(rate i.val))) ∧
      ∀ (c : X) (u : Pos), ForcingJet J u univ univ
        (fun z => balance last ((u:ℝ)⁻¹ • (z-c))) ((2*unit (L+1))*h^(rate (L+1))) := by
  intro gain unit rate rect last
  refine ⟨fun i => (registered_fine_prefix cost nc 1 par.η gain initial nn
    i.val (Nat.le_of_lt_succ i.isLt)).1,?_⟩
  intro h hp tests balance start step
  let values := registeredFineValues cost h par.η gain initial
  have chain (i : Fin (L+1+1)) : RegisteredFineReading (rect i) tests (balance i)
      (values i.val*h^(-loss)) := by
    induction i using Fin.induction with
    | zero => exact start
    | succ i ih =>
      have price : values i.succ.val*h^(-loss) =
          cost i*h^(-par.η)*h^gain*(values i.castSucc.val*h^(-loss)) := by
        unfold values
        rw [registered_fine_values_succ cost h par.η gain initial i,mul_assoc]
      rw [price]
      exact step i _ ih
  have sharp (i : Fin (L+1+1)) :
      RegisteredFineReading (rect i) tests (balance i) (unit i.val*h^(rate i.val)) := by
    have factor : values i.val = unit i.val*(h^(-par.η)*h^gain)^i.val :=
      (registered_fine_prefix cost nc h par.η gain initial nn i.val (Nat.le_of_lt_succ i.isLt)).2
    have read := chain i
    rw [factor,mul_assoc,terminal_full_factor par hp loss i.val] at read
    exact read
  refine ⟨sharp,?_⟩
  intro c u
  rw [mul_assoc]
  exact RegisteredFineReading.terminal_balance (grid:=grid) (N:=N) (L:=L) grade (sharp last) c u

#print axioms registeredTerminalFullExponent
#print axioms registered_terminal_full_read

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
