import CriticalEmbedding.Feedback.ActualTerminalTable

/-! The later cubic sources use the decay at the individual edge.
Read the original weighted rectangle before the extra inverse loss. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Convergence
open scoped Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n k L : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => CriticalEmbedding.E n

/-- Keep every gain already earned by the heterogeneous input. The
rectangle may vary with the edge, including all its spatial moments.
The right side is the actual source, before the solve at that edge. -/
theorem registered_terminal_power_read (par : PhysicalFeedbackParameters n k)
    (cost feed : Fin (L+1) → ℝ) (nc : ∀ i, 0 ≤ cost i) (nf : ∀ i, 0 ≤ feed i)
    (rect : Fin (L+1+1) → Finset (ℕ × ℕ)) :
    let gain := 7*(blockExponent k/5120)
    let rate := registeredTerminalDriveExponent par
    let drive := registeredTerminalDrive cost feed
    ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ (tests : Fin 2 → V) (balance : Fin (L+1+1) → SchwartzMap X (V →L[ℝ] ℂ))
      (delta : Fin (L+1) → SchwartzMap X (V →L[ℝ] ℂ)),
    let src := fun i : Fin (L+1) => balance i.castSucc+delta i
    balance 0 = 0 →
    (∀ i, RegisteredFineReading (rect i.castSucc) tests (delta i) (feed i*h^(rate i.val))) →
    (∀ i : Fin (L+1), ∀ value : ℝ, RegisteredFineReading (rect i.castSucc) tests (src i) value →
      RegisteredFineReading (rect i.succ) tests (balance i.succ) (cost i*h^(-par.η)*h^gain*value)) →
    ∀ i : Fin (L+1), ∃ value : ℝ,
      RegisteredFineReading (rect i.castSucc) tests (src i) value ∧
        value ≤ (drive i.val+feed i)*h^(rate i.val) := by
  intro gain rate drive h hp small tests balance delta src zero inject visit
  let coeff := fun i => cost i*h^(-par.η)*h^gain
  let added := fun i => feed i*h^(rate i.val)
  let values := fun s : Fin (L+1+1) => registeredTerminalDrive coeff added s.val
  have head : values 0 = 0 := rfl
  have next (i : Fin (L+1)) : values i.succ = coeff i*(values i.castSucc+added i) := by
    change registeredTerminalDrive coeff added (i.val+1) = _
    rw [registeredTerminalDrive,dif_pos i.isLt] <;> rfl
  have limit := (registered_terminal_driven_balance par cost feed nc nf).2 h hp small
    values added head (fun _ => le_rfl) (fun i => (next i).le)
  have chain (s : Fin (L+1+1)) : RegisteredFineReading (rect s) tests (balance s) (values s) := by
    induction s using Fin.induction with
    | zero =>
      rw [zero,head]
      simp only [RegisteredFineReading,map_zero,mul_zero,le_refl,and_self,implies_true]
    | succ i ih =>
      rw [next i]
      exact visit i (values i.castSucc+added i) (ih.terminal_add (inject i))
  intro i
  refine ⟨values i.castSucc+added i,(chain i.castSucc).terminal_add (inject i),?_⟩
  rw [add_mul]
  exact add_le_add (limit.1 i.castSucc) le_rfl

#print axioms registered_terminal_power_read

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
