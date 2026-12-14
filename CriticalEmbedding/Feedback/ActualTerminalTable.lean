import CriticalEmbedding.Feedback.ActualTerminalBalance

/-! Use the weighted visit estimate edge by edge. The internal balance
prices are computed from the preselected coefficients and h. The
hypothesis about a visit is local to one solve, including edge zero. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Convergence
open scoped Classical BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n k L : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

theorem RegisteredFineReading.terminal_add
    {rect : Finset (ℕ × ℕ)} {tests : Fin 2 → V}
    {F G : SchwartzMap X (V →L[ℝ] ℂ)} {A B : ℝ}
    (a : RegisteredFineReading rect tests F A) (b : RegisteredFineReading rect tests G B) :
    RegisteredFineReading rect tests (F+G) (A+B) := by
  refine ⟨add_nonneg a.1 b.1,?_,?_,?_⟩
  · intro i
    rw [map_add,mul_add]
    exact (map_add_le_add _ _ _).trans (add_le_add (a.2.1 i) (b.2.1 i))
  · rw [map_add,mul_add]
    exact (map_add_le_add _ _ _).trans (add_le_add a.2.2.1 b.2.2.1)
  · rw [map_add,mul_add]
    exact (map_add_le_add _ _ _).trans (add_le_add a.2.2.2 b.2.2.2)

/-- Read the same balance and the same differences of prefixes as the
solver. A price hypothesis on the last source or on an entire solution
path is unnecessary. The input bound also pays for every lifted field. -/
theorem registered_terminal_paid_table (par : PhysicalFeedbackParameters n k)
    (cost feed : Fin (L+1) → ℝ) (nc : ∀ i, 0 ≤ cost i) (nf : ∀ i, 0 ≤ feed i)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (N G J : ℕ) (grade : J ≤ G) :
    let gain := 7*(blockExponent k/5120)
    let rate := registeredTerminalDriveExponent par
    let unit := registeredTerminalDrive cost feed
    let A := 2*unit (L+1)
    let γ := registeredTerminalLateExponent par L
    let atEnd := Fin.last (L+1)
    let rect := registeredPrimaryRectangles grid N G (L+1)
    0 ≤ A ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ (tests : Fin 2 → V) (balance : Fin (L+1+1) → SchwartzMap X (V →L[ℝ] ℂ))
      (delta : Fin (L+1) → SchwartzMap X (V →L[ℝ] ℂ)),
    let src := fun i : Fin (L+1) => balance i.castSucc+delta i
    balance 0 = 0 →
    (∀ i, RegisteredFineReading (rect i.castSucc) tests (delta i) (feed i*h^(rate i.val))) →
    (∀ i : Fin (L+1), ∀ value : ℝ, RegisteredFineReading (rect i.castSucc) tests (src i) value →
      RegisteredFineReading (rect i.succ) tests (balance i.succ) (cost i*h^(-par.η)*h^gain*value)) →
    (∀ i : Fin (L+1), ∃ value : ℝ,
      RegisteredFineReading (rect i.castSucc) tests (src i) value ∧
        h^(-par.η)*value ≤ (unit i.val+feed i)*h^(-3*par.η)) ∧
    ∀ (c : X) (d : Pos), ForcingJet J d univ univ
      (fun z => balance atEnd ((d:ℝ)⁻¹ • (z-c))) (A*h^γ) := by
  intro gain rate unit A γ atEnd rect
  have book := registered_terminal_balance_price (V:=V) par cost feed nc nf grid N G J grade
  refine ⟨book.1,?_⟩
  intro h hp small tests balance delta src zero inject visit
  let coeff := fun i => cost i*h^(-par.η)*h^gain
  let added := fun i => feed i*h^(rate i.val)
  let values := fun s : Fin (L+1+1) => registeredTerminalDrive coeff added s.val
  have head : values 0 = 0 := rfl
  have next (i : Fin (L+1)) : values i.succ = coeff i*(values i.castSucc+added i) := by
    change registeredTerminalDrive coeff added (i.val+1) = _
    rw [registeredTerminalDrive,dif_pos i.isLt] <;> rfl
  have price := book.2 h hp small values added head (fun _ => le_rfl) (fun i => (next i).le)
  have chain (s : Fin (L+1+1)) : RegisteredFineReading (rect s) tests (balance s) (values s) := by
    induction s using Fin.induction with
    | zero =>
      rw [zero,head]
      simp only [RegisteredFineReading,map_zero,mul_zero,le_refl,and_self,implies_true]
    | succ i ih =>
      rw [next i]
      exact visit i (values i.castSucc+added i) (ih.terminal_add (inject i))
  refine ⟨?_,price.2 tests balance (chain atEnd)⟩
  intro i
  exact ⟨values i.castSucc+added i,(chain i.castSucc).terminal_add (inject i),price.1 i⟩

#print axioms RegisteredFineReading.terminal_add
#print axioms registered_terminal_paid_table

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
