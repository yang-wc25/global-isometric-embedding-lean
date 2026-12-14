import CriticalEmbedding.Feedback.OriginalRegisterReading

/-! The delayed inverse uses the same high table as the elected primary.
The last weighted step uses one level above the base order. Moving its
input two visits earlier pays for the clock derivative as well. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence
open scoped Classical BigOperators

/-- Entry i feeds edge i+2. The two unentered terms use only the
terminal rectangle and zeroth spatial moment. -/
def registeredTerminalVisitRectangle (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (N G J L i : ℕ) : Finset (ℕ × ℕ) :=
  let extra := registeredPrimarySectionSlots ids
  let H := fun s => registeredPrimaryOrder ids extra N G (L+1-s)
  if i+2 ≤ L then registeredPrimaryRequest ids extra (H (i+2)) else Finset.Iic (0,J)

private theorem terminal_grade_step (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N G : ℕ) :
    let g := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N G
    ∀ i, g i+1 ≤ g (i+1) := by
  intro g i
  have step := (registered_primary_orders ids (registeredPrimarySectionSlots ids) N G (i+1)).2.2
    0 (Nat.succ_pos _)
  have last : g (i+1-(0+1))+1 ≤ g (i+1-0) := step.2.2.2
  simpa only [Nat.zero_add,Nat.add_sub_cancel,Nat.sub_zero] using last

/-- Each outgoing request keeps N spare spatial moments, including the
final request. The cutoff uses the spare derivative of the purchased
order, and no step requests higher material than that order plus one. -/
theorem registered_terminal_weighted_orders (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (N G J L : ℕ) (wanted : J ≤ G) :
    let extra := registeredPrimarySectionSlots ids
    let g := registeredPrimaryOrder ids extra N G
    let available := g (L+2)
    let H := fun s => g (L+1-s)
    let req := fun s => registeredPrimaryRequest ids extra (H s)
    let visit := fun i : Fin (L+1) => registeredTerminalVisitRectangle ids N G J L i.val
    let P := fun i => (visit i).sup Prod.fst
    let m := fun i => (visit i).sup Prod.snd
    (∀ s : Fin (L+1), G ≤ H s.val ∧ H s.val+1 ≤ available ∧
      (req (s.val+1)).sup Prod.fst+N ≤ H s.val ∧
      (req (s.val+1)).sup Prod.snd ≤ H s.val) ∧
    (∀ l ≤ J, (0,l) ∈ req (L+1)) ∧
    (∀ i t : Fin (L+1), t.val ≤ i.val → m i+1 ≤ H t.val ∧ P i ≤ H t.val) ∧
    (∀ i, m i+2 ≤ available+1 ∧ m i ≤ available) ∧
    (∀ i : Fin (L+1), i.val+2 ≤ L → visit i = req (i.val+2)) ∧
    ∀ i : Fin (L+1), L-1 ≤ i.val → P i = 0 ∧ m i = J := by
  intro extra g available H req visit P m
  have step : ∀ i, g i+1 ≤ g (i+1) := terminal_grade_step ids N G
  have mono : Monotone g := monotone_nat_of_le_succ fun i => (Nat.le_succ _).trans (step i)
  have down : Antitone H := by
    intro a b hab
    exact mono (show L+1-b ≤ L+1-a by omega)
  have base : H (L+1) = G := by simp only [H,Nat.sub_self,g,registeredPrimaryOrder]
  have high (i : Fin (L+1)) : H i.val+1 ≤ available :=
    (step (L+1-i.val)).trans (mono (show L+1-i.val+1 ≤ L+2 by omega))
  have book := registered_primary_orders ids extra N G (L+1)
  have later (i : Fin (L+1)) (late : L-1 ≤ i.val) : P i = 0 ∧ m i = J := by
    have direct : visit i = Finset.Iic (0,J) := by
      simp only [visit,registeredTerminalVisitRectangle,if_neg (show ¬ i.val+2 ≤ L by omega)]
    have top : (0,J) ∈ visit i := by rw [direct]; exact Finset.mem_Iic.mpr le_rfl
    have bounds (z : ℕ × ℕ) (hz : z ∈ visit i) : z ≤ (0,J) :=
      Finset.mem_Iic.mp (by rw [← direct]; exact hz)
    have pn : (visit i).sup Prod.fst ≤ 0 := Finset.sup_le fun z hz => (bounds z hz).1
    have mn : (visit i).sup Prod.snd ≤ J := Finset.sup_le fun z hz => (bounds z hz).2
    exact ⟨Nat.eq_zero_of_le_zero pn,le_antisymm mn (Finset.le_sup (f:=Prod.snd) top)⟩
  have adj (i : Fin (L+1)) (before : i.val+2 ≤ L) : visit i = req (i.val+2) := by
    simp only [visit,registeredTerminalVisitRectangle,if_pos before,req,H,g,extra]
  have fits (i : Fin (L+1)) : m i+1 ≤ H i.val ∧ P i ≤ H i.val := by
    by_cases early : i.val+2 ≤ L
    · have next := book.2.2 (i.val+1) (by omega)
      have rise : H (i.val+1)+1 ≤ H i.val := (book.2.2 i.val i.isLt).2.2.2
      have radial : (req (i.val+2)).sup Prod.fst+N ≤ H (i.val+1) := next.1
      have deriv : (req (i.val+2)).sup Prod.snd ≤ H (i.val+1) := next.2.1
      unfold m P
      rw [adj i early]
      exact ⟨(Nat.succ_le_succ deriv).trans rise,
        ((Nat.le_add_right _ N).trans radial).trans (down (Nat.le_succ _))⟩
    obtain ⟨p,q⟩ := later i (by omega)
    rw [p,q]
    have next : H (i.val+1)+1 ≤ H i.val := (book.2.2 i.val i.isLt).2.2.2
    exact ⟨(Nat.succ_le_succ (wanted.trans (base.ge.trans (down (show i.val+1 ≤ L+1 from i.isLt))))).trans next,Nat.zero_le _⟩
  refine ⟨?_,?_,?_,?_,adj,later⟩
  · intro s
    have ready := book.2.2 s.val s.isLt
    exact ⟨base.ge.trans (down s.isLt.le),high s,ready.1,ready.2.1⟩
  · intro l hl
    unfold req
    rw [base]
    exact Finset.mem_union_right _ (Finset.mem_Iic.mpr
      ⟨Nat.zero_le _,(hl.trans wanted).trans (Nat.le_succ _)⟩)
  · intro i t before
    exact ⟨(fits i).1.trans (down before),(fits i).2.trans (down before)⟩
  · intro i
    have bound := (fits i).1.trans ((Nat.le_succ _).trans (high i))
    exact ⟨Nat.succ_le_succ bound,(Nat.le_succ _).trans bound⟩

#print axioms registeredTerminalVisitRectangle
#print axioms registered_terminal_weighted_orders

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
