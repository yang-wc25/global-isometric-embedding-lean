import CriticalEmbedding.Feedback.PhysicalMaterialGrades

/-! # The existing profiles cover the full mixed source order

Every band's profile has already paid for eight times its receiving
grade. The smallest receiving grade is the first mixed base grade.
This pays the full three-stage source order, its derivative and the
corresponding original row and cutoff orders without selecting a new
profile, moment rule or material request.
-/

noncomputable section
open Set Function
open scoped BigOperators Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation

theorem history_grade_floor (depth N : ℕ) (need : ℕ → ℕ)
    (i : Fin (depth+1)) : N ≤ historyGrade depth N need i := by
  have lower (k : ℕ) : N ≤ historyBackward N need k := by
    cases k with
    | zero => exact le_rfl
    | succ k =>
      change N ≤ max (N+3) _
      exact (Nat.le_add_right N 3).trans (le_max_left _ _)
  exact lower _

/-- Even four times the complete source order fits in the already
chosen profile order. This estimate needs no lower bound on the depth. -/
theorem physical_profile_source_order (m L J : ℕ)
    (enough : quarticFeedbackBase m L 0 ≤ J) :
    4*(quarticFeedbackOrder m L+1)+1 ≤ 8*(J+1)+1 := by
  simp only [quarticFeedbackBase,quarticFeedbackOrder] at *
  norm_num at enough ⊢
  omega

variable {n stage levels : ℕ}

/-- Read all source, row and cutoff orders from the same backward
schedule. The material purchase is the existing one, not an additional
high-order hypothesis on the later physical field. -/
theorem physical_full_profile_orders (request : ℕ → Finset (ℕ × ℕ))
    (par : PhysicalFeedbackParameters n stage) (m q old : ℕ)
    (degree : Fin levels → ℕ) (positive : 0 < levels) :
    let L := nativeGridFeedbackDepth n stage
    let N := quarticFeedbackBase m L (0 : Fin 2).castSucc
    let full := quarticFeedbackOrder m L
    let grade := selectedMaterialGrade request par N q degree
    let material := selectedMaterialOrder request par N q degree old
    full+2 ≤ material ∧
    (∀ i : Fin 3, quarticFeedbackSourceOrder m L i+2 ≤ material) ∧
    ∀ t : Fin levels, ∀ p : ℕ,
      let profile := historyProfileOrder request (historyProfileMoments par)
        (8*(grade t.succ+1)+1) (2*L+1+1-p)
      full+1 ≤ profile ∧ 4*(full+1)+1 ≤ profile ∧ profile+1 ≤ material := by
  intro L N full grade material
  let extra := fun J => historyLayerOrder n N q J + Finset.univ.sup degree
  have first : grade 0 ≤ material := le_max_right _ _
  have estimates (t : Fin levels) (p : ℕ) :
      let profile := historyProfileOrder request (historyProfileMoments par)
        (8*(grade t.succ+1)+1) (2*L+1+1-p)
      full+1 ≤ profile ∧ 4*(full+1)+1 ≤ profile ∧ profile+1 ≤ material := by
    intro profile
    have low : N ≤ grade t.succ :=
      history_grade_floor levels N (historyProfileDemand request par extra) t.succ
    have receipt := history_profile_schedule request par extra N levels t
    have ample : 4*(full+1)+1 ≤ profile :=
      (physical_profile_source_order m L (grade t.succ) low).trans
        (receipt.2.2.2.2.1 p).1
    have cut : profile+1 ≤ material :=
      (receipt.2.2.2.2.1 p).2.trans ((Nat.le_succ _).trans
        (receipt.2.2.1.trans (receipt.2.2.2.1.trans first)))
    exact ⟨by omega,ample,cut⟩
  have materialPaid : full+2 ≤ material := by
    have receipt := estimates ⟨0,positive⟩ 0
    omega
  refine ⟨materialPaid,?_,estimates⟩
  intro i
  exact (Nat.add_le_add_right (quarticFeedbackSourceOrder_le m L i) 2).trans materialPaid

#print axioms history_grade_floor
#print axioms physical_profile_source_order
#print axioms physical_full_profile_orders

end CriticalEmbedding.Feedback.PhysicalBand
