import CriticalEmbedding.Feedback.HistoryLayerWindow
import CriticalEmbedding.Feedback.PhysicalMaterialDepth

/-! A single prior order for different retained degrees on every band.
The same backward recursion pays the derivative of each material row
and the two translated rectangle orders. It is enough to purchase its
value at the first point together with the earlier material request. -/

noncomputable section
open Set Function
open scoped BigOperators Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation Endpoint.SpatialGaussianFamily
variable {n stage levels : ℕ}

def selectedMaterialGrade (request : ℕ → Finset (ℕ × ℕ))
    (par : PhysicalFeedbackParameters n stage) (N q : ℕ) (degree : Fin levels → ℕ) :
    Fin (levels+1) → ℕ :=
  let extra := fun J => historyLayerOrder n N q J + Finset.univ.sup degree
  historyGrade levels N (historyProfileDemand request par extra)

def selectedMaterialOrder (request : ℕ → Finset (ℕ × ℕ))
    (par : PhysicalFeedbackParameters n stage) (N q : ℕ) (degree : Fin levels → ℕ)
    (old : ℕ) : ℕ :=
  max old (selectedMaterialGrade request par N q degree 0)

theorem selected_material_orders (request : ℕ → Finset (ℕ × ℕ))
    (par : PhysicalFeedbackParameters n stage) (N q : ℕ) (degree : Fin levels → ℕ)
    (old : ℕ) :
    let grade := selectedMaterialGrade request par N q degree
    let material := selectedMaterialOrder request par N q degree old
    let L := 2*nativeGridFeedbackDepth n stage+1
    grade (Fin.last levels) = N ∧
    old ≤ material ∧ grade 0 ≤ material ∧
    historyMaterialDepth n q N (fun t => grade t.succ) degree ≤ grade 0 ∧
    historyMaterialDepth n q N (fun t => grade t.succ) degree ≤ material ∧
    ∀ t : Fin levels,
      let J := grade t.succ
      let base := 8*(J+1)+1
      let need := historyProfileOrder request (historyProfileMoments par) base (L+1+1)
      let order := max (J+q+n+1) (N+3) + degree t
      need+1 ≤ grade t.castSucc ∧ order ≤ grade t.castSucc ∧
      grade t.castSucc ≤ grade 0 ∧
      J+1+degree t ≤ order ∧ N+3+degree t ≤ order ∧
      ∀ p ≤ degree t, ∀ b ≤ J, ∀ j ≤ degree t-p,
        b+(degree t-p-j+1)+j ≤ order-p := by
  intro grade material L
  obtain ⟨last,step⟩ := history_layer_orders request par levels N q (Finset.univ.sup degree)
  have fit (t : Fin levels) :
      max (grade t.succ+q+n+1) (N+3) + degree t ≤ grade t.castSucc :=
    (Nat.add_le_add_left (Finset.le_sup (f:=degree) (Finset.mem_univ t)) _).trans (step t).2.1
  have whole : historyMaterialDepth n q N (fun t => grade t.succ) degree ≤ grade 0 := by
    apply Finset.sup_le
    intro t _
    exact (fit t).trans (step t).2.2.1
  have first : grade 0 ≤ material := le_max_right _ _
  refine ⟨last,le_max_left _ _,first,whole,whole.trans first,?_⟩
  intro t J base need order
  refine ⟨(step t).1,fit t,(step t).2.2.1,?_,?_,?_⟩
  · unfold order
    omega
  · unfold order
    omega
  · intro p hp b hb j hj
    unfold order
    omega

#print axioms selectedMaterialGrade
#print axioms selectedMaterialOrder
#print axioms selected_material_orders
end CriticalEmbedding.Feedback.PhysicalBand
