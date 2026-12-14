import CriticalEmbedding.Feedback.PhysicalInstalledGrades

/-! Every occupied Hermite profile already pays the derivative needed by
the highest mixed source. The estimate uses the last mean order in the
actual reverse schedule, including its terminal band. -/

noncomputable section
open Set Function Manifold GlobalEmbedding.Paper
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Convergence CriticalEmbedding.Installation
open CriticalEmbedding.Endpoint.SpatialGaussianFamily
set_option backward.isDefEq.respectTransparency false

variable {n stage levels : ℕ}

theorem history_velocity_grade (m L levels : ℕ) (need : ℕ → ℕ) :
    let N := quarticFeedbackBase m L (0 : Fin 2).castSucc
    let grade := historyGrade levels N need
    ∀ t : Fin levels, N ≤ grade t.succ ∧
      quarticFeedbackOrder m L+1 ≤ 8*(grade t.succ+1)+1 := by
  intro N grade t
  have bound : N ≤ grade t.succ := by
    change N ≤ historyBackward N need (levels-t.succ.val)
    cases (levels-t.succ.val) with
    | zero => exact le_rfl
    | succ j =>
      change N ≤ max (N+3) _
      exact (Nat.le_add_right N 3).trans (le_max_left _ _)
  have value : N = m+2*(L+1) := (quarticFeedbackBase_values m L).1
  refine ⟨bound,?_⟩
  unfold quarticFeedbackOrder
  omega

theorem installed_velocity_grades
    (request : ℕ → Finset (ℕ × ℕ)) (par : PhysicalFeedbackParameters n stage)
    (m grid budget : ℕ) :
    let L := nativeGridFeedbackDepth n stage
    let N := quarticFeedbackBase m L (0 : Fin 2).castSucc
    let grade := selectedMaterialGrade request par N grid (fun _ : Fin levels => grid)
    grade 0+1 ≤ budget →
    ∀ t : Fin levels, ∀ p : ℕ,
      let base := 8*(grade t.succ+1)+1
      let profile := historyProfileOrder request (historyProfileMoments par) base (2*L+1+1-p)
      quarticFeedbackOrder m L+1 ≤ profile ∧ profile+1 ≤ budget ∧
      quarticFeedbackOrder m L+2 ≤ budget ∧
      ∀ i, quarticFeedbackSourceOrder m L i+1 ≤ profile := by
  intro L N grade bought t p base profile
  let degree := fun _ : Fin levels => grid
  let extra := fun j => historyLayerOrder n N grid j + Finset.univ.sup degree
  have high : quarticFeedbackOrder m L+1 ≤ base :=
    (history_velocity_grade m L levels (historyProfileDemand request par extra) t).2
  obtain ⟨_,_,_,_,_,steps⟩ :=
    installed_material_grades (levels:=levels) request par N grid budget 0 bought
  obtain ⟨_,_,before,_,fit,_,rows,_⟩ := steps t
  have enough : quarticFeedbackOrder m L+1 ≤ profile := high.trans (rows p).1
  have cut : profile+1 ≤ budget :=
    (rows p).2.trans ((Nat.le_succ _).trans (fit.trans ((Nat.le_succ _).trans before)))
  exact ⟨enough,cut,(Nat.succ_le_succ enough).trans cut,
    fun i => (Nat.succ_le_succ (quarticFeedbackSourceOrder_le m L i)).trans enough⟩

#print axioms history_velocity_grade
#print axioms installed_velocity_grades

end CriticalEmbedding.Feedback.PhysicalBand
