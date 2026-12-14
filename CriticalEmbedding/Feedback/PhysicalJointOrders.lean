import CriticalEmbedding.Feedback.PhysicalMaterialGrades
import CriticalEmbedding.Endpoint.NativeOriginalCubature

/-! Purchase both the original cubature and the variable physical grid
before the first chart. The angular rule is elected only after the
enlarged material order, and its actual entry is used at that order.
The two quadrature orders belong to the two actual rules. Neither is
increased after the respective cells have been chosen. The last extra
derivative pays the offset map and its actual owner at the first grade. -/
noncomputable section
open Set Function
open scoped BigOperators Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Installation
open CriticalEmbedding.Feedback.PhysicalBand CriticalEmbedding.Endpoint.SpatialGaussianFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n stage levels : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

theorem selected_tail_material_orders
    (request : ℕ → Finset (ℕ × ℕ)) (P : PhysicalFeedbackParameters n stage)
    (N grid : ℕ) (degree : Fin levels → ℕ) (p ordinary last : ℕ) (target : ℝ) :
    let grade := selectedMaterialGrade request P N grid degree
    ∃ trunc budget first : ℕ, grade 0+1 ≤ budget ∧
      grade 0+1+514 ≤ max 1 budget+514 ∧
      historyMaterialDepth n grid N (fun t => grade t.succ) degree ≤ budget ∧
      0 < trunc ∧ registeredIntegralDepth n ordinary last trunc + p ≤ budget ∧
      registeredIntegralDepth n ordinary last trunc + 1 ≤ budget ∧
      ∀ angular ≥ first, ∃ high : registeredIterateDegree P budget target ≤ angular,
        ∀ (limit : ℕ → ℝ) (nn : ∀ J, 0 ≤ limit J) (r : ℝ) (nr : 0 ≤ r)
          (fees : ℕ → ℝ × ℝ) (C K cost : ℝ) (cn : 0 ≤ C) (kn : 0 ≤ K) (cp : 0 ≤ cost),
        ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
          h ≤ min ((registered_iterate_threshold P budget target angular high limit nn nr).choose:ℝ)
            ((registered_iterate_density_threshold P.beta_pos p fees).choose:ℝ) ∧
          h ≤ ((registered_tail_threshold stage last P.β C K cost cn kn cp).choose:ℝ) ∧
          ∀ price : ℝ, price ≤ h^(-registeredTailLoss stage last P.β) →
            ((h^(blockExponent stage/2))^trunc * 2) * price ≤ h^(9/8:ℝ) := by
  intro grade
  obtain ⟨trunc,old,least,pos,fit,more,buy⟩ := registered_actual_tail_orders P p ordinary last target
  let budget := selectedMaterialOrder request P N grid degree old + 1
  obtain ⟨_,prior,paid,_,depth,_⟩ := selected_material_orders request P N grid degree old
  have highGrid : grade 0+1 ≤ budget := Nat.succ_le_succ paid
  have extend : selectedMaterialOrder request P N grid degree old ≤ budget := Nat.le_succ _
  have earlier : old ≤ budget := prior.trans extend
  refine ⟨trunc,budget,max least (registeredIterateDegree P budget target),
    highGrid,Nat.add_le_add_right (highGrid.trans (le_max_right _ _)) 514,
    depth.trans extend,pos,fit.trans earlier,more.trans earlier,?_⟩
  intro angular large
  obtain ⟨above,high⟩ := max_le_iff.mp large
  obtain ⟨_,receipt⟩ := buy angular above
  refine ⟨high,?_⟩
  intro limit nn r nr fees C K cost cn kn cp
  obtain ⟨cap,entered⟩ := receipt limit nn r nr fees C K cost cn kn cp
  let rule := (registered_iterate_threshold P budget target angular high limit nn nr).choose
  refine ⟨⟨min (rule:ℝ) (cap:ℝ),lt_min rule.property cap.property⟩,?_⟩
  intro h hp small
  obtain ⟨before,tail,rest⟩ := entered h hp (small.trans (min_le_right ..))
  exact ⟨le_min (small.trans (min_le_left ..)) (before.trans (min_le_right ..)),tail,rest⟩

#print axioms selected_tail_material_orders
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
