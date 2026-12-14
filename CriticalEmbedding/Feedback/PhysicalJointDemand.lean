import CriticalEmbedding.Feedback.PhysicalJointOrders

/-! At the actual ordinary cubature order, buy a single angular
requirement before choosing the rule. The returned gap pays the
original freezing and all the new mixed jets. The same threshold
also pays the density, truncation and fine-room estimates. -/

noncomputable section
open Set Function
open scoped BigOperators Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Installation
open CriticalEmbedding.Feedback.PhysicalBand CriticalEmbedding.Endpoint.SpatialGaussianFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {n stage levels : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

theorem selected_tail_material_demand
    (request : ℕ → Finset (ℕ × ℕ)) (P : PhysicalFeedbackParameters n stage)
    (N grid : ℕ) (degree : Fin levels → ℕ) (p ordinary last : ℕ) (required : ℝ) :
    let grade := selectedMaterialGrade request P N grid degree
    let loss := (blockExponent stage/2+2*P.β)*(n:ℝ)
    ∃ trunc budget : ℕ, grade 0+1 ≤ budget ∧
      historyMaterialDepth n grid N (fun t => grade t.succ) degree ≤ budget ∧
      0 < trunc ∧ registeredIntegralDepth n ordinary last trunc + p ≤ budget ∧
      registeredIntegralDepth n ordinary last trunc + 1 ≤ budget ∧
      ∃ more : ℝ, required ≤ more ∧
      ∀ angular : ℕ, more < ((angular+1:ℕ):ℝ)*P.β →
        required < ((angular+1:ℕ):ℝ)*P.β ∧
        loss+P.β*((ordinary:ℝ)+1) ≤ P.β*((angular:ℝ)+1) ∧
        last+(last+ordinary+1)+n+2 ≤ budget ∧ last+ordinary ≤ angular ∧
        budget ≤ angular ∧
        (∀ t : Fin levels, max (grade t.succ+grid+n+1) (N+3) + degree t ≤ angular) ∧
        ∃ high : registeredIterateDegree P budget 0 ≤ angular,
        ∀ (limit : ℕ → ℝ) (nn : ∀ J, 0 ≤ limit J) (r : ℝ) (nr : 0 ≤ r)
          (fees : ℕ → ℝ × ℝ) (C K cost : ℝ) (cn : 0 ≤ C) (kn : 0 ≤ K) (cp : 0 ≤ cost),
        ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (cap:ℝ) →
          let e := blockExponent stage
          let τ := h^P.β
          let active := C*h^(-(e/1024))
          h ≤ min ((registered_iterate_threshold P budget 0 angular high limit nn nr).choose:ℝ)
            ((registered_iterate_density_threshold P.beta_pos p fees).choose:ℝ) ∧
          h ≤ ((registered_tail_threshold stage last P.β C K cost cn kn cp).choose:ℝ) ∧
          (∀ price : ℝ, price ≤ h^(-registeredTailLoss stage last P.β) →
            ((h^(e/2))^trunc * 2) * price ≤ h^(9/8:ℝ)) ∧
          τ * (1 + ∑ j : Fin (p+1), ∑ s : Fin j.val, |(fees (s.val+1)).2|) ≤ 1/2 ∧
          ((h^(e/2))^trunc * 2) * ((1/τ)^last*(active*(cost/τ^2))) ≤ h^(9/8:ℝ) ∧
          ∀ J ≤ budget, ∀ w d step : Pos, (w:ℝ) = Real.sqrt (h^e) →
            (d:ℝ) = Real.sqrt (h^(e+2*P.β)) → (step:ℝ) = (d:ℝ)*τ →
            (step:ℝ) ≤ d ∧ (w:ℝ)/(d:ℝ) * ((step:ℝ)/(d:ℝ)) = 1 ∧
            ∀ charge : ℝ, charge ≤ limit J * h^(-loss) * (r*τ)^(angular+1) →
              |((step:ℝ)/(d:ℝ))^n| * ((max 1 ((w:ℝ)/(d:ℝ)))^J * charge) ≤ 1 := by
  intro grade loss
  obtain ⟨trunc,budget,first,order,_,rank,pos,fit,extra,buy⟩ :=
    selected_tail_material_orders request P N grid degree p ordinary last 0
  let expenditure := loss + P.β*((ordinary:ℝ)+1)
  let more := max required (max ((first:ℝ)*P.β) expenditure)
  have old : required ≤ more := le_max_left _ _
  refine ⟨trunc,budget,order,rank,pos,fit,extra,more,old,?_⟩
  intro angular gap
  have first_lt : (first:ℝ)*P.β < ((angular+1:ℕ):ℝ)*P.β :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt gap
  have smaller : (first:ℝ) < ((angular+1:ℕ):ℝ) :=
    lt_of_mul_lt_mul_right first_lt P.beta_pos.le
  have nat : first < angular+1 := by exact_mod_cast smaller
  have paid : expenditure < ((angular+1:ℕ):ℝ)*P.β :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt gap
  obtain ⟨high,settle⟩ := buy angular (Nat.le_of_lt_succ nat)
  obtain ⟨mixed,ordinaryFit⟩ := registered_freezing_orders P pos extra high
  have purchased := registered_iterate_degree_dominates P high
  refine ⟨old.trans_lt gap,?_,mixed,ordinaryFit,purchased,?_,high,?_⟩
  · simpa only [expenditure,Nat.cast_add,Nat.cast_one,mul_comm] using paid.le
  · intro t
    exact (((history_material_depth grid N budget (fun i => grade i.succ) degree).mp rank t).1).trans
      purchased
  intro limit nn r nr fees C K cost cn kn cp
  obtain ⟨cap,enter⟩ := settle limit nn r nr fees C K cost cn kn cp
  refine ⟨cap,?_⟩
  intro h hp small low e τ active
  obtain ⟨under,tail,charge⟩ := enter h hp low
  have density := (registered_iterate_density_threshold P.beta_pos p fees).choose_spec
    h hp (under.trans (min_le_right _ _))
  have price := (registered_tail_threshold stage last P.β C K cost cn kn cp).choose_spec
    h hp small tail
  refine ⟨under,tail,charge,density,charge _ price.2.2.2,?_⟩
  intro J hj w d step width fine spacing
  obtain ⟨enough,threshold⟩ := (registered_iterate_threshold P budget 0 angular high limit nn nr).choose_spec J hj
  have result := ((registered_fine_room_degree P J loss 0).choose_spec
    angular enough (limit J) r (nn J) nr).choose_spec
      h hp small ((under.trans (min_le_left _ _)).trans threshold) w d step width fine spacing
  simpa only [Real.rpow_zero] using result

#print axioms selected_tail_material_demand
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
