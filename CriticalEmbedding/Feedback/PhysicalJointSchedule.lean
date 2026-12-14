import CriticalEmbedding.Feedback.PhysicalJointDemand
import CriticalEmbedding.Feedback.StencilOrder

/-! Choose material orders for all stages before the first chart.
The earlier ordinary degree and its final rectangle remain in the
ordinary cubature. The spatial rule uses its own positive order, also
used in each of its two Taylor expansions. Only the enlarged material
request enters the angular election. The final cap can be evaluated
on the actual row prices before the failed state is known. -/

noncomputable section
open Set Function
open scoped BigOperators Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Installation
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Endpoint.SpatialGaussianFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {n : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

theorem physical_joint_schedule
    (par : ∀ k, PhysicalFeedbackParameters n k)
    (request : ℕ → Finset (ℕ × ℕ)) (p tail N fine q₀ : ℕ → ℕ) (required : ℕ → ℝ)
    (old : ∀ k, (9/8:ℝ) < ((q₀ k+1:ℕ):ℝ)*(par k).β) :
    let depth := fun k => (refinement_depth k).choose
    let grid := fun k => (stencil_order (par k) (refinement_depth k).choose_spec.1).choose
    let grade := fun k => selectedMaterialGrade request (par k) (N k) (grid k)
      (fun _ : Fin (depth k) => grid k)
    let q := fun k => max (q₀ k) (fine k+1)
    let last := fun k => tail k+q k+5
    ∃ trunc material : ℕ → ℕ,
    (∀ k, (9/8:ℝ) < (par k).β*((q k:ℝ)+1) ∧ 0 < trunc k ∧ fine k+1 ≤ q k ∧
      registeredIntegralDepth n (q k) (last k) (trunc k)+p k ≤ material k ∧
      registeredIntegralDepth n (q k) (last k) (trunc k)+1 ≤ material k ∧
      0 < grid k ∧ blockExponent k/640 ≤ stepExponent (par k) (depth k)*(grid k:ℝ) ∧
      grade k 0+1 ≤ material k ∧
      historyMaterialDepth n (grid k) (N k) (fun i : Fin (depth k) => grade k i.succ)
        (fun _ => grid k) ≤ material k) ∧
    ∃ more : ℕ → ℝ, (∀ k, required k ≤ more k) ∧
    ∀ degrees : ℕ → ℕ, (∀ k, more k < ((degrees k+1:ℕ):ℝ)*(par k).β) →
      (∀ k, required k < ((degrees k+1:ℕ):ℝ)*(par k).β ∧
        (blockExponent k/2+2*(par k).β)*(n:ℝ)+(par k).β*((q k:ℝ)+1) ≤
          (par k).β*((degrees k:ℝ)+1) ∧
        last k+q k ≤ degrees k ∧ material k ≤ degrees k ∧
        ∀ i : Fin (depth k), max (grade k i.succ+grid k+n+1) (N k+3)+grid k ≤ degrees k) ∧
      ∃ high : ∀ k, registeredIterateDegree (par k) (material k) 0 ≤ degrees k,
      ∀ k (limit : ℕ → ℝ) (nn : ∀ J, 0 ≤ limit J) (r : ℝ) (nr : 0 ≤ r)
        (fees : ℕ → ℝ × ℝ) (C K cost : ℝ) (cn : 0 ≤ C) (kn : 0 ≤ K) (cp : 0 ≤ cost)
        (fourth gridCap observer : Pos),
      ∃ entry : Pos, (entry:ℝ) ≤ fourth ∧ (entry:ℝ) ≤ gridCap ∧ (entry:ℝ) ≤ observer ∧
        ∀ h : ℝ, 0 < h → h ≤ (entry:ℝ) →
          h ≤ min ((registered_iterate_threshold (par k) (material k) 0
            (degrees k) (high k) limit nn nr).choose:ℝ)
            ((registered_iterate_density_threshold (par k).beta_pos (p k) fees).choose:ℝ) ∧
          h ≤ ((registered_tail_threshold k (last k) (par k).β C K cost cn kn cp).choose:ℝ) ∧
          (∀ price : ℝ, price ≤ h^(-registeredTailLoss k (last k) (par k).β) →
            ((h^(blockExponent k/2))^(trunc k) * 2) * price ≤ h^(9/8:ℝ)) ∧
          h^(par k).β * (1 + ∑ j : Fin (p k+1), ∑ s : Fin j.val, |(fees (s.val+1)).2|) ≤ 1/2 := by
  intro depth grid grade q last
  choose trunc material receipt using fun k : ℕ =>
    selected_tail_material_demand request (par k) (N k) (grid k)
      (fun _ : Fin (depth k) => grid k) (p k) (q k) (last k) (required k)
  refine ⟨trunc,material,?_,?_⟩
  · intro k
    obtain ⟨rank,fit,pos,rows,extra,_⟩ := receipt k
    obtain ⟨positive,order⟩ := (stencil_order (par k) (refinement_depth k).choose_spec.1).choose_spec
    refine ⟨?_,pos,le_max_right _ _,rows,extra,positive,order,rank,fit⟩
    have low : (9/8:ℝ) < (par k).β*((q₀ k:ℝ)+1) := by
      simpa only [Nat.cast_add,Nat.cast_one,mul_comm] using old k
    exact low.trans_le (mul_le_mul_of_nonneg_left
      (add_le_add (Nat.cast_le.mpr (show q₀ k ≤ q k from le_max_left _ _)) le_rfl)
      (par k).beta_pos.le)
  choose more ask using fun k : ℕ => (receipt k).2.2.2.2.2
  refine ⟨more,fun k => (ask k).1,?_⟩
  intro degrees gap
  have paid := fun k : ℕ => (ask k).2 (degrees k) (gap k)
  refine ⟨?_,?_⟩
  · intro k
    obtain ⟨prior,angular,_,ordinary,enough,layers,_⟩ := paid k
    exact ⟨prior,angular,ordinary,enough,layers⟩
  choose high settle using fun k : ℕ => (paid k).2.2.2.2.2.2
  refine ⟨high,?_⟩
  intro k limit nn r nr fees C K cost cn kn cp fourth gridCap observer
  obtain ⟨cap,enter⟩ := settle k limit nn r nr fees C K cost cn kn cp
  let entry : Pos := ⟨min (min (fourth:ℝ) (gridCap:ℝ))
    (min (observer:ℝ) (min 1 (cap:ℝ))),
    lt_min (lt_min fourth.property gridCap.property)
      (lt_min observer.property (lt_min zero_lt_one cap.property))⟩
  have left : (entry:ℝ) ≤ min (fourth:ℝ) (gridCap:ℝ) := min_le_left _ _
  have right : (entry:ℝ) ≤ min (observer:ℝ) (min 1 (cap:ℝ)) := min_le_right _ _
  refine ⟨entry,left.trans (min_le_left ..),left.trans (min_le_right ..),
    right.trans (min_le_left ..),?_⟩
  intro h hp small
  obtain ⟨unit,under⟩ := le_min_iff.mp ((small.trans right).trans (min_le_right ..))
  obtain ⟨width,tailPaid,loss,density,_⟩ := enter h hp unit under
  exact ⟨width,tailPaid,loss,density⟩

#print axioms physical_joint_schedule
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
