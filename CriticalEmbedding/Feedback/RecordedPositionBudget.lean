import CriticalEmbedding.Endpoint.QuarticWeightEndpoint

/-!
# Cumulative displacement on a recorded physical prefix

Each spent amplitude is charged at exponent one third. The difference
from the true velocity exponent stays available as a gain in the
initial amplitude. Clipping the unused part of the current geometric
series at the stage quota allows an exit even before any new threshold
test on its destination.
-/

noncomputable section

open Set Manifold Bundle Filter Topology GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1

private def unspent (C x : ℝ) : ℝ :=
  C * x^(1/3:ℝ) / (1 - x^((1/3:ℝ)*(65/32-1)))

private theorem next_power_le {x y : ℝ} (hx : 0 < x) (small : x < 1)
    (step : y = x^(65/32:ℝ)) : y ≤ x := by
  rw [step]
  exact (Real.rpow_le_rpow_of_exponent_ge hx small.le (show (1:ℝ) ≤ 65/32 by norm_num)).trans_eq
    (Real.rpow_one _)

/-- One step uses at most the decrease of the geometric bound. -/
private theorem unspent_drop {C x y : ℝ} (hC : 0 ≤ C) (hx : 0 < x) (small : x < 1)
    (hy : 0 < y) (step : y = x^(65/32:ℝ)) :
    C*x^(1/3:ℝ) + unspent C y ≤ unspent C x := by
  let d : ℝ := (1/3)*(65/32-1)
  have hd : 0 < d := by norm_num [d]
  have denominator : 0 < 1-x^d := sub_pos.mpr (Real.rpow_lt_one hx.le small hd)
  have monotone : 1-x^d ≤ 1-y^d :=
    sub_le_sub_left (Real.rpow_le_rpow hy.le (next_power_le hx small step) hd.le) 1
  have next : y^(1/3:ℝ) = x^(1/3:ℝ)*x^d := by
    rw [step,← Real.rpow_mul hx.le,← Real.rpow_add hx]
    exact congrArg (fun v : ℝ ↦ x^v) (by norm_num [d])
  have pay : unspent C y ≤ C*y^(1/3:ℝ)/(1-x^d) :=
    div_le_div_of_nonneg_left (mul_nonneg hC (Real.rpow_nonneg hy.le _)) denominator monotone
  refine (add_le_add le_rfl pay).trans_eq ?_
  change C*x^(1/3:ℝ) + C*y^(1/3:ℝ)/(1-x^d) = C*x^(1/3:ℝ)/(1-x^d)
  rw [next]
  apply (eq_div_iff denominator.ne').mpr
  rw [add_mul,div_mul_cancel₀ _ denominator.ne']
  ring

private def credit (C ρ : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  min (unspent C x) (movementQuota ρ r)

private theorem credit_nonneg {C ρ x : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (r : ℕ)
    (hx : 0 < x) (small : x < 1) : 0 ≤ credit C ρ r x :=
  le_min (div_nonneg (mul_nonneg hC (Real.rpow_nonneg hx.le _))
    (sub_nonneg.mpr (Real.rpow_le_one hx.le small.le (by norm_num))))
    (by unfold movementQuota; positivity)

private theorem credit_step {C ρ x y a b h d : ℝ} {r : ℕ} (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hx : 0 < x) (small : x < 1) (hy : 0 < y)
    (step : y = x^(65/32:ℝ)) (entry : x ≤ movementThreshold C ρ hρ r)
    (earlier : x ≤ h) (hd : 0 ≤ d) (changeBound : b ≤ a+C*x^((1/3:ℝ)+d)) :
    b + h^d*credit C ρ r y ≤ a + h^d*credit C ρ r x := by
  have cost : unspent C x ≤ movementQuota ρ r := (movementThreshold_spec C ρ hρ r).2.2 x hx entry
  have charge : C*x^(1/3:ℝ) + credit C ρ r y ≤ credit C ρ r x := by
    show _ ≤ min (unspent C x) (movementQuota ρ r)
    rw [min_eq_left cost]
    exact (add_le_add le_rfl (min_le_left _ _)).trans (unspent_drop hC hx small hy step)
  have bound : C*x^((1/3:ℝ)+d) ≤ h^d*(C*x^(1/3:ℝ)) := by
    rw [Real.rpow_add hx,← mul_assoc,mul_comm _ (x^d)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le earlier hd)
      (mul_nonneg hC (Real.rpow_nonneg hx.le _))
  refine (add_le_add (changeBound.trans (add_le_add le_rfl bound)) le_rfl).trans ?_
  rw [add_assoc,← mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left charge (Real.rpow_nonneg (hx.le.trans earlier) _))

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]
  {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
  {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {blocks : PhysicalTransferBlocks ag}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {σ ρ : ℝ} {hρ : 0 < ρ} {β analytic : ℕ → ℝ} {r : ℕ}

local notation "State" => PhysicalIterationState (n:=n) (M:=M)

/-- Sum the contributions up to a recorded observation. The charge is
tested at each edge source, including the last edge of each stage. No
bound on the length of a block or on the final state's amplitude relative
to a newly entered threshold is needed. -/
theorem recorded_prefix_budget
    {start p : PhysicalIterationState (n:=n) (M:=M)}
    {record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
      PhysicalIterationState (n:=n) (M:=M) → Prop}
    (trace : (finiteExitSystem ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ).Reached record start r p)
    (Q : State → ℝ) (initial : Q start ≤ 0) {d : ℝ} (hd : 0 ≤ d)
    (charge : ∀ i x y, PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ i x y →
      Q y ≤ Q x + (blocks.block i).velocityPrice*x.amplitude^((1/3:ℝ)+d)) :
    Q p < start.amplitude^d*(ρ/4) := by
  let factor := start.amplitude^d
  have pos : 0 < factor := Real.rpow_pos_of_pos start.positive _
  let remain := fun i (x : State) ↦ credit (blocks.block i).velocityPrice ρ i x.amplitude
  let spent := fun i ↦ ∑ j ∈ Finset.range i, movementQuota ρ j
  let fits := fun i (x : State) ↦ x.amplitude ≤ start.amplitude ∧
    Q x + factor*remain i x ≤ factor*spent (i+1)
  have repeatStep {i : ℕ} {x y : State} (before : fits i x)
      (edge : PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β
        (finiteExitCap ag blocks analytic ρ hρ) ρ i x y) : fits i y := by
    have cap : finiteExitCap ag blocks analytic ρ hρ i ≤
        movementThreshold (blocks.block i).velocityPrice ρ hρ i :=
      (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨(next_power_le x.positive x.small edge.amplitude).trans before.1,
      (credit_step hρ (blocks.block i).velocityPrice.property x.positive x.small y.positive
        edge.amplitude (edge.entry.trans cap) before.1 hd (charge i x y edge)).trans before.2⟩
  have earlier {i : ℕ} {x : State} (ok : fits i x) : Q x ≤ factor*spent (i+1) :=
    (le_add_of_nonneg_right (mul_nonneg pos.le
      (credit_nonneg (blocks.block i).velocityPrice.property hρ i x.positive x.small))).trans ok.2
  have enter {i : ℕ} {x : State} (past : Q x ≤ factor*spent i)
      (small : x.amplitude ≤ start.amplitude) : fits i x := by
    refine ⟨small,?_⟩
    have more : spent (i+1) = spent i + movementQuota ρ i := by
      dsimp only [spent]
      rw [Finset.sum_range_succ]
    rw [more,mul_add]
    exact add_le_add past (mul_le_mul_of_nonneg_left (min_le_right _ _) pos.le)
  have ok : fits r p := by
    induction trace with
    | initial =>
      refine enter ?_ le_rfl
      simpa only [spent,Finset.range_zero,Finset.sum_empty,mul_zero] using initial
    | step _ edge _ ih => exact repeatStep ih edge
    | exit _ edge _ _ _ ih =>
      have here := repeatStep ih edge
      exact enter (earlier here) here.1
  exact (earlier ok).trans_lt (mul_lt_mul_of_pos_left (movementQuota_prefix_lt hρ (r+1)) pos)

/-- Actual displacement of the physical position from its zero start.
Every return and every advance is included with its own velocity price. -/
theorem recorded_position_gain {p : PhysicalIterationState (n:=n) (M:=M)}
    {h : ℝ} {hp : 0 < h} {small : h < 1}
    {record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
      PhysicalIterationState (n:=n) (M:=M) → Prop}
    (trace : (finiteExitSystem ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ).Reached record
        (PhysicalIterationState.first h hp small) r p) (x : M) :
    ‖p.position x‖ < h^(1/15:ℝ)*(ρ/4) := by
  have zero : ‖(PhysicalIterationState.first (n:=n) (M:=M) h hp small).position x‖ ≤ 0 :=
    (norm_zero : ‖(0 : CriticalEmbedding.E (criticalDim n))‖ = 0).le
  refine recorded_prefix_budget trace (fun q ↦ ‖q.position x‖) zero
    (show (0:ℝ) ≤ 1/15 by norm_num) ?_
  intro i u v edge
  have add : v.position x = u.position x + PhysicalIterationState.move u v x := by
    rw [u.install v,Pi.add_apply]
  rw [add,show (1/3:ℝ)+1/15 = 2/5 by norm_num]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (edge.value x))

#print axioms recorded_prefix_budget
#print axioms recorded_position_gain

end CriticalEmbedding.Endpoint
end
