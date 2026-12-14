import CriticalEmbedding.Endpoint.LocalConstruction

/-!
# Schedule after an executed first exit

At stage zero keep the already purchased edge. No additional step is
requested after this edge passes. The subsequent blocks use the usual
finite continuation estimates, including the exit tests on each actual
successor. The run is returned for the original correction system.
-/

noncomputable section
open Filter GlobalEmbedding.Offline
open scoped Topology BigOperators
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Checks

variable {S L : Type*} [PseudoMetricSpace L]

private theorem first_schedule_forget
    {step : S → S → Prop} {test : S → Prop} {first start : S} {r k : ℕ} {x : S}
    (history : Continuing (fun p q => step p q ∧ (r = 0 → q = first)) test start k x) :
    Continuing step test start k x ∧ Continuing step (fun _ => False) start k x := by
  induction history with
  | zero => exact ⟨.zero,.zero⟩
  | next _ edge keep ih =>
    exact ⟨.next ih.1 edge.1 keep,.next ih.2 edge.1 id⟩

/-- A single measured exit at grade zero replaces every continuation
request at that grade. The bound on each later movement is still paid
from the quota of its own stage. -/
theorem exists_attained_after_first
    (sys : LocalCorrectionSystem S L) (analytic loss : ℕ → ℝ) (positive : ∀ r, 0 < analytic r)
    (guard : ℝ) (hg : 0 < guard) (start first : S) :
    let cap := localConstructionCap analytic sys.cost loss guard hg
    let priced := PricedBlockStep sys.raw sys.standard sys.amplitude sys.position sys.cost
    let test := fun r ↦ passesNextGrade (sys.residual r) (sys.placement r) sys.amplitude (cap (r+1))
    let enter := BlockEntrance sys.standard sys.amplitude sys.position sys.reference cap guard
    enter 0 start → sys.position start = sys.reference →
    priced 0 start first → test 0 first →
    (∀ r, 0 < r → ∀ x, sys.standard r x → 0 < sys.amplitude x → sys.amplitude x < 1 →
      sys.amplitude x ≤ cap r → dist sys.reference (sys.position x) < guard →
      ∃ y, priced r x y) →
    (∀ r, 0 < r → ∀ x, enter r x →
      ∃ Cs Cn δ κ : ℝ, 0 < δ ∧ 0 < κ ∧
        ∀ {k y z}, Continuing (priced r) (test r) x k y → priced r y z →
          sys.residual r z ≤ Cs * sys.amplitude y ^ (1/64:ℝ) ∧
          sys.placement r z ≤ Cs * sys.amplitude y ^ δ + Cn * sys.amplitude y ^ κ) →
    (∀ r x y, priced r x y → sys.residual r y ≤ 1 → sys.placement r y ≤ 1 →
      sys.standard (r+1) y) →
    ∃ run : AttainedLocalRun sys cap guard start, run.entry 1 = 1 ∧ run.state 1 = first := by
  intro cap priced test enter initial reference edge passed later higher upgrade
  let step (r : ℕ) (x y : S) := priced r x y ∧ (r = 0 → y = first)
  let admissible (r : ℕ) (x : S) := enter r x ∧ (r = 0 → x = start)
  have spec := localConstructionCap_spec analytic sys.cost loss guard hg positive
  have price (r : ℕ) (x : ℝ) (pos : 0 < x) (small : x ≤ cap r) :=
    ((spec r).2.2.2 x pos small).1
  have inside := continuing_inside_paid_neighbourhood sys.raw sys.standard
    sys.amplitude sys.position sys.cost cap sys.reference hg sys.cost_nonneg price
  have advance (r : ℕ) (x : S) (hx : admissible r x) {k : ℕ} {y : S}
      (history : Continuing (step r) (test r) x k y) : ∃ z, step r y z := by
    by_cases zero : r = 0
    · subst r
      cases history with
      | zero =>
        rw [hx.2 rfl]
        exact ⟨first,edge,fun _ => rfl⟩
      | next _ hop miss =>
        exact False.elim (miss ((hop.2 rfl).symm ▸ passed))
    · have chain : Continuing (priced r) (test r) x k y := (first_schedule_forget
        (r:=r) (first:=first) (step:=priced r) history).1
      obtain ⟨std,hp,hs,ht,_,near⟩ := inside r (test r) x hx.1 chain
      obtain ⟨z,hop⟩ := later r (Nat.pos_of_ne_zero zero) y std hp hs ht
        (near.trans (by linarith only [hg]))
      exact ⟨z,hop,fun eq => False.elim (zero eq)⟩
  have forced (r : ℕ) (x : S) (hx : admissible r x) :
      ∃ N : ℕ, ∀ {y z}, Continuing (step r) (test r) x N y → step r y z → test r z := by
    by_cases zero : r = 0
    · subst r
      refine ⟨0,?_⟩
      intro y z _ hop
      rw [hop.2 rfl]
      exact passed
    obtain ⟨Cs,Cn,δ,κ,hd,hk,est⟩ := higher r (Nat.pos_of_ne_zero zero) x hx.1
    obtain ⟨N,paid⟩ := forced_exit_of_high_estimates (priced r) (sys.residual r)
      (sys.placement r) sys.amplitude x (t:=cap (r+1)) (spec (r+1)).1 hd hk Cs Cn
      hx.1.2.1 hx.1.2.2.1 (fun _ _ stepAt => stepAt.2.2.2.1) est
    refine ⟨N,?_⟩
    intro y z history hop
    exact paid (first_schedule_forget (r:=r) (first:=first) (step:=priced r) history).1 hop.1
  have next (r : ℕ) (x : S) (hx : admissible r x) {k : ℕ} {y z : S}
      (history : Continuing (step r) (test r) x k y) (hop : step r y z)
      (done : test r z) : admissible (r+1) z := by
    have all : Continuing (priced r) (fun _ => False) x (k+1) z :=
      .next (first_schedule_forget (r:=r) (first:=first) (step:=priced r) history).2 hop.1 id
    obtain ⟨_,pos,small,_,paid,_⟩ := inside r (fun _ => False) x hx.1 all
    exact ⟨⟨upgrade r y z hop.1 done.1 done.2.1,pos,small,done.2.2,paid⟩,
      fun zero => False.elim (Nat.succ_ne_zero r zero)⟩
  obtain ⟨entry,state,zero,strict,base,starts,edges,tests,grades⟩ :=
    exists_scheduled_history step test admissible start ⟨initial,fun _ => rfl⟩ advance forced next
  have index : stageIndex entry 0 = 0 := by
    have atEntry := stageIndex_at_entry entry strict zero 0
    rwa [zero] at atEntry
  have chosen : state 1 = first := (edges 0).2 index
  have exits : entry 1 = 1 := by
    have check := tests 0
    rw [index,chosen] at check
    exact (check.mp passed).symm
  have amplitude (j : ℕ) : sys.amplitude (state (j+1)) =
      sys.amplitude (state j) ^ (65/32:ℝ) := (edges j).1.2.2.2.1
  have low (j : ℕ) : dist sys.reference (sys.position (state j)) < guard/4 := by
    let R := stageIndex entry j
    have paid (r : ℕ) (_ : r ≤ R) :=
      price r _ (starts r).1.2.1 (starts r).1.2.2.2.1
    have localPrice (r : ℕ) (_ : r ≤ R) (i : ℕ) (left : entry r ≤ i)
        (right : i < entry (r+1)) : dist (sys.position (state i)) (sys.position (state (i+1))) ≤
          sys.cost r * sys.amplitude (state i) ^ (1/3:ℝ) := by
      have eq := (stageIndex_eq_iff entry strict zero i r).2 ⟨left,right⟩
      simpa only [eq] using (edges i).1.2.2.2.2
    have hp : 0 < sys.amplitude (state 0) := by rw [base]; exact initial.2.1
    have hs : sys.amplitude (state 0) < 1 := by rw [base]; exact initial.2.2.1
    have travel := finite_prefix_movement_of_recurrence (fun i ↦ sys.position (state i))
      R entry zero (fun r _ => strict.monotone (Nat.le_succ r))
      (fun i ↦ sys.amplitude (state i)) sys.cost hg hp hs (fun r _ => sys.cost_nonneg r)
      (fun i _ => amplitude i) paid localPrice j (stageIndex_before_next entry strict j).le
    have anchor : sys.position (state 0) = sys.reference := by rw [base,reference]
    rw [anchor] at travel
    exact travel.2
  exact ⟨⟨entry,state,zero,strict,base,fun r => (starts r).1,fun j => (edges j).1.1,
    fun j => (edges j).1.2.1,amplitude,low,tests,grades⟩,exits,chosen⟩

end CriticalEmbedding.Endpoint
end
