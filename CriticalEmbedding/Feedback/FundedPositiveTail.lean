import CriticalEmbedding.Feedback.DemandTests

noncomputable section
namespace CriticalEmbedding.Convergence

section FundedTailChoice
local notation "PosReal" => {v : ℝ // 0 < v}

/-- For each positive block first choose the upper bound on the attained
amplitude. Then use the selection threshold at this very bound to tighten
the analytic budget. The charge may depend on the entire installation. -/
theorem funded_positive_tail {budget : ℕ → ℝ} (positive : ∀ r, 0 < budget r)
    (t : ℕ → PosReal) (d : ℕ → PosReal → ℝ) (hd : ∀ r v, 0 < d r v)
    (initial : budget 0 ≤ d 0 (t 0)) (σ : ℕ → ℝ) (hσ : ∀ r, 0 < r → 0 < σ r)
    (P : ℕ → ℝ) :
    ∃ (u : ℕ → PosReal) (tail : ℕ → ℝ),
      (∀ r, 0 < tail r ∧ tail r ≤ budget r) ∧ tail 0 = budget 0 ∧ u 0 = t 0 ∧
      ∀ r, (u r:ℝ) ≤ (t r:ℝ) ∧ tail r ≤ d r (u r) ∧
        (r = 0 ∨ (u r:ℝ) ^ (σ r) * P r < (t r:ℝ)) := by
  classical
  have step (r : ℕ) : ∃ v : PosReal, (v:ℝ) ≤ (t r:ℝ) ∧ (r = 0 → v = t r) ∧
      (r = 0 ∨ (v:ℝ) ^ (σ r) * P r < (t r:ℝ)) := by
    by_cases hr : r = 0
    · exact ⟨t r,le_rfl,fun _ ↦ rfl,Or.inl hr⟩
    have exp := hσ r (Nat.pos_of_ne_zero hr)
    have available := fixedSourceThreshold_spec (abs_nonneg (P r)) exp (half_pos (t r).2)
    let v : PosReal := ⟨min (t r:ℝ) (fixedSourceThreshold |P r| (σ r) ((t r:ℝ)/2)),
      lt_min (t r).2 available.1⟩
    refine ⟨v,min_le_left _ _,fun h ↦ (hr h).elim,Or.inr ?_⟩
    have small := available.2.2 (v:ℝ) 1 v.2 (min_le_right _ _) zero_lt_one le_rfl
      1 le_rfl |P r| (abs_nonneg _) le_rfl
    refine (mul_le_mul_of_nonneg_left (le_abs_self (P r))
      (Real.rpow_nonneg v.2.le (σ r))).trans_lt ?_
    simpa only [one_mul,pow_one] using small.trans_lt (half_lt_self (t r).2)
  choose u bound using step
  let tail := fun r ↦ min (budget r) (d r (u r))
  have zero := (bound 0).2.1 rfl
  refine ⟨u,tail,fun r ↦ ⟨lt_min (positive r) (hd r (u r)),min_le_left _ _⟩,
    ?_,zero,fun r ↦ ⟨(bound r).1,min_le_right _ _,(bound r).2.2⟩⟩
  dsimp only [tail]
  rw [zero,min_eq_left initial]

/-- The exponent itself may be chosen to be the current tolerance.
Every larger positive exponent is then paid at the selected state. -/
theorem funded_positive_tail_payment {a u t σ P ε : ℝ}
    (ha : 0 < a) (small : a ≤ u) (under : u ≤ t) (unit : t ≤ 1)
    (exponent : t ≤ σ) (target : t ≤ ε) (paid : u ^ t * P < t) :
    a ^ σ * P < ε := by
  have hu := ha.trans_le small
  have ht := hu.trans_le under
  rcases le_total 0 P with nonneg | nonpos
  · have down := (Real.rpow_le_rpow ha.le small (ht.le.trans exponent)).trans
      (Real.rpow_le_rpow_of_exponent_ge hu (under.trans unit) exponent)
    exact (mul_le_mul_of_nonneg_right down nonneg).trans_lt (paid.trans_le target)
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ha.le _) nonpos).trans_lt
      (ht.trans_le target)

/-- Freeze a block and a finite observation after a complete choice of
outer tolerances. The inner tolerance may depend on the installation.
It is the same tolerance used to select the grid at that block. -/
theorem funded_positive_tail_diagonal {T : Type*} [Fintype T]
    (event : ℕ → T → PosReal → PosReal → Prop)
    (actual : ∀ t : ℕ → PosReal, ∃ (r : ℕ) (u : PosReal), (u:ℝ) ≤ (t r:ℝ) ∧
      ∃ tag, event r tag u (t r)) :
    ∃ r tag, ∀ ε : ℝ, 0 < ε → ∃ t : PosReal, (t:ℝ) ≤ ε ∧
      ∃ u : PosReal, (u:ℝ) ≤ (t:ℝ) ∧ event r tag u t := by
  classical
  let bad := fun (r : ℕ) (t : PosReal) ↦ ∃ u : PosReal, (u:ℝ) ≤ (t:ℝ) ∧
    ∃ tag, event r tag u t
  have recurrent : ∃ r, ∀ t, bad r t := by
    by_contra no
    have avoid (r : ℕ) : ∃ t, ¬ bad r t :=
      not_forall.mp (fun all ↦ no ⟨r,all⟩)
    choose limit impossible using avoid
    obtain ⟨r,h⟩ := actual limit
    exact impossible r h
  obtain ⟨r,persist⟩ := recurrent
  refine ⟨r,?_⟩
  apply funded_small_colour (fun tag t ↦ ∃ u : PosReal, (u:ℝ) ≤ (t:ℝ) ∧ event r tag u t)
  intro t
  obtain ⟨u,small,tag,h⟩ := persist t
  exact ⟨tag,u,small,h⟩

#print axioms funded_positive_tail
#print axioms funded_positive_tail_payment
#print axioms funded_positive_tail_diagonal

end FundedTailChoice
end CriticalEmbedding.Convergence
end
