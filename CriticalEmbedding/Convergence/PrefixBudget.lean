import CriticalEmbedding.Convergence.Checks.BlockBudget
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Finite movement before testing an exit, TeX 3636–3656. -/

noncomputable section
namespace CriticalEmbedding.Convergence

/-- The manuscript's allotted movement `2^(-r-3) ρ`. -/
def movementQuota (ρ : ℝ) (r : ℕ) : ℝ := (ρ/8) * (1/2 : ℝ)^r

theorem finite_movement_quota_sum (ρ : ℝ) (n : ℕ) :
    (∑ r ∈ Finset.range n, movementQuota ρ r) = (ρ/4) * (1-(1/2 : ℝ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, movementQuota, pow_succ]
    ring

/-- The position's total movement and its discrepancy from the initial position
are controlled at every earlier step of the current finite prefix. Only the
entries through the current endpoint and the actual steps before it are used.
In particular the final observed block can have length zero and need not pass
its exit test. The amplitudes at its entrances are taken from the realized
operations, and the remaining factors use their exact scalar recurrence. -/
theorem finite_prefix_movement {X : Type*} [PseudoMetricSpace X] (position : ℕ → X)
    (R : ℕ) (entry : ℕ → ℕ) (ez : entry 0 = 0)
    (ordered : ∀ r ≤ R, entry r ≤ entry (r+1)) (x C : ℕ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (amplitude : ∀ r ≤ R, 0 < x r ∧ x r < 1) (hC : ∀ r ≤ R, 0 ≤ C r)
    (entrance : ∀ r ≤ R, C r * x r^(1/3 : ℝ) /
      (1 - x r^((1/3 : ℝ)*(65/32-1))) ≤ movementQuota ρ r)
    (increments : ∀ r ≤ R, ∀ l < entry (r+1) - entry r,
      dist (position (entry r+l)) (position (entry r+l+1)) ≤
        C r * x r^((1/3 : ℝ)*(65/32 : ℝ)^l)) :
    ∀ j ≤ entry (R+1),
      (∑ i ∈ Finset.range j, dist (position i) (position (i+1))) ≤
        (ρ/4)*(1-(1/2 : ℝ)^(R+1)) ∧
      dist (position 0) (position j) < ρ/4 := by
  let cost := fun i => dist (position i) (position (i+1))
  have paid (r : ℕ) (hr : r ≤ R) :
      ∑ i ∈ Finset.Ico (entry r) (entry (r+1)), cost i ≤ movementQuota ρ r := by
    rw [Finset.sum_Ico_eq_sum_range]
    exact (Finset.sum_le_sum fun l hl => increments r hr l (Finset.mem_range.mp hl)).trans
      ((Checks.finite_prefix_quota (x r) (1/3) (65/32) (C r) (amplitude r hr).1
        (amplitude r hr).2 (by norm_num) (by norm_num) (hC r hr) _).trans (entrance r hr))
  have earlier (k : ℕ) (hk : k ≤ R+1) :
      ∑ i ∈ Finset.range (entry k), cost i ≤ ∑ r ∈ Finset.range k, movementQuota ρ r := by
    induction k with
    | zero => simp [ez]
    | succ k ih =>
      have hkr : k ≤ R := by omega
      rw [← Finset.sum_range_add_sum_Ico cost (ordered k hkr), Finset.sum_range_succ]
      exact add_le_add (ih (by omega)) (paid k hkr)
  intro j hj
  have entire := earlier (R+1) le_rfl
  rw [finite_movement_quota_sum] at entire
  have before : ∑ i ∈ Finset.range j, cost i ≤ (ρ/4)*(1-(1/2 : ℝ)^(R+1)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
      (fun _ _ _ => dist_nonneg)).trans entire
  refine ⟨before, ((dist_le_range_sum_dist position j).trans before).trans_lt ?_⟩
  have hp : 0 < (1/2 : ℝ)^(R+1) := by positivity
  nlinarith only [mul_pos hρ hp]

/-- A scalar closed form on a finite interval needs the operation recurrence
only up to its attained right endpoint. -/
theorem finite_amplitude_on_interval (h : ℕ → ℝ) (last start : ℕ)
    (hstart : 0 < h start)
    (next : ∀ j < last, h (j+1) = h j ^ (65/32 : ℝ)) (l : ℕ)
    (hl : start+l ≤ last) : h (start+l) = h start ^ ((65/32 : ℝ)^l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, next _ (by omega), ih (by omega), pow_succ, Real.rpow_mul hstart.le]

/-- A consumer of the actual operation prices. The amplitude recurrence,
prices and entrance inequalities are required only on this finite prefix.
Its endpoint can be the middle of a block whose eventual exit is unknown. -/
theorem finite_prefix_movement_of_recurrence {X : Type*} [PseudoMetricSpace X]
    (position : ℕ → X) (R : ℕ) (entry : ℕ → ℕ) (ez : entry 0 = 0)
    (ordered : ∀ r ≤ R, entry r ≤ entry (r+1)) (h C : ℕ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : 0 < h 0) (h1 : h 0 < 1) (hC : ∀ r ≤ R, 0 ≤ C r)
    (next : ∀ j < entry (R+1), h (j+1) = h j ^ (65/32 : ℝ))
    (entrance : ∀ r ≤ R, C r * h (entry r)^(1/3 : ℝ) /
      (1 - h (entry r)^((1/3 : ℝ)*(65/32-1))) ≤ movementQuota ρ r)
    (increments : ∀ r ≤ R, ∀ j, entry r ≤ j → j < entry (r+1) →
      dist (position j) (position (j+1)) ≤ C r * h j^(1/3 : ℝ)) :
    ∀ j ≤ entry (R+1),
      (∑ i ∈ Finset.range j, dist (position i) (position (i+1))) ≤
        (ρ/4)*(1-(1/2 : ℝ)^(R+1)) ∧
      dist (position 0) (position j) < ρ/4 := by
  have track (r k : ℕ) (hr : r ≤ k) (hk : k ≤ R+1) : entry r ≤ entry k := by
    induction k, hr using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (ih (by omega)).trans (ordered k (by omega))
  have valid (j : ℕ) (hj : j ≤ entry (R+1)) : 0 < h j ∧ h j < 1 := by
    have closed := finite_amplitude_on_interval h (entry (R+1)) 0 h0 next j (by omega)
    rw [Nat.zero_add] at closed
    rw [closed]
    exact ⟨Real.rpow_pos_of_pos h0 _, Real.rpow_lt_one h0.le h1 (by positivity)⟩
  apply finite_prefix_movement position R entry ez ordered (h ∘ entry) C hρ
    (fun r hr => valid (entry r) (track r (R+1) (by omega) le_rfl)) hC entrance
  intro r hr l hl
  have hstop := track (r+1) (R+1) (by omega) le_rfl
  have hleft : entry r+l < entry (r+1) := by omega
  have hstart := (valid (entry r) ((ordered r hr).trans hstop)).1
  have closed := finite_amplitude_on_interval h (entry (R+1)) (entry r) hstart next l (by omega)
  have price := increments r hr (entry r+l) (by omega) hleft
  rw [closed, ← Real.rpow_mul hstart.le, mul_comm ((65/32 : ℝ)^l)] at price
  exact price

#print axioms finite_amplitude_on_interval
#print axioms finite_prefix_movement_of_recurrence
#print axioms finite_movement_quota_sum
#print axioms finite_prefix_movement
end CriticalEmbedding.Convergence
end
