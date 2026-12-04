import CriticalEmbedding.Endpoint.SequenceIdentity
import CriticalEmbedding.Endpoint.IncrementBudgets

/-!
# One actual history through installation and correction

The installation operations (TeX 2301–2307) precede the correction operations
(3636–3676). Their common map at the join is an equality of the entire maps.
The following identities include an empty installation prefix and charge each
operation exactly once. They identify the correction endpoint with the series
starting at the original, pre-installation map.
-/

open Filter
open scoped BigOperators Topology

namespace CriticalEmbedding.Endpoint

/-- Keep the first `K` operations and then the actual later history. -/
def spliceHistory {X : Type*} (K : ℕ) (first later : ℕ → X) : ℕ → X :=
  fun j ↦ if j < K then first j else later (j - K)

theorem spliceHistory_apply {X V : Type*} (K : ℕ) (first later : ℕ → X → V)
    (j : ℕ) (x : X) : spliceHistory K first later j x =
      spliceHistory K (fun i ↦ first i x) (fun i ↦ later i x) j := by
  by_cases hj : j < K <;> simp [spliceHistory, hj]

theorem spliceHistory_before {X : Type*} (K : ℕ) (first later : ℕ → X)
    {j : ℕ} (hj : j < K) : spliceHistory K first later j = first j := by
  simp only [spliceHistory, ite_eq_left hj]

theorem spliceHistory_after {X : Type*} (K : ℕ) (first later : ℕ → X) (j : ℕ) :
    spliceHistory K first later (j + K) = later j := by
  simp [spliceHistory, Nat.not_lt.mpr (Nat.le_add_left K j)]

/-- The starting state is the original state even when there are no installation
operations, provided the two histories have their specified common state. -/
theorem spliceHistory_zero {X : Type*} (K : ℕ) (first later : ℕ → X)
    (join : later 0 = first K) : spliceHistory K first later 0 = first 0 := by
  by_cases hK : K = 0
  · subst K
    simpa [spliceHistory] using join
  · exact spliceHistory_before K first later (Nat.pos_of_ne_zero hK)

/-- The actual operation equation persists at the boundary of the two histories.
Only the first `K` operations are required from the installation. -/
theorem spliceHistory_step {X V : Type*} [Add V]
    (K : ℕ) (F U G W : ℕ → X → V) (join : G 0 = F K)
    (firstStep : ∀ j < K, ∀ x, F (j + 1) x = F j x + U j x)
    (laterStep : ∀ j x, G (j + 1) x = G j x + W j x) :
    ∀ j x, spliceHistory K F G (j + 1) x =
      spliceHistory K F G j x + spliceHistory K U W j x := by
  intro j x
  by_cases hj : j < K
  · rw [spliceHistory_before K F G hj, spliceHistory_before K U W hj]
    by_cases hn : j + 1 < K
    · rw [spliceHistory_before K F G hn]
      exact firstStep j hj x
    · have hnK : j + 1 = K := by omega
      rw [hnK]
      change (if K < K then F K else G (K - K)) x = _
      simpa only [lt_self_iff_false, ite_false, Nat.sub_self, join, ← hnK]
        using firstStep j hj x
  · have hn : ¬j + 1 < K := by omega
    have heq : j + 1 - K = (j - K) + 1 := by omega
    simp only [spliceHistory, ite_eq_right hj, ite_eq_right hn, heq]
    exact laterStep (j - K) x

/-- A finite actual installation telescopes without any condition on operations
outside its specified range. -/
theorem finiteHistory_eq_sum {X V : Type*} [AddCommMonoid V]
    (K : ℕ) (F U : ℕ → X → V)
    (step : ∀ j < K, ∀ x, F (j + 1) x = F j x + U j x) :
    F K = fun x ↦ F 0 x + ∑ j ∈ Finset.range K, U j x := by
  have h (N : ℕ) (hN : N ≤ K) (x : X) :
      F N x = F 0 x + ∑ j ∈ Finset.range N, U j x := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [step N (by omega) x, ih (by omega), Finset.sum_range_succ, add_assoc]
  funext x
  exact h K le_rfl x

/-- A finite prefix changes neither summability of the actual tail nor the
meaning of its indices. -/
theorem summable_spliceHistory {V : Type*} [NormedAddCommGroup V]
    (K : ℕ) (first later : ℕ → V) (hs : Summable later) :
    Summable (spliceHistory K first later) := by
  apply (summable_nat_add_iff K).mp
  simpa only [spliceHistory_after] using hs

/-- The entire sum is precisely the finite prefix followed by the same tail. -/
theorem tsum_spliceHistory {V : Type*} [NormedAddCommGroup V]
    (K : ℕ) (first later : ℕ → V) (hs : Summable later) :
    (∑' j, spliceHistory K first later j) =
      (∑ j ∈ Finset.range K, first j) + ∑' j, later j := by
  rw [← (summable_spliceHistory K first later hs).sum_add_tsum_nat_add K]
  simp only [spliceHistory_after]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact spliceHistory_before K first later (Finset.mem_range.mp hj)

/-- The map named by the correction endpoint is literally the sum of every
actual operation starting at the original pre-installation map. -/
theorem spliced_series_eq {X V : Type*} [NormedAddCommGroup V]
    (K : ℕ) (F U G W : ℕ → X → V) (join : G 0 = F K)
    (firstStep : ∀ j < K, ∀ x, F (j + 1) x = F j x + U j x)
    (hs : ∀ x, Summable (fun j ↦ W j x)) :
    (fun x ↦ F 0 x + ∑' j, spliceHistory K U W j x) =
      (fun x ↦ G 0 x + ∑' j, W j x) := by
  funext x
  have hsum := tsum_spliceHistory K (fun j ↦ U j x) (fun j ↦ W j x) (hs x)
  simp_rw [← spliceHistory_apply] at hsum
  rw [hsum, ← add_assoc, ← congrFun (finiteHistory_eq_sum K F U firstStep) x, join]

/-- The whole spliced state sequence converges to this same map. -/
theorem spliced_history_tendsto {X V : Type*} [NormedAddCommGroup V]
    (K : ℕ) (F U G W : ℕ → X → V) (join : G 0 = F K)
    (firstStep : ∀ j < K, ∀ x, F (j + 1) x = F j x + U j x)
    (laterStep : ∀ j x, G (j + 1) x = G j x + W j x)
    (hs : ∀ x, Summable (fun j ↦ W j x)) (x : X) :
    Tendsto (fun j ↦ spliceHistory K F G j x) atTop
      (𝓝 (G 0 x + ∑' j, W j x)) := by
  have hsum : Summable (fun j ↦ spliceHistory K U W j x) := by
    simpa only [spliceHistory_apply] using
      summable_spliceHistory K (fun j ↦ U j x) (fun j ↦ W j x) (hs x)
  have hlim := actualIterate_tendsto_series (spliceHistory K F G) (spliceHistory K U W)
    (spliceHistory_step K F U G W join firstStep laterStep) x hsum
  rw [spliceHistory_zero K F G join,
    congrFun (spliced_series_eq K F U G W join firstStep hs) x] at hlim
  exact hlim

/-- Every finite prefix of the whole history pays the installation and
correction budgets once, including a prefix ending at the common state. -/
theorem spliceHistory_prefix_budget (K : ℕ) (first later : ℕ → ℝ)
    (hfirst : ∀ j < K, 0 ≤ first j) (hlater : ∀ j, 0 ≤ later j)
    (hs : Summable later) {A B : ℝ}
    (hA : (∑ j ∈ Finset.range K, first j) ≤ A) (hB : (∑' j, later j) ≤ B) :
    ∀ N, ∑ j ∈ Finset.range N, spliceHistory K first later j ≤ A + B := by
  refine prefixBudget_of_summable _ ?_ (summable_spliceHistory K first later hs) ?_
  · intro j
    by_cases hj : j < K
    · simpa only [spliceHistory, ite_eq_left hj] using hfirst j hj
    · simpa only [spliceHistory, ite_eq_right hj] using hlater (j - K)
  · rw [tsum_spliceHistory K first later hs]
    exact add_le_add hA hB

#print axioms spliceHistory_apply
#print axioms spliceHistory_before
#print axioms spliceHistory_after
#print axioms spliceHistory_zero
#print axioms spliceHistory_step
#print axioms finiteHistory_eq_sum
#print axioms summable_spliceHistory
#print axioms tsum_spliceHistory
#print axioms spliced_series_eq
#print axioms spliced_history_tendsto
#print axioms spliceHistory_prefix_budget

end CriticalEmbedding.Endpoint
