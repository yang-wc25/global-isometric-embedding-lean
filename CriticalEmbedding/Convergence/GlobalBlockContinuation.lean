import CriticalEmbedding.Convergence.BlockSchedule
import CriticalEmbedding.Convergence.PrefixBudget

/-!
# Continuing the actual local construction inside one fixed low neighbourhood

The finite correction is available only inside its low neighbourhood.  An
infinite legal history must therefore not be an input to the construction.
This file derives legality at every reached state from the actual finite
movement prices, and only then applies the finite-exit scheduler.

The hypotheses left to the analytic producer are finite ones: a correction
at a low admissible state, propagation of its current grade, and the higher
tables along a finite prolongation from an attained start.  No smooth limit,
infinite advance premise, summability premise or global embedding is assumed.
The state may include the actual map, its original residual, all previously
installed displacements, and the fixed reference data.
-/

noncomputable section

open Filter GlobalEmbedding.Offline
open scoped Topology BigOperators

namespace CriticalEmbedding.Convergence

open Checks (Continuing)

universe u v w

variable {S : Type u} {X : Type v} [PseudoMetricSpace X]

/-- A finite operation together with the prices belonging to that very
operation.  `raw` retains the geometric operation and its actual displacement;
the remaining fields are precisely its current-grade outputs. -/
def PricedBlockStep (raw : ℕ → S → S → Prop) (standard : ℕ → S → Prop)
    (amplitude : S → ℝ) (position : S → X) (C : ℕ → ℝ)
    (r : ℕ) (x y : S) : Prop :=
  raw r x y ∧ standard r x ∧ standard r y ∧
    amplitude y = amplitude x ^ (65 / 32 : ℝ) ∧
    dist (position x) (position y) ≤ C r * amplitude x ^ (1 / 3 : ℝ)

/-- The earlier blocks have spent their own finite quotas.  The class at an
entrance is the current normalized grade, not the next grade. -/
def BlockEntrance (standard : ℕ → S → Prop) (amplitude : S → ℝ)
    (position : S → X) (reference : X) (threshold : ℕ → ℝ) (ρ : ℝ)
    (r : ℕ) (x : S) : Prop :=
  standard r x ∧ 0 < amplitude x ∧ amplitude x < 1 ∧
    amplitude x ≤ threshold r ∧
    dist reference (position x) ≤ ∑ k ∈ Finset.range r, movementQuota ρ k

private theorem continuing_forget_test {step : S → S → Prop} {test : S → Prop}
    {start x : S} {n : ℕ} (h : Continuing step test start n x) :
    Continuing step (fun _ ↦ False) start n x := by
  induction h with
  | zero => exact .zero
  | next _ hs _ ih => exact .next ih hs (by simp)

/-- Every finite prolongation has the correct scalar amplitude and an actual
movement bound.  Failed exit tests have no bearing on this estimate. -/
theorem continuing_priced_invariants
    (raw : ℕ → S → S → Prop) (standard : ℕ → S → Prop)
    (amplitude : S → ℝ) (position : S → X) (C : ℕ → ℝ)
    (reference : X) (r : ℕ) (test : S → Prop) (start : S)
    (hstandard : standard r start) (hpositive : 0 < amplitude start)
    {n : ℕ} {x : S}
    (history : Continuing (PricedBlockStep raw standard amplitude position C r)
      test start n x) :
    standard r x ∧ amplitude x = amplitude start ^ ((65 / 32 : ℝ) ^ n) ∧
      dist reference (position x) ≤ dist reference (position start) +
        ∑ l ∈ Finset.range n,
          C r * amplitude start ^ ((1 / 3 : ℝ) * (65 / 32 : ℝ) ^ l) := by
  induction history with
  | zero =>
    refine ⟨hstandard, by simp, ?_⟩
    simp
  | @next n x y history step _ ih =>
    rcases step with ⟨_, _, hy, hn, hmove⟩
    rcases ih with ⟨_, hx, hdist⟩
    refine ⟨hy, ?_, ?_⟩
    · rw [hn, hx, pow_succ, Real.rpow_mul hpositive.le]
    · have hprice : dist (position x) (position y) ≤
          C r * amplitude start ^ ((1 / 3 : ℝ) * (65 / 32 : ℝ) ^ n) := by
        simpa only [hx, ← Real.rpow_mul hpositive.le,
          mul_comm ((65 / 32 : ℝ) ^ n) (1 / 3 : ℝ)] using hmove
      calc
        dist reference (position y) ≤
            dist reference (position x) + dist (position x) (position y) :=
          dist_triangle _ _ _
        _ ≤ (dist reference (position start) +
              ∑ l ∈ Finset.range n,
                C r * amplitude start ^ ((1 / 3 : ℝ) * (65 / 32 : ℝ) ^ l)) +
            C r * amplitude start ^ ((1 / 3 : ℝ) * (65 / 32 : ℝ) ^ n) :=
          add_le_add hdist hprice
        _ = _ := by rw [Finset.sum_range_succ, add_assoc]

/-- There is a strict unused reserve after every finite number of blocks,
including before block zero. -/
theorem movementQuota_prefix_lt {ρ : ℝ} (hρ : 0 < ρ) (r : ℕ) :
    (∑ k ∈ Finset.range r, movementQuota ρ k) < ρ / 4 := by
  rw [finite_movement_quota_sum]
  have hp : 0 < (1 / 2 : ℝ) ^ r := by positivity
  nlinarith only [mul_pos hρ hp]

/-- A positive analytic entrance threshold can be reduced to pay the whole
block.  The choice is made before its starting state and its high norms. -/
theorem exists_paid_block_thresholds (C analyticThreshold : ℕ → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hanalytic : ∀ r, 0 < analyticThreshold r) :
    ∃ threshold : ℕ → ℝ,
      (∀ r, 0 < threshold r ∧ threshold r < 1 ∧ threshold r ≤ analyticThreshold r) ∧
      ∀ r x, 0 < x → x ≤ threshold r →
        C r * x ^ (1 / 3 : ℝ) /
          (1 - x ^ ((1 / 3 : ℝ) * (65 / 32 - 1))) ≤ movementQuota ρ r := by
  have hquota (r : ℕ) : 0 < movementQuota ρ r := by
    dsimp [movementQuota]
    positivity
  have available (r : ℕ) := exists_block_budget_threshold (C r) (hquota r)
  choose t ht htone hprice using available
  refine ⟨fun r ↦ min (t r) (analyticThreshold r), ?_, ?_⟩
  · intro r
    exact ⟨lt_min (ht r) (hanalytic r),
      (min_le_left _ _).trans_lt (htone r), min_le_right _ _⟩
  · intro r x hx hxt
    exact hprice r x hx (hxt.trans (min_le_left _ _))

/-- Current-grade legality and the strict low reserve follow for every
attained state, even while its block has not yet passed an exit test. -/
theorem continuing_inside_paid_neighbourhood
    (raw : ℕ → S → S → Prop) (standard : ℕ → S → Prop)
    (amplitude : S → ℝ) (position : S → X) (C threshold : ℕ → ℝ)
    (reference : X) {ρ : ℝ} (hρ : 0 < ρ) (hC : ∀ r, 0 ≤ C r)
    (price : ∀ r x, 0 < x → x ≤ threshold r →
      C r * x ^ (1 / 3 : ℝ) /
        (1 - x ^ ((1 / 3 : ℝ) * (65 / 32 - 1))) ≤ movementQuota ρ r)
    (r : ℕ) (test : S → Prop) (start : S)
    (hstart : BlockEntrance standard amplitude position reference threshold ρ r start)
    {n : ℕ} {x : S}
    (history : Continuing (PricedBlockStep raw standard amplitude position C r)
      test start n x) :
    standard r x ∧ 0 < amplitude x ∧ amplitude x < 1 ∧
      amplitude x ≤ threshold r ∧
      dist reference (position x) ≤ ∑ k ∈ Finset.range (r + 1), movementQuota ρ k ∧
      dist reference (position x) < ρ / 4 := by
  rcases hstart with ⟨hclass, hp, hs, ht, hpaid⟩
  obtain ⟨hclassx, hclosed, hmove⟩ := continuing_priced_invariants raw standard
    amplitude position C reference r test start hclass hp history
  have hpx : 0 < amplitude x := by rw [hclosed]; exact Real.rpow_pos_of_pos hp _
  have hsmallx : amplitude x < 1 := by
    rw [hclosed]
    exact Real.rpow_lt_one hp.le hs (by positivity)
  have hle : amplitude x ≤ amplitude start := by
    rw [hclosed]
    calc
      _ ≤ amplitude start ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hp hs.le
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 65 / 32))
      _ = amplitude start := Real.rpow_one _
  have hsum : (∑ l ∈ Finset.range n,
      C r * amplitude start ^ ((1 / 3 : ℝ) * (65 / 32 : ℝ) ^ l)) ≤
      movementQuota ρ r :=
    (Checks.finite_prefix_quota (amplitude start) (1 / 3) (65 / 32) (C r)
      hp hs (by norm_num) (by norm_num) (hC r) n).trans (price r _ hp ht)
  have hbound : dist reference (position x) ≤
      ∑ k ∈ Finset.range (r + 1), movementQuota ρ k := by
    rw [Finset.sum_range_succ]
    exact hmove.trans (add_le_add hpaid hsum)
  exact ⟨hclassx, hpx, hsmallx, hle.trans ht, hbound,
    hbound.trans_lt (movementQuota_prefix_lt hρ (r + 1))⟩

/-- Produce a single global schedule from local correction existence.  The
finite prolongation estimate allows its constants to depend on the attained
start; only the threshold and total movement price are booked beforehand.

The conclusion retains the original operation, current standardized class,
actual amplitude recurrence and strict low reserve at every index. -/
theorem exists_scheduled_history_of_local_corrections
    (raw : ℕ → S → S → Prop) (standard : ℕ → S → Prop)
    (amplitude : S → ℝ) (position : S → X) (C threshold : ℕ → ℝ)
    (residual placement : ℕ → S → ℝ) (reference : X) {ρ : ℝ}
    (hρ : 0 < ρ) (hC : ∀ r, 0 ≤ C r) (hthreshold : ∀ r, 0 < threshold r)
    (price : ∀ r x, 0 < x → x ≤ threshold r →
      C r * x ^ (1 / 3 : ℝ) /
        (1 - x ^ ((1 / 3 : ℝ) * (65 / 32 - 1))) ≤ movementQuota ρ r)
    (start : S) (hclass : standard 0 start) (hpositive : 0 < amplitude start)
    (hsmall : amplitude start < 1) (hentry : amplitude start ≤ threshold 0)
    (hreference : position start = reference)
    (localCorrection : ∀ r x, standard r x → 0 < amplitude x → amplitude x < 1 →
      amplitude x ≤ threshold r → dist reference (position x) < ρ →
      ∃ y, PricedBlockStep raw standard amplitude position C r x y)
    (higher : ∀ r x,
      BlockEntrance standard amplitude position reference threshold ρ r x →
      ∃ Cstart Cnext δ κ : ℝ, 0 < δ ∧ 0 < κ ∧
        ∀ {k y z},
          Continuing (PricedBlockStep raw standard amplitude position C r)
            (passesNextGrade (residual r) (placement r) amplitude (threshold (r + 1)))
            x k y →
          PricedBlockStep raw standard amplitude position C r y z →
          residual r z ≤ Cstart * amplitude y ^ (1 / 64 : ℝ) ∧
            placement r z ≤ Cstart * amplitude y ^ δ + Cnext * amplitude y ^ κ)
    (upgrade : ∀ r x y, PricedBlockStep raw standard amplitude position C r x y →
      residual r y ≤ 1 → placement r y ≤ 1 → standard (r + 1) y) :
    ∃ (entry : ℕ → ℕ) (state : ℕ → S),
      entry 0 = 0 ∧ StrictMono entry ∧ state 0 = start ∧
      (∀ r, BlockEntrance standard amplitude position reference threshold ρ r (state (entry r))) ∧
      (∀ j, raw (stageIndex entry j) (state j) (state (j + 1))) ∧
      (∀ j, standard (stageIndex entry j) (state j)) ∧
      (∀ j, amplitude (state (j + 1)) = amplitude (state j) ^ (65 / 32 : ℝ)) ∧
      (∀ j, dist (position (state j)) (position (state (j + 1))) ≤
        C (stageIndex entry j) * amplitude (state j) ^ (1 / 3 : ℝ)) ∧
      (∀ j, dist reference (position (state j)) < ρ / 4) ∧
      (∀ j,
        passesNextGrade (residual (stageIndex entry j)) (placement (stageIndex entry j))
          amplitude (threshold (stageIndex entry j + 1)) (state (j + 1)) ↔
          j + 1 = entry (stageIndex entry j + 1)) ∧
      Tendsto (fun j ↦ Checks.observedGrade (blockExponent (stageIndex entry j))) atTop atTop := by
  let step := PricedBlockStep raw standard amplitude position C
  let test (r : ℕ) := passesNextGrade (residual r) (placement r) amplitude (threshold (r + 1))
  let admissible := BlockEntrance standard amplitude position reference threshold ρ
  have hstart : admissible 0 start := by
    refine ⟨hclass, hpositive, hsmall, hentry, ?_⟩
    simp [hreference]
  have advance (r : ℕ) (x : S) (hx : admissible r x) {k : ℕ} {y : S}
      (history : Continuing (step r) (test r) x k y) : ∃ z, step r y z := by
    obtain ⟨hy, hp, hs, ht, _, hlow⟩ := continuing_inside_paid_neighbourhood raw standard
      amplitude position C threshold reference hρ hC price r (test r) x hx history
    exact localCorrection r y hy hp hs ht (hlow.trans (by linarith))
  have forced (r : ℕ) (x : S) (hx : admissible r x) :
      ∃ N : ℕ, ∀ {y z}, Continuing (step r) (test r) x N y → step r y z → test r z := by
    obtain ⟨Cstart, Cnext, δ, κ, hδ, hκ, estimates⟩ := higher r x hx
    exact forced_exit_of_high_estimates (step r) (residual r) (placement r) amplitude x
      (hthreshold (r + 1)) hδ hκ Cstart Cnext hx.2.1 hx.2.2.1
      (fun _ _ h ↦ h.2.2.2.1) estimates
  have next (r : ℕ) (x : S) (hx : admissible r x) {k : ℕ} {y z : S}
      (history : Continuing (step r) (test r) x k y) (hs : step r y z)
      (ht : test r z) : admissible (r + 1) z := by
    have hz : Continuing (step r) (fun _ ↦ False) x (k + 1) z :=
      .next (continuing_forget_test history) hs (by simp)
    obtain ⟨_, hp, hsmallz, _, hpaid, _⟩ := continuing_inside_paid_neighbourhood raw standard
      amplitude position C threshold reference hρ hC price r (fun _ ↦ False) x hx hz
    exact ⟨upgrade r y z hs ht.1 ht.2.1, hp, hsmallz, ht.2.2, hpaid⟩
  obtain ⟨entry, state, hz, he, hs, ha, hop, htest, hgrades⟩ :=
    exists_scheduled_history step test admissible start hstart advance forced next
  have amplitudeNext (j : ℕ) :
      amplitude (state (j + 1)) = amplitude (state j) ^ (65 / 32 : ℝ) :=
    (hop j).2.2.2.1
  have stepPrice (j : ℕ) : dist (position (state j)) (position (state (j + 1))) ≤
      C (stageIndex entry j) * amplitude (state j) ^ (1 / 3 : ℝ) :=
    (hop j).2.2.2.2
  refine ⟨entry, state, hz, he, hs, ha, fun j ↦ (hop j).1,
    fun j ↦ (hop j).2.1, amplitudeNext, stepPrice, ?_, htest, hgrades⟩
  intro j
  let R := stageIndex entry j
  have first : position (state 0) = reference := by rw [hs, hreference]
  have h0 : 0 < amplitude (state 0) := by rw [hs]; exact hpositive
  have h1 : amplitude (state 0) < 1 := by rw [hs]; exact hsmall
  have paid (r : ℕ) (_ : r ≤ R) :
      C r * amplitude (state (entry r)) ^ (1 / 3 : ℝ) /
        (1 - amplitude (state (entry r)) ^ ((1 / 3 : ℝ) * (65 / 32 - 1))) ≤
          movementQuota ρ r :=
    price r _ (ha r).2.1 (ha r).2.2.2.1
  have localPrice (r : ℕ) (_ : r ≤ R) (i : ℕ)
      (hleft : entry r ≤ i) (hright : i < entry (r + 1)) :
      dist (position (state i)) (position (state (i + 1))) ≤
        C r * amplitude (state i) ^ (1 / 3 : ℝ) := by
    have idx := (stageIndex_eq_iff entry he hz i r).2 ⟨hleft, hright⟩
    simpa only [idx] using stepPrice i
  have travelBound := finite_prefix_movement_of_recurrence (fun i ↦ position (state i))
    R entry hz (fun r _ ↦ he.monotone (Nat.le_succ r))
    (fun i ↦ amplitude (state i)) C hρ h0 h1 (fun r _ ↦ hC r)
    (fun i _ ↦ amplitudeNext i) paid localPrice j
    (stageIndex_before_next entry he j).le
  rw [first] at travelBound
  exact travelBound.2

/-- The schedule above is a schedule of the original physical maps and moves.
There is no second choice of a sequence when passing to the endpoint. -/
theorem scheduled_physical_recurrence_of_local_corrections
    {Y : Type w} [Add Y] {M : Type*}
    (raw : ℕ → S → S → Prop) (position : S → M → Y)
    (move : ℕ → S → S → M → Y)
    (physical : ∀ r x y, raw r x y → ∀ p, position y p = position x p + move r x y p)
    (entry : ℕ → ℕ) (state : ℕ → S)
    (legal : ∀ j, raw (stageIndex entry j) (state j) (state (j + 1))) :
    let F := fun j ↦ position (state j)
    let U := fun j ↦ move (stageIndex entry j) (state j) (state (j + 1))
    ∀ j p, F (j + 1) p = F j p + U j p := by
  intro F U j p
  exact physical _ _ _ (legal j) p

end CriticalEmbedding.Convergence
