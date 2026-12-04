import CriticalEmbedding.Convergence.Scales
import CriticalEmbedding.Convergence.Checks.BlockControl
import CriticalEmbedding.Convergence.Checks.BlockBudget
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import GlobalEmbedding.Offline.FiniteBlockSchedule

/-! Concatenation of the actual finite exits in TeX 3646–3669. -/

noncomputable section
open Filter GlobalEmbedding.Offline
open scoped Topology
namespace CriticalEmbedding.Convergence
open Checks (Continuing)
universe u
variable {S : Type u}

/-- A block records the actual states at indices zero through its positive length.
No condition is imposed on the indexing function past that finite interval. -/
structure ExitSegment (step : S → S → Prop) (test : S → Prop) (start : S) where
  length : ℕ
  length_pos : 0 < length
  value : ℕ → S
  first : value 0 = start
  legal : ∀ i < length, step (value i) (value (i + 1))
  exit_iff : ∀ i < length, test (value (i + 1)) ↔ i + 1 = length

private theorem continuing_states {step : S → S → Prop} {test : S → Prop}
    {start x : S} {n : ℕ} (h : Continuing step test start n x) :
    ∃ v : ℕ → S, v 0 = start ∧ v n = x ∧
      ∀ i < n, step (v i) (v (i + 1)) ∧ ¬ test (v (i + 1)) := by
  induction h with
  | zero => exact ⟨fun _ => start, rfl, rfl, by simp⟩
  | @next n x y _ hs hf ih =>
    obtain ⟨v, hz, he, hv⟩ := ih
    let w (i : ℕ) := if i ≤ n then v i else y
    refine ⟨w, by simp [w, hz], by simp [w], ?_⟩
    intro i hi
    by_cases h : i < n
    · simpa [w, h.le, Nat.succ_le_of_lt h] using hv i h
    · have : i = n := by omega
      subst i
      simpa [w, he] using And.intro hs hf

/-- Turn the finite-exit theorem into one indexed block with all its intermediate
states. Legality of the subsequent start is required only at a reached passing step. -/
theorem exists_exitSegment (step : S → S → Prop) (test nextAdmissible : S → Prop)
    (start : S) (N : ℕ)
    (advance : ∀ {n x}, Continuing step test start n x → ∃ y, step x y)
    (forced : ∀ {x y}, Continuing step test start N x → step x y → test y)
    (next : ∀ {n x y}, Continuing step test start n x → step x y → test y →
      nextAdmissible y) :
    ∃ b : ExitSegment step test start, nextAdmissible (b.value b.length) := by
  obtain ⟨n, _, x, y, history, hs, ht⟩ :=
    Checks.finiteFirstExit step test start N advance forced
  obtain ⟨v, hz, he, hv⟩ := continuing_states history
  let w (i : ℕ) := if i ≤ n then v i else y
  have hw : w (n+1) = y := by simp [w]
  refine ⟨{ length := n+1, length_pos := Nat.succ_pos _, value := w,
            first := by simp [w,hz], legal := ?_, exit_iff := ?_ }, ?_⟩
  · intro i hi
    by_cases h : i < n
    · simpa [w, h.le, Nat.succ_le_of_lt h] using (hv i h).1
    · have : i = n := by omega
      subst i
      simpa [w, he] using hs
  · intro i hi
    by_cases h : i < n
    · simp [w, Nat.succ_le_of_lt h, (hv i h).2, Nat.ne_of_lt h]
    · have : i = n := by omega
      subst i
      simp [hw, ht]
  · simpa only [hw] using next history hs ht

/-- The three next-entrance tests of TeX 3647–3652, applied to the attained
endpoint of an actual step. The first argument is the already normalized residual. -/
def passesNextGrade (residual placement amplitude : S → ℝ) (threshold : ℝ)
    (y : S) : Prop :=
  residual y ≤ 1 ∧ placement y ≤ 1 ∧ amplitude y ≤ threshold

/-- A single waiting length works for every continuing finite history from this
particular attained start. The high-table inequalities are the decaying estimates
of TeX 3627–3634: the constants may depend on this start while the exponents
are strictly positive throughout its block. -/
theorem forced_exit_of_high_estimates
    (step : S → S → Prop) (residual placement h : S → ℝ) (x₀ : S)
    {t δ κ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hκ : 0 < κ)
    (Cstart C : ℝ) (h0 : 0 < h x₀) (h1 : h x₀ < 1)
    (next : ∀ x y, step x y → h y = h x ^ (65/32 : ℝ))
    (bounds : ∀ {n x y},
      Continuing step (passesNextGrade residual placement h t) x₀ n x → step x y →
        residual y ≤ Cstart * h x ^ (1/64 : ℝ) ∧
        placement y ≤ Cstart * h x ^ δ + C * h x ^ κ) :
    ∃ N : ℕ, ∀ {x y}, Continuing step (passesNextGrade residual placement h t) x₀ N x →
      step x y → passesNextGrade residual placement h t y := by
  let a (i : ℕ) : ℝ := h x₀ ^ ((65/32 : ℝ)^i)
  have a0 : a 0 = h x₀ := by simp [a]
  have aNext (i : ℕ) : a (i+1) = a i ^ (65/32 : ℝ) := by
    simp only [a, pow_succ, Real.rpow_mul h0.le]
  have along {i z} (hist : Continuing step (passesNextGrade residual placement h t) x₀ i z) :
      h z = a i := by
    induction hist with
    | zero => exact a0.symm
    | next _ hs _ ih => rw [next _ _ hs, ih, aNext]
  have ha : Tendsto a atTop (𝓝 0) := tendsto_amplitude_zero a
    (a0.symm ▸ h0) (a0.symm ▸ h1) aNext
  have decay (c p : ℝ) (hp : 0 < p) :
      Tendsto (fun n => c * a n ^ p) atTop (𝓝 0) := by
    simpa only [mul_zero] using (ha.rpow_const_nhds_zero hp).const_mul c
  have smallR := (decay Cstart (1/64) (by norm_num)).eventually_lt_const zero_lt_one
  have smallW : ∀ᶠ n in atTop, Cstart * a n ^ δ + C * a n ^ κ < 1 := by
    have hl := (decay Cstart δ hδ).add (decay C κ hκ)
    exact (show Tendsto _ _ (𝓝 (0 : ℝ)) by simpa only [add_zero] using hl).eventually_lt_const
      zero_lt_one
  have smallH := (ha.rpow_const_nhds_zero (p := (65/32 : ℝ)) (by norm_num)).eventually_lt_const ht
  obtain ⟨N, hr, hw, hh⟩ := (smallR.and (smallW.and smallH)).exists
  refine ⟨N, ?_⟩
  intro x y hist hs
  obtain ⟨br, bw⟩ := bounds hist hs
  rw [along hist] at br bw
  exact ⟨br.trans hr.le, bw.trans hw.le, by rw [next _ _ hs, along hist]; exact hh.le⟩

/-- The geometric entrance quota in TeX 3636–3641 really holds on a positive
interval for every fixed block constant and positive allotted cost. -/
theorem exists_block_budget_threshold (C : ℝ) {quota : ℝ} (hq : 0 < quota) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ x : ℝ, 0 < x → x ≤ t →
      C * x ^ (1/3 : ℝ) / (1 - x ^ ((1/3 : ℝ) * (65/32 - 1))) ≤ quota := by
  let f (x : ℝ) := C * x ^ (1/3 : ℝ) / (1 - x ^ ((1/3 : ℝ) * (65/32 - 1)))
  have hlim : Tendsto f (𝓝 0) (𝓝 0) := by
    have hp := (tendsto_id (x := (𝓝 (0 : ℝ)))).rpow_const_nhds_zero
      (p := (1/3 : ℝ)) (by norm_num)
    have hd := (tendsto_id (x := (𝓝 (0 : ℝ)))).rpow_const_nhds_zero
      (p := (1/3 : ℝ) * (65/32 - 1)) (by norm_num)
    have h := (hp.const_mul C).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hd)
      (by norm_num)
    simpa only [f, Pi.div_def, id_eq, mul_zero, sub_zero, zero_div] using h
  obtain ⟨b, hb, hbq⟩ := Metric.mem_nhds_iff.mp (hlim.eventually_lt_const hq)
  refine ⟨min (b/2) (1/2), lt_min (by positivity) (by norm_num),
    (min_le_right ..).trans_lt (by norm_num), ?_⟩
  intro x hx hxt
  have hxball : x ∈ Metric.ball (0 : ℝ) b := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx]
    exact (hxt.trans (min_le_left ..)).trans_lt (by linarith only [hb])
  exact (hbq hxball).le

/-- Choose one finite block at each attained start. The resulting single history
steps at every operation, takes each first exit, and reaches arbitrarily high
observable grades. Waiting times can depend on the attained state. -/
theorem exists_scheduled_history
    (step : ℕ → S → S → Prop) (test admissible : ℕ → S → Prop)
    (start : S) (hstart : admissible 0 start)
    (advance : ∀ r start, admissible r start → ∀ {n x},
      Continuing (step r) (test r) start n x → ∃ y, step r x y)
    (forced : ∀ r start, admissible r start → ∃ N : ℕ, ∀ {x y},
      Continuing (step r) (test r) start N x → step r x y → test r y)
    (next : ∀ r start, admissible r start → ∀ {n x y},
      Continuing (step r) (test r) start n x → step r x y → test r y → admissible (r+1) y) :
    ∃ (entry : ℕ → ℕ) (state : ℕ → S),
      entry 0 = 0 ∧ StrictMono entry ∧ state 0 = start ∧
      (∀ r, admissible r (state (entry r))) ∧
      (∀ j, step (stageIndex entry j) (state j) (state (j+1))) ∧
      (∀ j, test (stageIndex entry j) (state (j+1)) ↔
        j+1 = entry (stageIndex entry j + 1)) ∧
      Tendsto (fun j => Checks.observedGrade (blockExponent (stageIndex entry j)))
        atTop atTop := by
  classical
  have blocks (r : ℕ) (x : S) (hx : admissible r x) :
      ∃ b : ExitSegment (step r) (test r) x, admissible (r+1) (b.value b.length) := by
    obtain ⟨N, hN⟩ := forced r x hx
    exact exists_exitSegment (step r) (test r) (admissible (r+1)) x N
      (advance r x hx) hN (next r x hx)
  let pick (r : ℕ) (x : {x // admissible r x}) := Classical.choose (blocks r x x.property)
  have hpick (r : ℕ) (x : {x // admissible r x}) :
      admissible (r+1) ((pick r x).value (pick r x).length) :=
    Classical.choose_spec (blocks r x x.property)
  let starts : (r : ℕ) → {x // admissible r x} :=
    Nat.rec ⟨start, hstart⟩ (fun r x => ⟨(pick r x).value (pick r x).length, hpick r x⟩)
  let b (r : ℕ) := pick r (starts r)
  have join (r : ℕ) : (starts (r+1)).val = (b r).value (b r).length := rfl
  let e : ℕ → ℕ := Nat.rec 0 (fun r j => j + (b r).length)
  have ez : e 0 = 0 := rfl
  have es (r : ℕ) : e (r+1) = e r + (b r).length := rfl
  have em : StrictMono e := strictMono_nat_of_lt_succ fun r => by
    rw [es]
    exact Nat.lt_add_of_pos_right (b r).length_pos
  let value (r i : ℕ) := (b r).value i
  let state (j : ℕ) := value (stageIndex e j) (j - e (stageIndex e j))
  have atStart (r : ℕ) : state (e r) = (starts r).val := by
    calc
      _ = value r (e r - e r) := congrArg (fun k => value k (e r - e k))
        (stageIndex_at_entry e em ez r)
      _ = _ := by simpa only [Nat.sub_self] using (b r).first
  have onBlock (r i : ℕ) (hi : i ≤ (b r).length) :
      state (e r + i) = (b r).value i := by
    rcases hi.eq_or_lt with heq | hlt
    · subst i
      exact (congrArg state (es r).symm).trans ((atStart (r+1)).trans (join r))
    · have hidx : stageIndex e (e r + i) = r :=
        (stageIndex_eq_iff e em ez _ _).2 ⟨by omega, by rw [es]; omega⟩
      calc
        _ = value r (e r + i - e r) := congrArg (fun k => value k (e r + i - e k)) hidx
        _ = _ := by simp [value]
  have atOperation (j : ℕ) :
      step (stageIndex e j) (state j) (state (j+1)) ∧
      (test (stageIndex e j) (state (j+1)) ↔ j+1 = e (stageIndex e j + 1)) := by
    let r := stageIndex e j
    let i := j - e r
    have hleft : e r ≤ j := stageIndex_entered e ez j
    have hright : j < e r + (b r).length := by
      rw [← es]
      exact stageIndex_before_next e em j
    have heq : e r + i = j := Nat.add_sub_of_le hleft
    have hi : i < (b r).length := by dsimp [i]; omega
    have hj : state j = (b r).value i := by
      simpa only [heq] using onBlock r i hi.le
    have hj' : state (j+1) = (b r).value (i+1) := by
      simpa only [← Nat.add_assoc, heq] using onBlock r (i+1) (Nat.succ_le_of_lt hi)
    change step r (state j) (state (j+1)) ∧ (test r (state (j+1)) ↔ j+1 = e (r+1))
    rw [hj, hj', (b r).exit_iff i hi, es]
    exact ⟨(b r).legal i hi, by omega⟩
  refine ⟨e, state, ez, em, atStart 0, ?_, fun j => (atOperation j).1,
    fun j => (atOperation j).2,
    tendsto_observedGrade_atTop.comp (tendsto_stageIndex_atTop e em)⟩
  intro r
  rw [atStart]
  exact (starts r).property

/-- The scalar used at every actual index is summable. Block lengths may grow
arbitrarily. Each entrance inequality prices all operations in that block at
once, and the same scalar is available for every fixed observation grade. -/
theorem summable_scheduled_control (entry : ℕ → ℕ) (he : StrictMono entry)
    (hz : entry 0 = 0) (h C quota : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 < 1)
    (next : ∀ j, h (j+1) = h j ^ (65/32 : ℝ))
    (hC : ∀ r, 0 ≤ C r) (hsum : Summable quota)
    (budget : ∀ r, C r * h (entry r) ^ (1/3 : ℝ) /
      (1 - h (entry r) ^ ((1/3 : ℝ) * (65/32 - 1))) ≤ quota r) :
    Summable (fun j => C (stageIndex entry j) * h j ^ (1/3 : ℝ)) := by
  have hp (j : ℕ) : 0 < h j := by
    rw [amplitude_closed_form h h0 next j]
    exact Real.rpow_pos_of_pos h0 _
  have hlt (j : ℕ) : h j < 1 := by
    rw [amplitude_closed_form h h0 next j]
    exact Real.rpow_lt_one h0.le h1 (by positivity)
  apply Checks.summable_of_block_quotas _ quota (fun r => Finset.Ico (entry r) (entry (r+1)))
    (fun j => mul_nonneg (hC _) (Real.rpow_nonneg (hp j).le _)) hsum
  · intro j
    refine ⟨stageIndex entry j, ?_, ?_⟩
    · exact Finset.mem_Ico.mpr ⟨stageIndex_entered entry hz _, stageIndex_before_next entry he _⟩
    · intro r hr
      exact ((stageIndex_eq_iff entry he hz j r).mpr (Finset.mem_Ico.mp hr)).symm
  · intro r
    let e := entry r
    let N := entry (r+1) - e
    have hrec (l : ℕ) : h (e + l) = h e ^ ((65/32 : ℝ)^l) := by
      exact amplitude_closed_form (fun n => h (e+n)) (hp e)
        (fun n => by simpa only [← Nat.add_assoc] using next (e+n)) l
    rw [Finset.sum_Ico_eq_sum_range]
    calc
      _ = ∑ l ∈ Finset.range N, C r * (h e) ^ ((1/3 : ℝ) * (65/32 : ℝ)^l) := by
        apply Finset.sum_congr rfl
        intro l hl
        have hlen : l < entry (r+1) - e := Finset.mem_range.mp hl
        have hidx : stageIndex entry (e+l) = r :=
          (stageIndex_eq_iff entry he hz _ _).mpr ⟨by dsimp [e]; omega, by omega⟩
        change C (stageIndex entry (e+l)) * h (e+l) ^ (1/3 : ℝ) = _
        rw [hidx, hrec, ← Real.rpow_mul (hp e).le, mul_comm ((65/32 : ℝ)^l)]
      _ ≤ quota r := (Checks.finite_prefix_quota (h e) (1/3) (65/32) (C r)
        (hp e) (hlt e) (by norm_num) (by norm_num) (hC r) N).trans (budget r)

#print axioms forced_exit_of_high_estimates
#print axioms exists_block_budget_threshold
#print axioms summable_scheduled_control
#print axioms exists_exitSegment
#print axioms exists_scheduled_history
end CriticalEmbedding.Convergence
end
