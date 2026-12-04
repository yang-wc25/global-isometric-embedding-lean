import CriticalEmbedding.Convergence.Checks.ScaleMargins
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring

/-! Block scales for the actual operation index, TeX 3474–3516 and 3653–3669. -/

noncomputable section
open Filter
open scoped Topology
namespace CriticalEmbedding.Convergence

def blockExponent (r : ℕ) : ℝ := (1 / 32768 : ℝ) * (129 / 130 : ℝ) ^ r

theorem blockExponent_pos (r : ℕ) : 0 < blockExponent r := by
  unfold blockExponent
  positivity

@[simp] theorem blockExponent_zero : blockExponent 0 = 1 / 32768 := by
  simp [blockExponent]

theorem blockExponent_succ (r : ℕ) :
    blockExponent (r + 1) = (129 / 130) * blockExponent r := by
  simp only [blockExponent, pow_succ]
  ring

theorem blockExponent_le (r : ℕ) : blockExponent r ≤ 1 / 32768 := by
  induction r with
  | zero => rw [blockExponent_zero]
  | succ r ih =>
    rw [blockExponent_succ]
    linarith only [ih, blockExponent_pos r]

theorem previousExponentBound {p r : ℕ} {βp : ℝ}
    (step : r = p ∨ r = p + 1) (hβp : 2 * βp ≤ blockExponent p / 4096) :
    (blockExponent p + 2 * βp) / (65 / 32 : ℝ) ≤
      blockExponent r * ((64 / 129) * (1 + 1 / 4096)) := by
  rcases step with stay | changeBlock
  · rw [stay]
    linarith only [hβp, blockExponent_pos p]
  · rw [changeBlock, blockExponent_succ]
    linarith only [hβp]

theorem carryWidth {h A : ℝ} (hh : 0 < h) :
    (h ^ (65 / 32 : ℝ)) ^ (A / (65 / 32 : ℝ)) = h ^ A := by
  rw [← Real.rpow_mul hh.le]
  congr 1
  ring

/-- Only the first operation has incoming exponent zero. A successor takes its
exponent from the outgoing scale of the block containing the previous operation. -/
def incomingExponent (stage : ℕ → ℕ) (β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (blockExponent (stage j) + 2 * β (stage j)) / (65 / 32)

@[simp] theorem initial_width (stage : ℕ → ℕ) (β : ℕ → ℝ) (h : ℝ) :
    h ^ incomingExponent stage β 0 = 1 := by
  simp [incomingExponent]

theorem incoming_width_succ (stage : ℕ → ℕ) (β : ℕ → ℝ) (j : ℕ)
    {h : ℝ} (hh : 0 < h) :
    (h ^ (65 / 32 : ℝ)) ^ incomingExponent stage β (j+1) =
      h ^ (blockExponent (stage j) + 2 * β (stage j)) := carryWidth hh

theorem incomingExponent_bound (stage : ℕ → ℕ) (β : ℕ → ℝ)
    (hs : ∀ j, stage (j + 1) = stage j ∨ stage (j + 1) = stage j + 1)
    (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096) (j : ℕ) :
    incomingExponent stage β j ≤ blockExponent (stage j) * ((64 / 129) * (1 + 1 / 4096)) := by
  cases j with
  | zero =>
    change 0 ≤ _
    exact mul_nonneg (blockExponent_pos _).le (by norm_num)
  | succ j => exact previousExponentBound (hs j) (hβ _)

theorem operation_scale_margins (stage : ℕ → ℕ) (β : ℕ → ℝ)
    (hs : ∀ j, stage (j + 1) = stage j ∨ stage (j + 1) = stage j + 1)
    (hβpos : ∀ r, 0 < β r) (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096) (j : ℕ) :
    let a := blockExponent (stage j)
    let B := incomingExponent stage β j
    let A := a + 2 * β (stage j)
    (32 / 10000) * a < a / 2 - B - a / 2048 ∧
    (488 / 100 : ℝ) < (a / 2048) * Checks.outputGrade a ∧
    5000 < (A - B - a / 2048) * Checks.outputGrade a ∧
    A * Checks.observedGrade a < 1 / 4000 :=
  Checks.blockScaleMargins (blockExponent_pos _) (blockExponent_le _)
    (incomingExponent_bound stage β hs hβ j) (hβpos _).le (hβ _)

/-- The norm used to budget the actual displacement is among the derivatives
already supplied by the correction at the next finite output grade. -/
theorem observedGrade_le_nextOutput (r : ℕ) :
    Checks.observedGrade (blockExponent r) ≤ Checks.outputGrade (blockExponent (r+1)) := by
  have ha := blockExponent_pos r
  have ha' := blockExponent_pos (r+1)
  have hratio : (1 : ℝ) / (4096 * blockExponent r) ≤ 10000 / blockExponent (r+1) := by
    apply (div_le_div_iff₀ (by positivity) ha').2
    rw [blockExponent_succ]
    linarith only [ha]
  have hn := (Nat.floor_le (by positivity : (0:ℝ) ≤ 1 / (4096 * blockExponent r))).trans
    (hratio.trans (Nat.le_ceil _))
  have hnat : ⌊1 / (4096 * blockExponent r)⌋₊ ≤ ⌈10000 / blockExponent (r+1)⌉₊ := by
    exact_mod_cast hn
  unfold Checks.observedGrade Checks.outputGrade
  omega

/-- The exact amplitude on the same operation index, independent of the block switches. -/
theorem amplitude_closed_form (h : ℕ → ℝ) (h0 : 0 < h 0)
    (next : ∀ j, h (j+1) = h j ^ (65 / 32 : ℝ)) (j : ℕ) :
    h j = h 0 ^ ((65 / 32 : ℝ) ^ j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [next, ih, ← Real.rpow_mul h0.le, pow_succ]

theorem tendsto_amplitude_zero (h : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 < 1)
    (next : ∀ j, h (j+1) = h j ^ (65 / 32 : ℝ)) : Tendsto h atTop (𝓝 0) := by
  apply squeeze_zero (fun j => ?_) (fun j => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1)
  · rw [amplitude_closed_form h h0 next j]
    exact Real.rpow_nonneg h0.le _
  · rw [amplitude_closed_form h h0 next j, ← Real.rpow_natCast (h 0) j]
    apply Real.rpow_le_rpow_of_exponent_ge h0 h1.le
    have hb := one_add_mul_sub_le_pow (a := (65 / 32 : ℝ)) (by norm_num) j
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    linarith only [hb, hj]

theorem tendsto_blockExponent_zero : Tendsto blockExponent atTop (𝓝 0) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (129 / 130 : ℝ) by norm_num) (by norm_num)
  change Tendsto (fun r : ℕ => (1 / 32768 : ℝ) * (129 / 130 : ℝ) ^ r) atTop (𝓝 0)
  simpa only [mul_zero] using hp.const_mul (1 / 32768 : ℝ)

/-- The observable grade grows along every sufficiently late block, with no
uniform bound on how many operations an individual block can contain. -/
theorem tendsto_observedGrade_atTop :
    Tendsto (fun r => Checks.observedGrade (blockExponent r)) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  have hε : 0 < 1 / (4096 * ((k : ℝ) + 1)) := by positivity
  filter_upwards [tendsto_blockExponent_zero.eventually_lt_const hε] with r hr
  apply le_trans _ (le_max_right _ _)
  apply Nat.le_floor
  have ha := blockExponent_pos r
  apply (le_div_iff₀ (by positivity : 0 < 4096 * blockExponent r)).2
  have hsmall := (lt_div_iff₀ (by positivity : 0 < 4096 * ((k : ℝ) + 1))).1 hr
  nlinarith only [hsmall, ha]

#print axioms blockExponent_pos
#print axioms blockExponent_zero
#print axioms blockExponent_succ
#print axioms blockExponent_le
#print axioms previousExponentBound
#print axioms carryWidth
#print axioms initial_width
#print axioms incoming_width_succ
#print axioms incomingExponent_bound
#print axioms operation_scale_margins
#print axioms observedGrade_le_nextOutput
#print axioms amplitude_closed_form
#print axioms tendsto_amplitude_zero
#print axioms tendsto_blockExponent_zero
#print axioms tendsto_observedGrade_atTop
end CriticalEmbedding.Convergence
end
