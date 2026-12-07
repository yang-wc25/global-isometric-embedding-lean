import CriticalEmbedding.Convergence.ScaleDecay
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Loss of the incoming width in the original residual

At every observed order the incoming width costs less than half of the
amplitude exponent. The zeroth component and all higher observed components
can consequently use the same summable majorant on an actual operation run.
The series bound for a tail starts at the amplitude of that very operation.
-/

noncomputable section
open Filter
open scoped Topology BigOperators

namespace CriticalEmbedding.Convergence

/-- The current standard table already contains every currently observed
order, including the three low derivatives. -/
theorem observedGrade_le_output (r : ℕ) :
    Checks.observedGrade (blockExponent r) ≤ Checks.outputGrade (blockExponent r) := by
  have ha := blockExponent_pos r
  have ratio : (1 : ℝ)/(4096*blockExponent r) ≤ 10000/blockExponent r := by
    apply (div_le_div_iff₀ (by positivity) ha).mpr
    linarith only [ha]
  have rounded := (Nat.floor_le (by positivity : (0 : ℝ) ≤ 1/(4096*blockExponent r))).trans
    (ratio.trans (Nat.le_ceil _))
  have lower : ⌊1/(4096*blockExponent r)⌋₊ ≤ ⌈10000/blockExponent r⌉₊ := by exact_mod_cast rounded
  unfold Checks.observedGrade Checks.outputGrade
  omega

/-- Undoing all k powers of the inherited width leaves the same positive
half power, including at the first step with incoming exponent zero. -/
theorem incoming_width_residual_decay {r k : ℕ} {h B : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (hB0 : 0 ≤ B)
    (hB : B ≤ blockExponent r * ((64/129)*(1+1/4096)))
    (hk : k ≤ Checks.observedGrade (blockExponent r)) :
    h/(h^B)^k ≤ h^(1/2 : ℝ) := by
  have ha := blockExponent_pos r
  have hβ : 2*(0 : ℝ) ≤ blockExponent r/4096 := by linarith only [ha]
  have margin := (Checks.blockScaleMargins ha (blockExponent_le r) hB (le_refl (0 : ℝ)) hβ).2.2.2
  have observed : blockExponent r * (Checks.observedGrade (blockExponent r) : ℝ) < 1/4000 := by
    simpa only [mul_zero,add_zero] using margin
  have hBa : B ≤ blockExponent r := by linarith only [hB,ha]
  have grade : (k : ℝ) ≤ Checks.observedGrade (blockExponent r) := by exact_mod_cast hk
  have spent : B*(k : ℝ) < 1/4000 :=
    ((mul_le_mul_of_nonneg_left grade hB0).trans
      (mul_le_mul_of_nonneg_right hBa (Nat.cast_nonneg _))).trans_lt observed
  calc
    h/(h^B)^k = h^(1-B*(k : ℝ)) := by
      rw [Real.rpow_sub hh,Real.rpow_one,Real.rpow_mul hh.le,Real.rpow_natCast]
    _ ≤ h^(1/2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith only [spent])

/-- A width-weighted residual row at the observed order gives an ordinary
norm estimate for the identical tensor, with no width on the left. -/
theorem observed_residual_norm_le {V : Type*} [SeminormedAddCommGroup V]
    {r k : ℕ} {h B : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hB0 : 0 ≤ B)
    (hB : B ≤ blockExponent r * ((64/129)*(1+1/4096)))
    (hk : k ≤ Checks.observedGrade (blockExponent r)) (v : V) (row : (h^B)^k * ‖v‖ ≤ h) :
    ‖v‖ ≤ h^(1/2 : ℝ) := by
  have paid : ‖v‖*(h^B)^k ≤ h := by simpa only [mul_comm] using row
  exact ((le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos hh B) k)).mpr paid).trans
    (incoming_width_residual_decay hh h1 hB0 hB hk)

private theorem operation_power_tail (h : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 < 1)
    (next : ∀ j, h (j+1) = h j^(65/32 : ℝ)) (p : ℝ) (hp : 0 < p) (N : ℕ) :
    Summable (fun j : ℕ ↦ h (j+N)^p) ∧
      (∑' j : ℕ, h (j+N)^p) ≤ h N^p/(1-h N^(p*((65/32 : ℝ)-1))) := by
  have hN : 0 < h N := by
    rw [amplitude_closed_form h h0 next N]
    exact Real.rpow_pos_of_pos h0 _
  have hN1 : h N < 1 := by
    rw [amplitude_closed_form h h0 next N]
    exact Real.rpow_lt_one h0.le h1 (by positivity)
  let shifted := fun j : ℕ ↦ h (j+N)
  have zero : shifted 0 = h N := by simp only [shifted,zero_add]
  have positive : 0 < shifted 0 := by rwa [zero]
  have step (j : ℕ) : shifted (j+1) = shifted j^(65/32 : ℝ) := by
    change h (j+1+N) = h (j+N)^(65/32 : ℝ)
    rw [show j+1+N = (j+N)+1 by omega,next]
  have form (j : ℕ) : h (j+N)^p = h N^(p*(65/32 : ℝ)^j) := by
    change shifted j^p = _
    rw [amplitude_closed_form shifted positive step j,zero,← Real.rpow_mul hN.le,mul_comm ((65/32 : ℝ)^j) p]
  have partialBound (K : ℕ) : (∑ j ∈ Finset.range K, h (j+N)^p) ≤ h N^p/(1-h N^(p*((65/32 : ℝ)-1))) := by
    simp_rw [form]
    simpa only [one_mul] using
      Checks.finite_prefix_quota (h N) p (65/32) 1 hN hN1
        (by first | exact hp | exact hp.le | norm_num) (by first | exact hp | exact hp.le | norm_num) (by norm_num) K
  have nonnegative (j : ℕ) : 0 ≤ h (j+N)^p := by
    rw [form]
    exact Real.rpow_nonneg hN.le _
  exact ⟨summable_of_sum_range_le nonnegative partialBound,
    Real.tsum_le_of_sum_range_le nonnegative partialBound⟩

/-- Every positive power of the amplitude of the same operation sequence is
summable, with only the initial strict unit bound. -/
theorem amplitude_power_summable (h : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 < 1)
    (next : ∀ j, h (j+1) = h j^(65/32 : ℝ)) (p : ℝ) (hp : 0 < p) :
    Summable (fun j : ℕ ↦ h j^p) := by
  simpa only [Nat.add_zero] using (operation_power_tail h h0 h1 next p hp 0).1

/-- The unspent series after N steps is priced from h N itself. -/
theorem amplitude_power_tail (h : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 < 1)
    (next : ∀ j, h (j+1) = h j^(65/32 : ℝ)) (p : ℝ) (hp : 0 < p) (N : ℕ) :
    (∑' j : ℕ, h (j+N)^p) ≤ h N^p/(1-h N^(p*((65/32 : ℝ)-1))) :=
  (operation_power_tail h h0 h1 next p hp N).2

/-- Fixed-order tensor jets may enter their observed range only after a
finite prefix. An eventual norm estimate suffices for both absolute and
vector-valued summability on the entire run. -/
theorem amplitude_power_summable_of_eventually_norm {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (h : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 < 1) (next : ∀ j, h (j+1) = h j^(65/32 : ℝ))
    (p : ℝ) (hp : 0 < p) (C : ℝ) (f : ℕ → V) (bound : ∀ᶠ j in atTop, ‖f j‖ ≤ C*h j^p) :
    Summable (fun j ↦ ‖f j‖) ∧ Summable f := by
  have major := (amplitude_power_summable h h0 h1 next p hp).mul_left C
  have absolute : Summable (fun j ↦ ‖f j‖) := by
    apply Summable.of_norm_bounded_eventually_nat major
    filter_upwards [bound] with j hj
    exact (Real.norm_of_nonneg (norm_nonneg (f j))).le.trans hj
  exact ⟨absolute,absolute.of_norm⟩

end CriticalEmbedding.Convergence
end
