import CriticalEmbedding.SignedPencils.P02.AnnihilatorBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # An absolute dimension threshold for the fixed logarithmic test plane

For each fixed positive corank, the manuscript's explicit logarithmic
test dimension, including its ceiling and its additive constant, fits
inside the indicated ninth of the ambient space in all sufficiently large
dimensions. Specializing the corank to 96 fixes the threshold before any
manifold, metric, stress space, or pencil is chosen.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Filter
open SignedPencilScratch (pencilTestDim)

/-- The logarithmic test dimension fits in every fixed positive fraction
of the ambient dimension. -/
theorem eventually_pencilTestDim_div (c k : ℕ) (hc : 0 < c) (hk : 0 < k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c ≤ n ∧ pencilTestDim c n + 1 ≤ n / k := by
  let A : ℝ := 8 * (c : ℝ)^3 / Real.log 2
  let B : ℝ := A * Real.log 3 + (8 * (c : ℝ)^2 / Real.log 2) * Real.log ((c : ℝ)+1)
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact add_nonneg (mul_nonneg hA.le (Real.log_nonneg (by norm_num)))
      (mul_nonneg (div_nonneg (by positivity) hlog2.le) (Real.log_nonneg (by linarith)))
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hs := Real.isLittleO_log_id_atTop.def (show 0 < (2*k*A : ℝ)⁻¹ by positivity)
  have hev : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ A*Real.log x+B+22 ≤ x / k := by
    filter_upwards [hs,eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (2*(k : ℝ)*(B+22))] with x hx hx1 hxB
    change ‖Real.log x‖ ≤ (2*k*A : ℝ)⁻¹ * ‖x‖ at hx
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (by linarith : 0 ≤ x)] at hx
    have hAx : A * Real.log x ≤ x / (2*k) := calc
      _ ≤ A * ((2*k*A : ℝ)⁻¹*x) := mul_le_mul_of_nonneg_left hx hA.le
      _ = x / (2*k) := by field_simp [hA.ne',hk'.ne'] <;> ring
    refine ⟨hx1,(le_div_iff₀ hk').mpr ?_⟩
    have hh := (le_div_iff₀ (show 0 < 2*(k : ℝ) by positivity)).mp hAx
    nlinarith only [hh,hxB]
  obtain ⟨R,hR⟩ := eventually_atTop.mp hev
  refine ⟨max c ⌈R⌉₊, ?_⟩
  intro n hn
  have hcn : c ≤ n := (le_max_left _ _).trans hn
  have hRn : ⌈R⌉₊ ≤ n := (le_max_right _ _).trans hn
  have ⟨hn1,hbudget⟩ := hR (n:ℝ) ((Nat.le_ceil R).trans (by exact_mod_cast hRn))
  let w := A * Real.log (n:ℝ) + B
  have hw : 0 ≤ w := add_nonneg (mul_nonneg hA.le (Real.log_nonneg hn1)) hB
  have hd : pencilTestDim c n = ⌈w⌉₊ + 20 := by
    unfold pencilTestDim
    congr 2
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by linarith : (n:ℝ) ≠ 0)]
    dsimp [w,B,A]
    ring
  have hkR : (k : ℝ)*((⌈w⌉₊ : ℝ)+21) ≤ n := by
    have hceil := Nat.ceil_lt_add_one hw
    change w + 22 ≤ (n : ℝ)/k at hbudget
    have hh := (le_div_iff₀ hk').mp hbudget
    calc
      (k : ℝ) * ((⌈w⌉₊ : ℝ)+21) ≤ k*(w+22) :=
        mul_le_mul_of_nonneg_left (by linarith) hk'.le
      _ ≤ n := (mul_comm _ _).le.trans hh
  have hnat : (⌈w⌉₊ + 21) * k ≤ n := by
    exact_mod_cast (show ((⌈w⌉₊ : ℝ)+21)*(k : ℝ) ≤ n from (mul_comm _ _).le.trans hkR)
  refine ⟨hcn,?_⟩
  rw [hd]
  apply (Nat.le_div_iff_mul_le hk).mpr
  exact hnat

theorem eventually_pencilTestDim_ninth (c : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c ≤ n ∧ pencilTestDim c n + 1 ≤ n / 9 :=
  eventually_pencilTestDim_div c 9 hc (by norm_num)

/-- One absolute natural number suffices for the manuscript's corank 96
at every subsequent geometric input. -/
theorem absolutePencilDimension96 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 96 ≤ n ∧ pencilTestDim 96 n + 1 ≤ n / 9 :=
  eventually_pencilTestDim_ninth 96 (by norm_num)

end CriticalEmbedding.SignedPencils.P02
