module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Phase-one checks for the block exponents

These are scalar checks of the actual ceiling and floor choices at fixed TeX
lines 3474–3497. They are not analytic correction estimates and do not assume
that an admissible geometric state exists. This module is not imported by the
public theorem entry point while the common interfaces remain unfrozen.
-/

public section

namespace CriticalEmbedding.Convergence.Checks

noncomputable def outputGrade (a : ℝ) : ℕ := ⌈10000 / a⌉₊ + 3

noncomputable def observedGrade (a : ℝ) : ℕ := max 3 ⌊1 / (4096 * a)⌋₊

theorem blockScaleMargins {a B β : ℝ}
    (ha : 0 < a) (haMax : a ≤ 1 / 32768)
    (hB : B ≤ a * ((64 / 129) * (1 + 1 / 4096)))
    (hβ0 : 0 ≤ β) (hβ : 2 * β ≤ a / 4096) :
    (32 / 10000) * a < a / 2 - B - a / 2048 ∧
    (488 / 100 : ℝ) < (a / 2048) * outputGrade a ∧
    (5000 : ℝ) < (a + 2 * β - B - a / 2048) * outputGrade a ∧
    (a + 2 * β) * observedGrade a < (1 / 4000 : ℝ) := by
  have hM : 10000 / a ≤ (outputGrade a : ℝ) := by
    dsimp [outputGrade]
    have hceil := Nat.le_ceil (10000 / a)
    push_cast
    linarith
  have haM : (10000 : ℝ) ≤ a * outputGrade a := by
    have := (div_le_iff₀ ha).mp hM
    nlinarith only [this]
  have hM0 : (0 : ℝ) ≤ outputGrade a := Nat.cast_nonneg _
  have hK : (observedGrade a : ℝ) ≤ 1 / (4096 * a) := by
    unfold observedGrade
    rw [Nat.cast_max]
    apply max_le
    · change (3 : ℝ) ≤ 1 / (4096 * a)
      apply (le_div_iff₀ (by positivity : 0 < 4096 * a)).mpr
      nlinarith only [haMax]
    · exact Nat.floor_le (by positivity)
  have haK : a * (observedGrade a : ℝ) ≤ 1 / 4096 := by
    have := (le_div_iff₀ (by positivity : 0 < 4096 * a)).mp hK
    nlinarith only [this]
  have hK0 : (0 : ℝ) ≤ observedGrade a := Nat.cast_nonneg _
  have hwide :
      a * (1 - (64 / 129) * (1 + 1 / 4096) - 1 / 2048) ≤
        a + 2 * β - B - a / 2048 := by
    linarith only [hB, hβ0]
  have hwideM := mul_le_mul_of_nonneg_right hwide hM0
  have hβK := mul_le_mul_of_nonneg_right hβ hK0
  constructor
  · nlinarith only [hB, ha]
  constructor
  · nlinarith only [haM]
  constructor
  · nlinarith only [hwideM, haM]
  · nlinarith only [haK, hβK]

#print axioms blockScaleMargins

end CriticalEmbedding.Convergence.Checks
