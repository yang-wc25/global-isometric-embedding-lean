module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict margins for the actual four-term return

TeX 2599–2605 and 3252–3275 specify v = h^(a+2β), a ≤ 2⁻¹⁵,
2β < a/4096 and a reserved loss of 1/40. These numerical leaves turn the
individual position/velocity and remaining metric weights into the required
powers of h. They do not produce the coefficient bounds used as inputs.
-/

public section
namespace CriticalEmbedding.Correction.Phase1

/-- A convenient strict upper bound shared by all four coefficient grades. -/
theorem correction_scale_exponent_small {a β : ℝ}
    (ha : a ≤ 1/32768) (hβ : 2*β < a/4096) : a + 2*β < 1/1000 := by
  linarith

/-- Every velocity weight from degree one on has a strict margin above 2/5. -/
theorem quartic_velocity_exponent_gap {a β j : ℝ}
    (ha : a ≤ 1/32768) (hβ : 2*β < a/4096) (hj : 1 ≤ j) :
    (2:ℝ)/5 < j/2 - 1/40 - 3*(j-1)*(a+2*β)/2 := by
  have hc := correction_scale_exponent_small ha hβ
  have hp : 0 ≤ (j-1) * ((1:ℝ)/2 - 3*(a+2*β)/2) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The first unbalanced degree is five, with a strict margin above 2+1/8. -/
theorem quartic_metric_exponent_gap {a β j : ℝ}
    (ha : a ≤ 1/32768) (hβ : 2*β < a/4096) (hj : 5 ≤ j) :
    (2:ℝ) + 1/8 < j/2 - 1/40 - 3*(j-2)*(a+2*β)/2 := by
  have hc := correction_scale_exponent_small ha hβ
  have hp : 0 ≤ (j-5) * ((1:ℝ)/2 - 3*(a+2*β)/2) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Substituting the actual v = h^(a+2β) preserves the stated velocity price. -/
theorem quartic_velocity_power_bound {a β j h : ℝ}
    (ha : a ≤ 1/32768) (hβ : 2*β < a/4096) (hj : 1 ≤ j)
    (hh : 0 < h) (hh1 : h ≤ 1) :
    h^(j/2-1/40) * (h^(a+2*β))^(-3*(j-1)/2) ≤ h^((2:ℝ)/5) := by
  rw [← Real.rpow_mul hh.le, ← Real.rpow_add hh]
  apply Real.rpow_le_rpow_of_exponent_ge hh hh1
  have he := quartic_velocity_exponent_gap ha hβ hj
  nlinarith

/-- Substituting the same v bounds every remaining weight five through eight;
the estimate actually holds for all real weights at least five. -/
theorem quartic_metric_power_bound {a β j h : ℝ}
    (ha : a ≤ 1/32768) (hβ : 2*β < a/4096) (hj : 5 ≤ j)
    (hh : 0 < h) (hh1 : h ≤ 1) :
    h^(j/2-1/40) * (h^(a+2*β))^(-3*(j-2)/2) ≤ h^((2:ℝ)+1/8) := by
  rw [← Real.rpow_mul hh.le, ← Real.rpow_add hh]
  apply Real.rpow_le_rpow_of_exponent_ge hh hh1
  have he := quartic_metric_exponent_gap ha hβ hj
  nlinarith

#print axioms correction_scale_exponent_small
#print axioms quartic_velocity_exponent_gap
#print axioms quartic_metric_exponent_gap
#print axioms quartic_velocity_power_bound
#print axioms quartic_metric_power_bound

end CriticalEmbedding.Correction.Phase1
