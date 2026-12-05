module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Tactic.Ring

/-! The radial Gaussian moments for the polar decomposition of complex dimension `m`. -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace CriticalEmbedding.NewBatch04

private theorem integral_volumeIoiPow_real (d : ℕ) (f : ℝ → ℝ) :
    (∫ r : Ioi (0 : ℝ), f r.1 ∂Measure.volumeIoiPow d) =
      ∫ r in Ioi (0 : ℝ), r ^ d * f r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun r : ℝ => Real.toNNReal (r ^ d) • f r)]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    exact congrArg (fun t : ℝ => t * f r) (Real.coe_toNNReal _ (pow_nonneg hr.out.le d))
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

theorem radialGaussianMoment {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (∫ r : Ioi (0 : ℝ), r.1 ^ (2 * k) * Real.exp (-r.1 ^ 2)
      ∂Measure.volumeIoiPow (2 * m - 1)) = ((k + (m - 1)).factorial : ℝ) / 2 := by
  let q := (2 * m - 1) + 2 * k
  have hq : (-1 : ℝ) < (q : ℝ) :=
    lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)
  have harg : ((q : ℝ) + 1) / 2 = ((k + (m - 1) : ℕ) : ℝ) + 1 := by
    have hn : q + 1 = 2 * (k + (m - 1)) + 2 := by dsimp [q]; omega
    have h : (q : ℝ) + 1 = 2 * ((k + (m - 1) : ℕ) : ℝ) + 2 := by exact_mod_cast hn
    linarith
  have hgamma := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (q : ℝ)) (by norm_num) hq
  rw [harg, Real.Gamma_nat_eq_factorial] at hgamma
  rw [integral_volumeIoiPow_real (2 * m - 1) (fun r => r ^ (2 * k) * Real.exp (-r ^ 2))]
  calc
    _ = ∫ r in Ioi (0 : ℝ), r ^ q * Real.exp (-r ^ 2) := by
      simp only [q, pow_add, mul_assoc]
    _ = 1 / 2 * ((k + (m - 1)).factorial : ℝ) := by
      simpa only [Real.rpow_natCast, Real.rpow_two] using hgamma
    _ = _ := by ring

theorem radialGaussianMoment_pos {m : ℕ} (hm : 0 < m) (k : ℕ) :
    0 < ∫ r : Ioi (0 : ℝ), r.1 ^ (2 * k) * Real.exp (-r.1 ^ 2)
      ∂Measure.volumeIoiPow (2 * m - 1) := by
  rw [radialGaussianMoment hm]
  exact div_pos (by exact_mod_cast Nat.factorial_pos (k + (m - 1))) (by norm_num)

theorem radialGaussianMoment_zero {m : ℕ} (hm : 0 < m) :
    (∫ r : Ioi (0 : ℝ), Real.exp (-r.1 ^ 2) ∂Measure.volumeIoiPow (2 * m - 1)) =
      ((m - 1).factorial : ℝ) / 2 := by
  simpa only [Nat.mul_zero, pow_zero, one_mul, Nat.zero_add] using radialGaussianMoment hm 0

end CriticalEmbedding.NewBatch04
