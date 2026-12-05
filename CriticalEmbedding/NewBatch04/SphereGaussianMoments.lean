module

public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.Ring

/-! Complex Gaussian moments of monomials used in the Hardy sphere calculation. -/

@[expose] public section
noncomputable section

open MeasureTheory

namespace CriticalEmbedding.NewBatch04

theorem complexGaussianMonomialMoment (n : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ 2)) = Real.pi * n.factorial := by
  have hq : (-2 : ℝ) < ((2 * n : ℕ) : ℝ) :=
    lt_of_lt_of_le (by norm_num : (-2 : ℝ) < 0) (Nat.cast_nonneg _)
  have harg : (((2 * n : ℕ) : ℝ) + 2) / 2 = (n : ℝ) + 1 := by
    push_cast
    ring
  have hpi : (2 * Real.pi / 2) = Real.pi := by ring
  simpa only [Real.rpow_natCast, Real.rpow_two, hpi, harg, Real.Gamma_nat_eq_factorial] using
    Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := ((2 * n : ℕ) : ℝ)) (by norm_num) hq

theorem productGaussianMonomialMoment {m : ℕ} (a : Fin m → ℕ) :
    (∫ x : (Fin m → ℂ), (∏ i, ‖x i‖ ^ (2 * a i)) * Real.exp (-(∑ i, ‖x i‖ ^ 2))) =
      Real.pi ^ m * ((∏ i, (a i).factorial : ℕ) : ℝ) := by
  have hprod (x : Fin m → ℂ) :
      (∏ i, ‖x i‖ ^ (2 * a i)) * Real.exp (-(∑ i, ‖x i‖ ^ 2)) =
        ∏ i, (‖x i‖ ^ (2 * a i) * Real.exp (-‖x i‖ ^ 2)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum, Finset.prod_mul_distrib]
  calc
    _ = ∫ x : (Fin m → ℂ), ∏ i, (‖x i‖ ^ (2 * a i) * Real.exp (-‖x i‖ ^ 2)) := by
      simp_rw [hprod]
    _ = ∏ i, ∫ z : ℂ, ‖z‖ ^ (2 * a i) * Real.exp (-‖z‖ ^ 2) :=
      integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (E := fun _ : Fin m => ℂ)
        (fun i z => ‖z‖ ^ (2 * a i) * Real.exp (-‖z‖ ^ 2))
    _ = _ := by
      simp only [complexGaussianMonomialMoment, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Finset.prod_natCast]

end CriticalEmbedding.NewBatch04
