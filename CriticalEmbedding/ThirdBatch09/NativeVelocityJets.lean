import CriticalEmbedding.Correction.Phase1.NativeFiniteReturnBounds
import CriticalEmbedding.Convergence.ScaleDecay

open Set
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09

open Convergence Correction.Phase1

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem nativePlacementJet_le_of_velocityTable
    (r k : ℕ) (hk : k ≤ Checks.observedGrade (blockExponent r))
    {h β C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hβ0 : 0 ≤ β) (hβ : 2 * β ≤ blockExponent r / 4096) (hC : 0 ≤ C)
    {O : Set X} (hO : IsOpen O) {z : X} (hz : z ∈ O) (V : X → Y)
    (hvalue : ‖V z‖ ≤ C * h ^ (2 / 5 : ℝ))
    (hvelocity : NativeVelocityTable (Checks.outputGrade (blockExponent (r + 1)) + 2)
      O z (h ^ (blockExponent r + 2 * β)) V (C * h ^ (2 / 5 : ℝ))) :
    ‖iteratedFDeriv ℝ k V z‖ ≤ C * h ^ (1 / 3 : ℝ) := by
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact hvalue.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num)) hC)
  | succ i =>
    let A := blockExponent r + 2 * β
    have hA : 0 ≤ A := add_nonneg (blockExponent_pos r).le (mul_nonneg (by norm_num) hβ0)
    have hi : i ≤ Checks.observedGrade (blockExponent r) := (Nat.le_succ i).trans hk
    have hgrade := observedGrade_le_nextOutput r
    have hraw := hvelocity.2 i (by omega)
    rw [norm_iteratedFDerivWithin_fderivWithin hO.uniqueDiffOn hz,
      iteratedFDerivWithin_of_isOpen (i + 1) hO hz] at hraw
    have hv : 0 < (h ^ A) ^ i := pow_pos (Real.rpow_pos_of_pos hh A) i
    have hjet : ‖iteratedFDeriv ℝ (i + 1) V z‖ ≤ C * h ^ (2 / 5 : ℝ) / (h ^ A) ^ i :=
      (le_div_iff₀ hv).mpr (by simpa only [A, mul_comm] using hraw)
    have horder : (i : ℝ) ≤ (Checks.observedGrade (blockExponent r) : ℝ) := by
      exact_mod_cast hi
    have hB : (0 : ℝ) ≤ blockExponent r * ((64 / 129) * (1 + 1 / 4096)) :=
      mul_nonneg (blockExponent_pos r).le (by norm_num)
    have hbudget := (operation_decay_powers (r := r) (B := 0) hh hh1 hβ0 hβ hB).2.2.2
    calc
      ‖iteratedFDeriv ℝ (i + 1) V z‖ ≤ C * h ^ (2 / 5 : ℝ) / (h ^ A) ^ i := hjet
      _ = C * h ^ (2 / 5 - A * (i : ℝ)) := by
        rw [Real.rpow_sub hh, Real.rpow_mul hh.le, Real.rpow_natCast]
        ring
      _ ≤ C * h ^ (2 / 5 - A * Checks.observedGrade (blockExponent r)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hh1
          (sub_le_sub_left (mul_le_mul_of_nonneg_left horder hA) _)) hC
      _ ≤ C * h ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hbudget hC

end CriticalEmbedding.ThirdBatch09
