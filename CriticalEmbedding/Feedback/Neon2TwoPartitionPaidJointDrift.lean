import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration

/-- Split the one paid registered drift into the sum of its normal-row motion and
four-letter coefficient motion. All three conclusions use the same width, halo,
determinant threshold, and spectral fraction. The charge is on the sum, not two
independently purchased budgets. -/
theorem twoPartition_paid_joint_drift
    (motion rowRate coeffRate width halo reserve determinantPrice fraction : ℝ)
    (hRowRate : 0 ≤ rowRate)
    (hWidth : 0 < width) (hWidthOne : width ≤ 1)
    (hHalo : 0 ≤ halo) (hMotion : motion ≤ halo)
    (hReserve : 0 ≤ reserve) (hReserveOne : reserve ≤ 1)
    (hPaid : (rowRate + 4 * coeffRate + 1) * (halo / width) ≤
      min 1 (min (1 / determinantPrice) (fraction / determinantPrice)) * reserve) :
    rowRate * motion + 4 * (coeffRate * (halo / width)) ≤ 1 ∧
    rowRate * motion + 4 * (coeffRate * (halo / width)) ≤ reserve / determinantPrice ∧
    rowRate * motion + 4 * (coeffRate * (halo / width)) ≤ fraction * (reserve / determinantPrice) := by
  have hRatio : halo ≤ halo / width :=
    (le_div_iff₀ hWidth).mpr (mul_le_of_le_one_right hHalo hWidthOne)
  have hRatioNN : 0 ≤ halo / width := div_nonneg hHalo hWidth.le
  have hMotion' : rowRate * motion ≤ rowRate * (halo / width) :=
    mul_le_mul_of_nonneg_left (hMotion.trans hRatio) hRowRate
  have hCharge :
      rowRate * motion + 4 * (coeffRate * (halo / width)) ≤
        (rowRate + 4 * coeffRate + 1) * (halo / width) := by
    calc
      _ ≤ rowRate * (halo / width) + 4 * (coeffRate * (halo / width)) :=
        add_le_add hMotion' le_rfl
      _ = (rowRate + 4 * coeffRate) * (halo / width) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hRatioNN
  let tol := min 1 (min (1 / determinantPrice) (fraction / determinantPrice))
  have hOne : tol ≤ 1 := min_le_left _ _
  have hDet : tol ≤ 1 / determinantPrice := (min_le_right _ _).trans (min_le_left _ _)
  have hFrac : tol ≤ fraction / determinantPrice :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hLimit : rowRate * motion + 4 * (coeffRate * (halo / width)) ≤ tol * reserve :=
    hCharge.trans hPaid
  refine ⟨hLimit.trans ((mul_le_mul_of_nonneg_right hOne hReserve).trans (by rwa [one_mul])), ?_, ?_⟩
  · calc
      _ ≤ tol * reserve := hLimit
      _ ≤ (1 / determinantPrice) * reserve := mul_le_mul_of_nonneg_right hDet hReserve
      _ = reserve / determinantPrice := by ring
  · calc
      _ ≤ tol * reserve := hLimit
      _ ≤ (fraction / determinantPrice) * reserve := mul_le_mul_of_nonneg_right hFrac hReserve
      _ = fraction * (reserve / determinantPrice) := by ring

end CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
