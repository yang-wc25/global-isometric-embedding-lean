import CriticalEmbedding.SignedPencils.P02.Algebra
import CriticalEmbedding.SignedPencils.P02.DeterminantBounds
import CriticalEmbedding.SignedPencils.P02.DeterminantPositiveRows
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # Strict positivity of the gap determinant

The transfer series at the sign representation is `(1+X)/(1-X)`. Its
numerator and inverse denominator act on coefficient rows by the adjacent
and cumulative factors, respectively. Reading the indicated consecutive
minor identifies the combinatorial positive minor with `2^(j+1) * D_j`.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open PowerSeries

private def seriesRows {k : ℕ} (F : Fin k → PowerSeries ℤ) (t : ℤ) (q : Fin k) : ℤ :=
  if t < 0 then 0 else coeff t.toNat (F q)

private theorem natCast_not_neg (m : ℕ) : ¬ (m : ℤ) < 0 := by omega

private theorem seriesRows_cumulative {k : ℕ} (F : Fin k → PowerSeries ℤ) :
    seriesRows (fun q => F q * mk 1) = cumulativeRows (seriesRows F) 0 := by
  funext t q
  cases t with
  | negSucc m => simp [seriesRows, cumulativeRows, Finset.Icc_eq_empty_of_lt]
  | ofNat m =>
    change seriesRows _ (m : ℤ) q = cumulativeRows _ 0 (m : ℤ) q
    have hto : ((m : ℤ) + 1).toNat = m + 1 := by omega
    simp [seriesRows, cumulativeRows, Int.Icc_eq_finset_map, Finset.sum_apply,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk, hto, natCast_not_neg]

private theorem seriesRows_adjacent {k : ℕ} (F : Fin k → PowerSeries ℤ) :
    seriesRows (fun q => F q * (1+X)) = adjacentRows (seriesRows F) := by
  funext t q
  cases t with
  | negSucc m =>
    simp [seriesRows, adjacentRows]
  | ofNat m =>
    change seriesRows _ (m:ℤ) q = adjacentRows _ (m:ℤ) q
    cases m with
    | zero => simp [seriesRows, adjacentRows, coeff_zero_eq_constantCoeff_apply]
    | succ m =>
      have shift : coeff (m+1) (F q * X) = coeff m (F q) := by
        simp
      have hn : ¬ (m : ℤ) + 1 < 0 := by omega
      simp [seriesRows, adjacentRows, mul_add, shift, hn, natCast_not_neg]

private theorem signRatio_factorization :
    lineRatio (-1 : ℤ) = (mk 1 : PowerSeries ℤ) * (1+X) := by
  have hden : lineRatio (-1 : ℤ) * (1-X) = 1+X := by
    simpa [sub_eq_add_neg] using lineRatio_mul_denominator (-1 : ℤ) (by decide)
  have hgeo := mk_one_mul_one_sub_eq_one ℤ
  calc
    _ = lineRatio (-1 : ℤ) * ((mk 1) * (1-X)) := by rw [hgeo, mul_one]
    _ = (mk 1) * (lineRatio (-1 : ℤ) * (1-X)) := by ring
    _ = _ := by rw [hden]

private theorem iteratedRows_series (k n : ℕ) :
    iteratedRows k n = seriesRows (fun q : Fin k => lineRatio (-1 : ℤ) ^ n * X ^ q.val) := by
  induction n with
  | zero =>
    funext t q
    cases t with
    | negSucc m =>
      have h : Int.negSucc m ≠ (q.val : ℤ) := by omega
      simp [iteratedRows, initialRows, seriesRows, h]
    | ofNat m => simp [iteratedRows, initialRows, seriesRows, coeff_X_pow]
  | succ n ih =>
    rw [iteratedRows, ih, ← seriesRows_cumulative, ← seriesRows_adjacent]
    congr 1
    funext q
    rw [pow_succ, signRatio_factorization]
    ring

/-- The determinant in line 1834 is strictly positive whenever `j < n`. -/
theorem gapDeterminant_pos (n j : ℕ) (hj : j < n) : 0 < gapDeterminant n j := by
  have hm : (fun i q => iteratedRows (j+1) n (consecutiveRows (j+1) (j+1) i) q :
      Matrix (Fin (j+1)) (Fin (j+1)) ℤ) = (2 : ℤ) • gapMatrix n j := by
    ext i q
    have hq : q.val ≤ j+1+i.val := by have := q.isLt; omega
    have hpos : 0 < j+1+i.val-q.val := by have := q.isLt; omega
    obtain ⟨s,hs⟩ : ∃ s, j+1+i.val-q.val = s+1 := ⟨j+1+i.val-q.val-1, by omega⟩
    have hn : ¬ (j:ℤ)+1+(i.val:ℤ) < 0 := by omega
    have hto : ((j:ℤ)+1+(i.val:ℤ)).toNat = j+1+i.val := by omega
    rw [iteratedRows_series]
    simp [seriesRows, consecutiveRows, gapMatrix, gapIndex, coeff_mul_X_pow', hn, hto, hq, hs,
      coeff_negative_lineRatio_pow]
  have h := iteratedRows_consecutive_minor_pos j n (j+1) hj
  unfold rowMinor at h
  rw [hm, Matrix.det_smul, Fintype.card_fin] at h
  exact pos_of_mul_pos_right h (by positivity)

/-- Both size assertions for the actual integer used on the singular-value gap. -/
theorem gapDeterminant_bounds (n j : ℕ) (hj : j < n) :
    1 ≤ gapDeterminant n j ∧
      gapDeterminant n j ≤ ((j+1).factorial : ℤ) * (3*(n:ℤ))^((j+1)^2) := by
  have h := gapDeterminant_pos n j hj
  exact ⟨by omega, le_trans (le_abs_self _) (abs_gapDeterminant_le n j (by omega))⟩

end CriticalEmbedding.SignedPencils.P02
