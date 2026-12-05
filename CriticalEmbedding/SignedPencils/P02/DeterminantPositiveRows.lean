import CriticalEmbedding.SignedPencils.P02.DeterminantMinorSteps
import Mathlib.Order.Preorder.Finite

/-! # A positive consecutive minor in the pencil gap calculation

At each application of the transfer `(1+X)/(1-X)`, cumulative row addition
preserves any chosen nonnegative minor; the adjacent step can retain the
same rows or move them all one position. Starting with the selected columns
of the identity gives a strictly positive consecutive minor after `n` steps.
-/

namespace CriticalEmbedding.SignedPencils.P02

theorem cumulativeRows_preserves_nonneg {k : ℕ} (T : ℤ → Fin (k+1) → ℤ)
    (hT : ∀ r, StrictMono r → 0 ≤ rowMinor T r) (lo : ℤ) (r : Fin (k+1) → ℤ)
    (hr : StrictMono r) : 0 ≤ rowMinor (cumulativeRows T lo) r := by
  by_cases h : lo ≤ r 0
  · exact le_trans (hT r hr) (rowMinor_le_cumulativeRows T hT r hr lo h)
  · have hz : rowMinor (cumulativeRows T lo) r = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero (i := 0)
      intro q
      simp [cumulativeRows, Finset.Icc_eq_empty_of_lt (lt_of_not_ge h)]
    exact hz.ge

/-- The first `k` columns of the identity, extended by zero on negative rows. -/
def initialRows (k : ℕ) (t : ℤ) (q : Fin k) : ℤ := if t = (q.val : ℤ) then 1 else 0

def consecutiveRows (k : ℕ) (s : ℕ) (i : Fin k) : ℤ := (s : ℤ) + (i.val : ℤ)

theorem consecutiveRows_strictMono (k s : ℕ) : StrictMono (consecutiveRows k s) := by
  intro i j hij
  change (s : ℤ) + i.val < (s : ℤ) + j.val
  exact add_lt_add_right (by exact_mod_cast hij : (i.val : ℤ) < j.val) _

private theorem initialRows_identity (k : ℕ) :
    (fun i q => initialRows k (consecutiveRows k 0 i) q : Matrix (Fin k) (Fin k) ℤ) = (1 : Matrix (Fin k) (Fin k) ℤ) := by
  ext i q
  simp [initialRows, consecutiveRows, Matrix.one_apply, Fin.ext_iff]

private theorem initialRows_minor_nonneg (k : ℕ) (r : Fin k → ℤ) (hr : StrictMono r) :
    0 ≤ rowMinor (initialRows k) r := by
  classical
  by_cases allrows : ∀ i, ∃ q : Fin k, r i = (q.val : ℤ)
  · choose f hf using allrows
    have hmono : StrictMono f := by
      intro i j hij
      have h := hr hij
      rw [hf i, hf j] at h
      exact_mod_cast h
    have heq : r = consecutiveRows k 0 := by
      funext i
      simpa [hmono.eq_id, consecutiveRows] using hf i
    rw [heq, rowMinor, initialRows_identity, Matrix.det_one]
    decide
  · push Not at allrows
    obtain ⟨i,hi⟩ := allrows
    have hz : rowMinor (initialRows k) r = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero (i := i)
      intro q
      simp [initialRows, hi q]
    exact hz.ge

/-- The array obtained by repeatedly applying one adjacent and one cumulative factor. -/
def iteratedRows (k : ℕ) : ℕ → ℤ → Fin k → ℤ
  | 0 => initialRows k
  | n+1 => adjacentRows (cumulativeRows (iteratedRows k n) 0)

theorem iteratedRows_minor_nonneg (k n : ℕ) (r : Fin (k+1) → ℤ) (hr : StrictMono r) :
    0 ≤ rowMinor (iteratedRows (k+1) n) r := by
  induction n generalizing r with
  | zero => exact initialRows_minor_nonneg _ r hr
  | succ n ih =>
    have hc := cumulativeRows_preserves_nonneg (iteratedRows (k+1) n) ih 0
    exact le_trans (hc r hr) (rowMinor_le_adjacentRows _ hc r hr r (fun _ => Or.inl rfl))

/-- For every `s ≤ n` one can advance the whole interval exactly `s` times.
All intervening cumulative factors retain its previous determinant summand. -/
theorem iteratedRows_consecutive_minor_pos (k n s : ℕ) (hs : s ≤ n) :
    0 < rowMinor (iteratedRows (k+1) n) (consecutiveRows (k+1) s) := by
  induction n generalizing s with
  | zero =>
    have hs0 : s = 0 := by omega
    rw [hs0, iteratedRows, rowMinor, initialRows_identity, Matrix.det_one]
    decide
  | succ n ih =>
    let T := iteratedRows (k+1) n
    have ht := iteratedRows_minor_nonneg k n
    have hc := cumulativeRows_preserves_nonneg T ht 0
    have keep (d : ℕ) (hd : d ≤ n) :
        0 < rowMinor (cumulativeRows T 0) (consecutiveRows (k+1) d) := by
      apply lt_of_lt_of_le (ih d hd)
      apply rowMinor_le_cumulativeRows T ht _ (consecutiveRows_strictMono _ d)
      simp [consecutiveRows]
    by_cases h : s ≤ n
    · exact lt_of_lt_of_le (keep s h) (rowMinor_le_adjacentRows _ hc _
        (consecutiveRows_strictMono _ s) _ (fun _ => Or.inl rfl))
    · have hs' : s = n+1 := by omega
      subst s
      apply lt_of_lt_of_le (keep n le_rfl)
      apply rowMinor_le_adjacentRows _ hc _ (consecutiveRows_strictMono _ (n+1))
      intro i
      right
      simp [consecutiveRows]
      omega

end CriticalEmbedding.SignedPencils.P02
