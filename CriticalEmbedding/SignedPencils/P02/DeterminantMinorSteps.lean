import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Basic

/-! # Minors after adjacent and cumulative row additions

The factors in the proof of strict positivity of the gap determinant (manuscript
1839–1854) act on rows by a one-step sum or a cumulative sum. The inequalities
below keep a specified term of the determinant expansion with its positive sign.
-/

namespace CriticalEmbedding.SignedPencils.P02

/-- A square minor with fixed ordered columns and the indicated rows. -/
def rowMinor {k : ℕ} (T : ℤ → Fin k → ℤ) (r : Fin k → ℤ) : ℤ :=
  Matrix.det (fun i q => T (r i) q : Matrix (Fin k) (Fin k) ℤ)

/-- Repeated rows have zero determinant, so a weakly increasing row choice also
has nonnegative minor if all strictly increasing choices do. -/
theorem rowMinor_nonneg_of_monotone {k : ℕ} (T : ℤ → Fin k → ℤ)
    (hT : ∀ r, StrictMono r → 0 ≤ rowMinor T r) (r : Fin k → ℤ) (hr : Monotone r) :
    0 ≤ rowMinor T r := by
  by_cases h : Function.Injective r
  · exact hT r (hr.strictMono_of_injective h)
  · obtain ⟨i,j,heq,hij⟩ : ∃ i j, r i = r j ∧ i ≠ j := by
      by_contra! hn
      exact h (fun {i j} hij => hn i j hij)
    have hz : rowMinor T r = 0 := Matrix.det_zero_of_row_eq hij (congrArg T heq)
    exact hz.ge

/-- For independent finite choices of rows, keep any nominated determinant
summand. Ties among selected rows contribute zero. -/
theorem rowMinor_le_det_rowSums {k : ℕ} (T : ℤ → Fin k → ℤ)
    (hT : ∀ r, StrictMono r → 0 ≤ rowMinor T r)
    (windows : Fin k → Finset ℤ)
    (hord : ∀ r : Fin k → ℤ, (∀ i, r i ∈ windows i) → Monotone r)
    (r : Fin k → ℤ) (hr : ∀ i, r i ∈ windows i) :
    rowMinor T r ≤ Matrix.det (fun i => ∑ t ∈ windows i, T t : Matrix (Fin k) (Fin k) ℤ) := by
  classical
  have expand : Matrix.det (fun i => ∑ t ∈ windows i, T t : Matrix (Fin k) (Fin k) ℤ) =
      ∑ f ∈ Fintype.piFinset windows, rowMinor T f :=
    Matrix.detRowAlternating.toMultilinearMap.map_sum_finset (fun _ t => T t) windows
  rw [expand]
  apply Finset.single_le_sum (f := rowMinor T)
  · intro f hf
    exact rowMinor_nonneg_of_monotone T hT f (hord f (Fintype.mem_piFinset.mp hf))
  · exact Fintype.mem_piFinset.mpr hr

/-- Application of the unit lower bidiagonal factor. -/
def adjacentRows {k : ℕ} (T : ℤ → Fin k → ℤ) (t : ℤ) : Fin k → ℤ :=
  T t + T (t - 1)

/-- At each selected row, either the diagonal or the subdiagonal summand can
be nominated; all other terms of the expanded minor are nonnegative. -/
theorem rowMinor_le_adjacentRows {k : ℕ} (T : ℤ → Fin k → ℤ)
    (hT : ∀ r, StrictMono r → 0 ≤ rowMinor T r) (r : Fin k → ℤ) (hr : StrictMono r)
    (s : Fin k → ℤ) (hs : ∀ i, s i = r i ∨ s i = r i - 1) :
    rowMinor T s ≤ rowMinor (adjacentRows T) r := by
  classical
  let windows (i : Fin k) : Finset ℤ := {r i, r i-1}
  have hord (v : Fin k → ℤ) (hv : ∀ i, v i ∈ windows i) : Monotone v := by
    intro i j hij
    rcases eq_or_lt_of_le hij with h | h
    · subst j; rfl
    · have hij' := hr h
      have hi : v i = r i ∨ v i = r i-1 := by simpa [windows] using hv i
      have hj : v j = r j ∨ v j = r j-1 := by simpa [windows] using hv j
      omega
  have keep := rowMinor_le_det_rowSums T hT windows hord s (fun i => by simpa [windows] using hs i)
  have heval (i : Fin k) : (∑ t ∈ windows i, T t) = adjacentRows T (r i) := by
    have h : r i ≠ r i-1 := by omega
    simp [windows, adjacentRows, h]
  simpa only [heval, rowMinor] using keep

/-- Application of the unit lower triangular matrix of ones, with first row index `lo`. -/
def cumulativeRows {k : ℕ} (T : ℤ → Fin k → ℤ) (lo t : ℤ) : Fin k → ℤ :=
  ∑ x ∈ Finset.Icc lo t, T x

/-- Cumulative row addition preserves each nominated ordered minor as a lower bound.
The consecutive row differences split the expansion into ordered disjoint intervals. -/
theorem rowMinor_le_cumulativeRows {k : ℕ} (T : ℤ → Fin (k+1) → ℤ)
    (hT : ∀ r, StrictMono r → 0 ≤ rowMinor T r) (r : Fin (k+1) → ℤ)
    (hr : StrictMono r) (lo : ℤ) (hlo : lo ≤ r 0) :
    rowMinor T r ≤ rowMinor (cumulativeRows T lo) r := by
  classical
  let windows : Fin (k+1) → Finset ℤ := Fin.cases (Finset.Icc lo (r 0))
    (fun i => Finset.Ioc (r i.castSucc) (r i.succ))
  have upper (i : Fin (k+1)) {x : ℤ} (hx : x ∈ windows i) : x ≤ r i := by
    induction i using Fin.cases with
    | zero => exact (Finset.mem_Icc.mp hx).2
    | succ i => exact (Finset.mem_Ioc.mp hx).2
  have hord (v : Fin (k+1) → ℤ) (hv : ∀ i, v i ∈ windows i) : Monotone v := by
    apply StrictMono.monotone
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact (upper _ (hv i.castSucc)).trans_lt (Finset.mem_Ioc.mp (hv i.succ)).1
  have hm (i : Fin (k+1)) : r i ∈ windows i := by
    induction i using Fin.cases with
    | zero => exact Finset.mem_Icc.mpr ⟨hlo, le_rfl⟩
    | succ i => exact Finset.mem_Ioc.mpr ⟨hr i.castSucc_lt_succ, le_rfl⟩
  have keep := rowMinor_le_det_rowSums T hT windows hord r hm
  apply le_trans keep
  apply le_of_eq
  symm
  apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
  · intro q; rfl
  · intro i q
    have hab : lo ≤ r i.castSucc := hlo.trans (hr.monotone (Fin.zero_le _))
    have hbc : r i.castSucc ≤ r i.succ := (hr i.castSucc_lt_succ).le
    have hu : Finset.Icc lo (r i.castSucc) ∪ Finset.Ioc (r i.castSucc) (r i.succ) =
        Finset.Icc lo (r i.succ) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hd : Disjoint (Finset.Icc lo (r i.castSucc)) (Finset.Ioc (r i.castSucc) (r i.succ)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact ((Finset.mem_Ioc.mp hy).1).not_ge (Finset.mem_Icc.mp hx).2
    change (∑ x ∈ Finset.Icc lo (r i.succ), T x) q =
      (∑ x ∈ Finset.Ioc (r i.castSucc) (r i.succ), T x) q +
        1 * (∑ x ∈ Finset.Icc lo (r i.castSucc), T x) q
    rw [← hu, Finset.sum_union hd, Pi.add_apply, one_mul, add_comm]

end CriticalEmbedding.SignedPencils.P02
