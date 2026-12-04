import CriticalEmbedding.Coefficients.Checks.PrincipalPivot
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Pi

/-! Phase-one check of the sparse nonzero-column support bound at manuscript lines 925–934. -/

namespace CriticalEmbedding.Coefficients.Phase1Check

variable {K : Type*} [Field K]

noncomputable def nonzeroColumns {v : ℕ} (D : Matrix (Fin v) (Fin v) K) : Finset (Fin v) := by
  classical
  exact Finset.univ.filter fun j => D.col j ≠ 0

private theorem zeroColumnOfZeroPivotEntries {v : ℕ} (D : Matrix (Fin v) (Fin v) K)
    (i : Fin D.rank ↪ Fin v) (hp : (D.submatrix i i).det ≠ 0) (j : Fin v)
    (hj : ∀ k, D (i k) j = 0) : D.col j = 0 := by
  let R := D.submatrix i id
  have hle : Submodule.span K (Set.range R.row) ≤ Submodule.span K (Set.range D.row) :=
    Submodule.span_mono fun _ ⟨k, hk⟩ => ⟨i k, hk⟩
  have hfull : (D.submatrix i i).rank = D.rank := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hp
  have hspan : Submodule.span K (Set.range R.row) = Submodule.span K (Set.range D.row) := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [← D.rank_eq_finrank_span_row, ← R.rank_eq_finrank_span_row]
    calc
      D.rank = (D.submatrix i i).rank := hfull.symm
      _ ≤ R.rank := R.rank_submatrix_le id i
  let ev : (Fin v → K) →ₗ[K] K := LinearMap.proj j
  have hker : Submodule.span K (Set.range R.row) ≤ ev.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact hj k
  funext a
  exact hker (hspan.ge (Submodule.subset_span (Set.mem_range_self a)))

theorem existsPivotCoveringColumns {v : ℕ} (D : Matrix (Fin v) (Fin v) K)
    (hs : D.IsSymm) (star : Fin v → Finset (Fin v))
    (hsupp : ∀ k j, j ∉ star k → D k j = 0) :
    ∃ i : Fin D.rank ↪ Fin v, (D.submatrix i i).det ≠ 0 ∧
      nonzeroColumns D ⊆ Finset.univ.biUnion (fun k => star (i k)) := by
  classical
  obtain ⟨i, hp⟩ := existsPrincipalPivot D hs
  refine ⟨i, hp, ?_⟩
  intro j hj
  by_contra hmiss
  have hz (k : Fin D.rank) : D (i k) j = 0 := by
    apply hsupp
    exact fun h => hmiss (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, h⟩)
  have hn : D.col j ≠ 0 := (Finset.mem_filter.mp hj).2
  exact hn (zeroColumnOfZeroPivotEntries D i hp j hz)

theorem nonzeroColumnCardBound {v Δ : ℕ} (D : Matrix (Fin v) (Fin v) K)
    (hs : D.IsSymm) (star : Fin v → Finset (Fin v))
    (hsupp : ∀ k j, j ∉ star k → D k j = 0)
    (hdegree : ∀ k, (star k).card ≤ Δ + 1) :
    (nonzeroColumns D).card ≤ D.rank * (Δ + 1) := by
  classical
  obtain ⟨i, _, hcover⟩ := existsPivotCoveringColumns D hs star hsupp
  calc
    (nonzeroColumns D).card ≤ (Finset.univ.biUnion fun k => star (i k)).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ k : Fin D.rank, (star (i k)).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin D.rank, (Δ + 1) := Finset.sum_le_sum fun k _ => hdegree (i k)
    _ = D.rank * (Δ + 1) := by simp

#print axioms existsPivotCoveringColumns
#print axioms nonzeroColumnCardBound

end CriticalEmbedding.Coefficients.Phase1Check
