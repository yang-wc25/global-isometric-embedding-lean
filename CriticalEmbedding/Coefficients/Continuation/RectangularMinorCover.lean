module

public import CriticalEmbedding.Coefficients.Continuation.RectangularPivot
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Every rectangular matrix of rank r lies on one of the finitely many
r-row, r-column invertible-minor charts. No symmetry is assumed. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Matrix

private theorem existsRankPreservingColumns {K M N : Type*} [Field K] [Fintype M] [Fintype N]
    (P : Matrix M N K) (r : ℕ) (hr : P.rank = r) :
    ∃ j : Fin r ↪ N, (P.submatrix id j).rank = r := by
  classical
  have basisCols := Submodule.exists_fun_fin_finrank_span_eq K (Set.range P.col)
  rw [← P.rank_eq_finrank_span_cols, hr] at basisCols
  obtain ⟨f, hmem, hspan, hind⟩ := basisCols
  let name (k : Fin r) : N := (hmem k).choose
  have hname (k : Fin r) : P.col (name k) = f k := (hmem k).choose_spec
  let j : Fin r ↪ N :=
    ⟨name, fun {a b} h => hind.injective ((hname a).symm.trans ((congrArg P.col h).trans (hname b)))⟩
  have hcols : (P.submatrix id j).col = f := funext hname
  refine ⟨j, ?_⟩
  rw [Matrix.rank_eq_finrank_span_cols, hcols, hspan, ← P.rank_eq_finrank_span_cols, hr]

/-- The candidate row and column embeddings range over finite sets, including
the unique empty pivot in rank zero. Their selections can depend on the matrix. -/
theorem existsInvertibleRectangularPivot {K M N : Type*} [Field K] [Fintype M] [Fintype N]
    (P : Matrix M N K) : ∃ (i : Fin P.rank ↪ M) (j : Fin P.rank ↪ N),
      (P.submatrix i j).det ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := existsRankPreservingColumns P P.rank rfl
  let U := P.submatrix id j
  have ht : U.transpose.rank = P.rank := U.rank_transpose.trans hj
  obtain ⟨i, hi⟩ := existsRankPreservingColumns U.transpose P.rank ht
  let A := P.submatrix i j
  have hr : A.rank = P.rank := A.rank_transpose.symm.trans hi
  have hfull : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa only [Fintype.card_fin] using hr)
  exact ⟨i, j, ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_surjective_iff_isUnit.mp hfull)).ne_zero⟩

#print axioms existsInvertibleRectangularPivot

end CriticalEmbedding.Coefficients.Continuation
