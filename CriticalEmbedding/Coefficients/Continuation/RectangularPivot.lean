module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Rectangular rank strata on an actual invertible minor chart at manuscript
634, 986–995, 1011–1017 and 1102–1111. Row and column names are independent. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Matrix

/-- At an invertible rectangular pivot, the original row and column samples
recover the entire low-rank matrix. Row and column embeddings can differ. -/
theorem reconstructRectangularAtPivot {K M N : Type*} [Field K] [Fintype M] [Fintype N]
    {r : ℕ} (P : Matrix M N K) (i : Fin r ↪ M) (j : Fin r ↪ N)
    (hpiv : (P.submatrix i j).det ≠ 0) (hr : P.rank ≤ r) :
    P = P.submatrix id j * ((P.submatrix i j)⁻¹ * P.submatrix i id) := by
  classical
  let U := P.submatrix id j
  let A := P.submatrix i j
  let R := P.submatrix i id
  have hA : A.rank = r := by simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hpiv
  have hAU : A.rank ≤ U.rank := U.rank_submatrix_le i id
  have hle : Submodule.span K (Set.range U.col) ≤ Submodule.span K (Set.range P.col) :=
    Submodule.span_mono (fun _ ⟨k, hk⟩ => ⟨j k, hk⟩)
  have hsp : Submodule.span K (Set.range U.col) = Submodule.span K (Set.range P.col) := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [← P.rank_eq_finrank_span_cols, ← U.rank_eq_finrank_span_cols]
    exact hr.trans (hA.symm.le.trans hAU)
  have hc (k : N) : ∃ y, U.mulVecLin y = P.col k := by
    apply LinearMap.mem_range.mp
    rw [Matrix.range_mulVecLin, hsp]
    exact Submodule.subset_span (Set.mem_range_self k)
  let Y : Matrix (Fin r) N K := fun l k => (hc k).choose l
  have hP : P = U * Y := by
    ext l k
    exact congrFun (hc k).choose_spec.symm l
  have hR : R = A * Y := by
    ext l k
    exact congrFun (congrFun hP (i l)) k
  change P = U * (A⁻¹ * R)
  rw [hR, Matrix.nonsing_inv_mul_cancel_left A Y (isUnit_iff_ne_zero.mpr hpiv)]
  exact hP

/-- The Schur residual is an actual defining equation on the invertible
minor chart. It applies to rectangular matrices over any field, including
rank-zero pivots and empty complementary blocks. -/
theorem rectangularRankIffSchurZero {K : Type*} [Field K] {r m n : ℕ}
    (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) (Fin n) K)
    (C : Matrix (Fin m) (Fin r) K) (D : Matrix (Fin m) (Fin n) K) (hpiv : A.det ≠ 0) :
    (fromBlocks A B C D).rank ≤ r ↔ D - C * (A⁻¹ * B) = 0 := by
  classical
  let P := fromBlocks A B C D
  let U : Matrix (Fin r ⊕ Fin m) (Fin r) K := P.submatrix id Sum.inl
  constructor
  · intro hr
    have h := reconstructRectangularAtPivot P Function.Embedding.inl Function.Embedding.inl hpiv hr
    apply sub_eq_zero.mpr
    ext k l
    exact congrFun (congrFun h (Sum.inr k)) (Sum.inr l)
  · intro hz
    have hD := sub_eq_zero.mp hz
    let Y : Matrix (Fin r) (Fin r ⊕ Fin n) K := fun k =>
      Sum.elim (fun l => (1 : Matrix (Fin r) (Fin r) K) k l) (fun l => (A⁻¹ * B) k l)
    have hP : P = U * Y := by
      ext k l
      cases k with
      | inl a =>
        cases l with
        | inl b => exact congrFun (congrFun (Matrix.mul_one A).symm a) b
        | inr b => exact congrFun (congrFun
            (Matrix.mul_nonsing_inv_cancel_left A B (isUnit_iff_ne_zero.mpr hpiv)).symm a) b
      | inr a =>
        cases l with
        | inl b => exact congrFun (congrFun (Matrix.mul_one C).symm a) b
        | inr b => exact congrFun (congrFun hD a) b
    change P.rank ≤ r
    rw [hP]
    exact (Matrix.rank_mul_le_left U Y).trans (by simpa only [Fintype.card_fin] using U.rank_le_card_width)

#print axioms reconstructRectangularAtPivot
#print axioms rectangularRankIffSchurZero

end CriticalEmbedding.Coefficients.Continuation
