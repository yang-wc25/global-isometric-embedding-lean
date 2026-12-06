module

public import CriticalEmbedding.Coefficients.Continuation.RectangularMinorCover
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Symmetric forms on the image of a moving register

At a fixed rank-sized minor of the actual register matrix, its selected columns
give coordinates on its image. This supplies the restriction map and a linear
section for the basic-image tests at manuscript lines 1322–1335.
-/

@[expose] public section

namespace CriticalEmbedding.ThirdBatch01

open Matrix

variable {K M N : Type*} [Field K] [Fintype M] [Fintype N]

/-- The ordinary transpose pullback on matrices, linear in the form. -/
def registerFormPullback (A : Matrix M N K) : Matrix M M K →ₗ[K] Matrix N N K :=
  (mulRightLinearMap N K A).comp (mulLeftLinearMap M K A.transpose)

/-- All restrictions and rank tests use the same selected columns of the register. -/
def RegisterRestrictionAt (A : Matrix M N K) {r : ℕ} (i : Fin r ↪ M) (j : Fin r ↪ N) : Prop :=
  let P := A.submatrix i j
  let C := A.submatrix id j
  let B := P⁻¹ * A.submatrix i id
  ∃ (L : Matrix (Fin r) M K) (R : Matrix N (Fin r) K),
    A = C * B ∧ L * C = 1 ∧ B * R = 1 ∧
    (∀ Q : Matrix M M K,
      registerFormPullback C Q = (registerFormPullback A Q).submatrix j j ∧
      (registerFormPullback A Q).rank = (registerFormPullback C Q).rank) ∧
    (∀ D : Matrix (Fin r) (Fin r) K, registerFormPullback C (registerFormPullback L D) = D) ∧
    (∀ D : Matrix (Fin r) (Fin r) K, D.IsSymm → (registerFormPullback L D).IsSymm) ∧
    (∀ k : ℕ, registerFormPullback C ''
        {Q : Matrix M M K | Q.IsSymm ∧ (registerFormPullback A Q).rank ≤ k} =
      {D : Matrix (Fin r) (Fin r) K | D.IsSymm ∧ D.rank ≤ k})

private theorem pullback_comp {T : Type*} [Fintype T] (U : Matrix M N K)
    (V : Matrix N T K) (Q : Matrix M M K) :
    registerFormPullback V (registerFormPullback U Q) = registerFormPullback (U * V) Q := by
  change V.transpose * (U.transpose * Q * U) * V = (U * V).transpose * Q * (U * V)
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

omit [Fintype N] in
private theorem pullback_symm (U : Matrix M N K) {Q : Matrix M M K} (hQ : Q.IsSymm) :
    (registerFormPullback U Q).IsSymm := by
  change (U.transpose * Q * U).transpose = U.transpose * Q * U
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQ.eq, Matrix.mul_assoc]

/-- A rank-sized nonsingular pivot gives the actual principal restriction, a linear
section on symmetric forms, and both directions of every rank-at-most test. -/
theorem registerRestrictionAtPivot (A : Matrix M N K) {r : ℕ} (i : Fin r ↪ M)
    (j : Fin r ↪ N) (hpiv : (A.submatrix i j).det ≠ 0) (hr : A.rank ≤ r) :
    RegisterRestrictionAt A i j := by
  classical
  let P := A.submatrix i j
  let C := A.submatrix id j
  let H := A.submatrix i id
  let B := P⁻¹ * H
  let S : Matrix (Fin r) M K := (1 : Matrix M M K).submatrix i (Equiv.refl M)
  let R : Matrix N (Fin r) K := (1 : Matrix N N K).submatrix (Equiv.refl N) j
  let L := P⁻¹ * S
  have hSC : S * C = P := Matrix.one_submatrix_mul i (Equiv.refl M) C
  have hHR : H * R = P := Matrix.mul_submatrix_one (Equiv.refl N) j H
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hpiv)
  have hLC : L * C = 1 := by
    change (P⁻¹ * S) * C = 1
    rw [Matrix.mul_assoc, hSC, hPinv]
  have hBR : B * R = 1 := by
    change (P⁻¹ * H) * R = 1
    rw [Matrix.mul_assoc, hHR, hPinv]
  have hfact : A = C * B :=
    Coefficients.Continuation.reconstructRectangularAtPivot A i j hpiv hr
  have hprincipal (Q : Matrix M M K) :
      registerFormPullback C Q = (registerFormPullback A Q).submatrix j j := rfl
  have hrank (Q : Matrix M M K) :
      (registerFormPullback A Q).rank = (registerFormPullback C Q).rank := by
    apply Nat.le_antisymm
    · calc
        (registerFormPullback A Q).rank =
            (registerFormPullback (C * B) Q).rank :=
          congrArg (fun U : Matrix M N K => (registerFormPullback U Q).rank) hfact
        _ = (B.transpose * (registerFormPullback C Q) * B).rank :=
          congrArg Matrix.rank (pullback_comp C B Q).symm
        _ ≤ (B.transpose * (registerFormPullback C Q)).rank := Matrix.rank_mul_le_left _ _
        _ ≤ (registerFormPullback C Q).rank := Matrix.rank_mul_le_right _ _
    · rw [hprincipal]
      exact (registerFormPullback A Q).rank_submatrix_le j j
  have hsection (D : Matrix (Fin r) (Fin r) K) :
      registerFormPullback C (registerFormPullback L D) = D := by
    rw [pullback_comp, hLC]
    change (1 : Matrix (Fin r) (Fin r) K).transpose * D * 1 = D
    simp
  refine ⟨L, R, hfact, hLC, hBR, fun Q => ⟨hprincipal Q, hrank Q⟩, hsection,
    fun _ hD => pullback_symm L hD, ?_⟩
  intro k
  apply Set.Subset.antisymm
  · rintro D ⟨Q, hQ, rfl⟩
    exact ⟨pullback_symm C hQ.1, (hrank Q).ge.trans hQ.2⟩
  · intro D hD
    refine ⟨registerFormPullback L D, ⟨pullback_symm L hD.1, ?_⟩, hsection D⟩
    rw [hrank, hsection]
    exact hD.2

/-- Every rectangular register admits such a pivot, including a rank-zero register. -/
theorem existsRegisterRestriction (A : Matrix M N K) :
    ∃ (i : Fin A.rank ↪ M) (j : Fin A.rank ↪ N),
      (A.submatrix i j).det ≠ 0 ∧ RegisterRestrictionAt A i j := by
  obtain ⟨i, j, hpiv⟩ := Coefficients.Continuation.existsInvertibleRectangularPivot A
  exact ⟨i, j, hpiv, registerRestrictionAtPivot A i j hpiv le_rfl⟩

end CriticalEmbedding.ThirdBatch01
