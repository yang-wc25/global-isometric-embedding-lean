import CriticalEmbedding.Coefficients.Checks.GramDifferential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! Algebra of the nondegenerate affine Gram level, manuscript lines 1038–1047. -/

namespace CriticalEmbedding.ThirdBatch04.GramRegularity

/-- The given affine equation constructs a right inverse to the row matrix `Y * D`. -/
theorem gramRightInverse {K : Type*} [Field K] [CharZero K] {a v : ℕ}
    (Y : Matrix (Fin a) (Fin v) K) (D : Matrix (Fin v) (Fin v) K)
    (G : Matrix (Fin a) (Fin a) K)
    (hlevel : Y * D * Y.transpose = G) (hG : G.det ≠ 0) :
    (Y * D) * (Y.transpose * G⁻¹) = 1 := by
  rw [← Matrix.mul_assoc, hlevel, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG)]

/-- Every symmetric output variation is attained by the explicit lift at the same point. -/
theorem gramTangentLift {K : Type*} [Field K] [CharZero K] {a v : ℕ}
    (Y : Matrix (Fin a) (Fin v) K) (D : Matrix (Fin v) (Fin v) K)
    (G : Matrix (Fin a) (Fin a) K)
    (hlevel : Y * D * Y.transpose = G) (hG : G.det ≠ 0)
    (hD : D.IsSymm) (H : Matrix (Fin a) (Fin a) K) (hH : H.IsSymm) :
    let Z := (2 : K)⁻¹ • (H * (Y.transpose * G⁻¹).transpose)
    Z * D * Y.transpose + Y * D * Z.transpose = H := by
  let Z := (2 : K)⁻¹ • (H * (Y.transpose * G⁻¹).transpose)
  change Z * D * Y.transpose + Y * D * Z.transpose = H
  have hlift : Z * (Y * D).transpose + Y * D * Z.transpose = H :=
    CriticalEmbedding.Coefficients.Phase1Check.gramDifferential (Y * D)
      (Y.transpose * G⁻¹) H (gramRightInverse Y D G hlevel hG) hH.eq
  rwa [Matrix.transpose_mul, hD.eq, ← Matrix.mul_assoc Z D Y.transpose] at hlift

/-- A nonsingular level of size `a` can occur only when the middle matrix has rank at least `a`. -/
theorem gramRankObstruction {K : Type*} [Field K] [CharZero K] {a v : ℕ}
    (Y : Matrix (Fin a) (Fin v) K) (D : Matrix (Fin v) (Fin v) K)
    (G : Matrix (Fin a) (Fin a) K)
    (hlevel : Y * D * Y.transpose = G) (hG : G.det ≠ 0) :
    a ≤ D.rank := by
  calc
    a = G.rank := by simpa using (Matrix.rank_of_det_ne_zero hG).symm
    _ = (Y * D * Y.transpose).rank := congrArg Matrix.rank hlevel.symm
    _ ≤ (Y * D).rank := Matrix.rank_mul_le_left _ _
    _ ≤ D.rank := Matrix.rank_mul_le_right _ _

end CriticalEmbedding.ThirdBatch04.GramRegularity
