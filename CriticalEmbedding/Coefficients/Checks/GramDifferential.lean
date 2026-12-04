import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NormNum

/-! Phase-one check for the affine symmetric Gram differential in lines 1038–1044. -/

namespace CriticalEmbedding.Coefficients.Phase1Check

theorem gramDifferential {K : Type*} [Field K] [CharZero K] {a v : ℕ}
    (C : Matrix (Fin a) (Fin v) K) (R : Matrix (Fin v) (Fin a) K)
    (H : Matrix (Fin a) (Fin a) K) (hCR : C * R = 1) (hH : H.transpose = H) :
    let Z := (2 : K)⁻¹ • (H * R.transpose)
    Z * C.transpose + C * Z.transpose = H := by
  let Z := (2 : K)⁻¹ • (H * R.transpose)
  change Z * C.transpose + C * Z.transpose = H
  have hleft : Z * C.transpose = (2 : K)⁻¹ • H := by
    dsimp only [Z]
    rw [Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, hCR,
      Matrix.transpose_one, Matrix.mul_one]
  have hright : C * Z.transpose = (2 : K)⁻¹ • H := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul, hH]
      using congrArg Matrix.transpose hleft
  have halves : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by norm_num
  rw [hleft, hright, ← add_smul, halves, one_smul]

#print axioms gramDifferential

end CriticalEmbedding.Coefficients.Phase1Check
