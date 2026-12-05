import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Complex.Basic

/-! Symmetric interpolation of the two phase rows on a fixed right-frame
pivot (manuscript line 1956). All operations use the same position and
covector matrices as the compatibility condition. -/

namespace CriticalEmbedding.SignedPencils.P04

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Correction to a symmetric graph for a prescribed residual `D`. -/
def symmetricCorrection (X D : Matrix ι κ ℂ) (V : Matrix κ ι ℂ) : Matrix ι ι ℂ :=
  D * V + (D * V).transpose - V.transpose * (X.transpose * D) * V

theorem symmetricCorrection_transpose (X D : Matrix ι κ ℂ) (V : Matrix κ ι ℂ)
    (h : D.transpose * X = X.transpose * D) :
    (symmetricCorrection X D V).transpose = symmetricCorrection X D V := by
  simp only [symmetricCorrection, transpose_sub, transpose_add, transpose_mul,
    transpose_transpose, h, Matrix.mul_assoc]
  abel

theorem symmetricCorrection_mul (X D : Matrix ι κ ℂ) (V : Matrix κ ι ℂ)
    (h : D.transpose * X = X.transpose * D) (hV : V * X = 1) :
    symmetricCorrection X D V * X = D := by
  simp only [symmetricCorrection, Matrix.sub_mul, Matrix.add_mul, transpose_mul, Matrix.mul_assoc,
    hV, Matrix.mul_one, h, add_sub_cancel_right]

/-- The corrected graph equals the given graph at a zero residual. -/
@[simp] theorem symmetricCorrection_zero (X : Matrix ι κ ℂ) (V : Matrix κ ι ℂ) :
    symmetricCorrection X 0 V = 0 := by simp [symmetricCorrection]

/-- Symmetry of the actual `FᵗX` transfers to the residual for any symmetric
base graph. -/
theorem phase_residual_compatible (H : Matrix ι ι ℂ) (X F : Matrix ι κ ℂ)
    (hH : H.transpose = H) (hF : F.transpose * X = X.transpose * F) :
    (F - H*X).transpose * X = X.transpose * (F - H*X) := by
  simp only [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, hH, hF, Matrix.mul_assoc]

/-- The interpolation is constructed from the base graph and actual data;
it equals the base graph whenever the latter already solves the equations. -/
theorem corrected_graph_interpolates (H : Matrix ι ι ℂ) (X F : Matrix ι κ ℂ)
    (V : Matrix κ ι ℂ) (hH : H.transpose = H) (hF : F.transpose * X = X.transpose * F)
    (hV : V * X = 1) :
    let G := H + symmetricCorrection X (F-H*X) V
    G.transpose = G ∧ G * X = F ∧ (H*X = F → G = H) := by
  let D := F-H*X
  have h := phase_residual_compatible H X F hH hF
  refine ⟨?_, ?_, ?_⟩
  · rw [transpose_add, hH, symmetricCorrection_transpose _ _ _ h]
  · rw [Matrix.add_mul, symmetricCorrection_mul _ _ _ h hV]
    abel
  · intro hroot
    rw [hroot, sub_self, symmetricCorrection_zero, add_zero]

/-- A fixed left inverse at one mark supplies an explicit nearby right-frame
pivot by inversion of its square overlap matrix. -/
theorem leftInverse_on_pivot (X : Matrix ι κ ℂ) (V₀ : Matrix κ ι ℂ)
    (h : IsUnit (V₀*X).det) :
    ((V₀*X)⁻¹*V₀)*X = 1 := by
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h]

#print axioms corrected_graph_interpolates
#print axioms leftInverse_on_pivot

end CriticalEmbedding.SignedPencils.P04
