import CriticalEmbedding.ThirdBatch04.GramRegularity.Algebra
import CriticalEmbedding.ThirdBatch04.GramRegularity.Dimension
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! The real affine Gram differential on the sampled matrix. At a
nondegenerate level its image is the full space of symmetric matrices. -/

namespace CriticalEmbedding.ThirdBatch04.GramRegularity

open scoped Matrix.Norms.Elementwise

private noncomputable def mixedGram {a v : ℕ} (D : Matrix (Fin v) (Fin v) ℝ) :
    Matrix (Fin a) (Fin v) ℝ →L[ℝ] Matrix (Fin a) (Fin v) ℝ →L[ℝ] Matrix (Fin a) (Fin a) ℝ := by
  let B := LinearMap.mk₂ ℝ (fun X Z : Matrix (Fin a) (Fin v) ℝ => X * D * Z.transpose)
    (by intro X X' Z; simp only [Matrix.add_mul])
    (by intro c X Z; simp only [Matrix.smul_mul])
    (by intro X Z Z'; simp only [Matrix.transpose_add, Matrix.mul_add])
    (by intro c X Z; simp only [Matrix.transpose_smul, Matrix.mul_smul])
  exact LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

/-- Differentiate the diagonal of the continuous bilinear map `(X,Z) ↦ X D Zᵀ`. -/
theorem gramFDeriv_apply {a v : ℕ}
    (D : Matrix (Fin v) (Fin v) ℝ)
    (Y Z : Matrix (Fin a) (Fin v) ℝ) :
    fderiv ℝ (fun W : Matrix (Fin a) (Fin v) ℝ =>
      W * D * W.transpose) Y Z =
      Z * D * Y.transpose + Y * D * Z.transpose := by
  let B := mixedGram (a := a) D
  have h := B.hasFDerivAt_of_bilinear (hasFDerivAt_id Y) (hasFDerivAt_id Y)
  exact (DFunLike.congr_fun h.fderiv Z).trans (add_comm _ _)

/-- The affine Gram level supplies a lift of every symmetric tangent vector. -/
theorem gramFDeriv_range {a v : ℕ}
    (Y : Matrix (Fin a) (Fin v) ℝ) (D : Matrix (Fin v) (Fin v) ℝ)
    (G : Matrix (Fin a) (Fin a) ℝ)
    (hlevel : Y * D * Y.transpose = G) (hG : G.det ≠ 0)
    (hD : D.IsSymm) :
    LinearMap.range (fderiv ℝ (fun W : Matrix (Fin a) (Fin v) ℝ =>
      W * D * W.transpose) Y).toLinearMap =
      selfAdjointMatricesSubmodule (1 : Matrix (Fin a) (Fin a) ℝ) := by
  ext H
  rw [mem_selfAdjointMatricesSubmodule]
  change (∃ Z, fderiv ℝ (fun W : Matrix (Fin a) (Fin v) ℝ => W * D * W.transpose) Y Z = H) ↔
    H.transpose * 1 = 1 * H
  simp only [Matrix.mul_one, Matrix.one_mul]
  constructor
  · rintro ⟨Z, rfl⟩
    rw [gramFDeriv_apply]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hD.eq,
      ← Matrix.mul_assoc]
    exact add_comm _ _
  · intro hH
    refine ⟨(2 : ℝ)⁻¹ • (H * (Y.transpose * G⁻¹).transpose), ?_⟩
    rw [gramFDeriv_apply]
    exact gramTangentLift Y D G hlevel hG hD H hH

/-- The normal rank on the same affine level is the triangular number. -/
theorem gramFDeriv_finrank {a v : ℕ}
    (Y : Matrix (Fin a) (Fin v) ℝ) (D : Matrix (Fin v) (Fin v) ℝ)
    (G : Matrix (Fin a) (Fin a) ℝ)
    (hlevel : Y * D * Y.transpose = G) (hG : G.det ≠ 0)
    (hD : D.IsSymm) :
    Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun W : Matrix (Fin a) (Fin v) ℝ =>
        W * D * W.transpose) Y).toLinearMap) = a * (a + 1) / 2 := by
  rw [gramFDeriv_range Y D G hlevel hG hD, symmetricMatrix_finrank]

#print axioms gramFDeriv_apply
#print axioms gramFDeriv_range
#print axioms gramFDeriv_finrank

end CriticalEmbedding.ThirdBatch04.GramRegularity
