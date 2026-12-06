import CriticalEmbedding.ThirdBatch04.GramRegularity.Algebra
import CriticalEmbedding.ThirdBatch04.GramRegularity.Dimension
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! Independent frames for the homogeneous Gram equation on a nondegenerate
quotient. The transpose and the differential are bilinear over the same
scalar field, including for complex samples. -/

namespace CriticalEmbedding.ThirdBatch04.GramRegularity

open scoped Matrix.Norms.Elementwise

private noncomputable def framePairing {K : Type*} [RCLike K] {c r : ℕ}
    (D : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin c) (Fin r) K →L[K] Matrix (Fin c) (Fin r) K →L[K] Matrix (Fin c) (Fin c) K := by
  let B := LinearMap.mk₂ K (fun X Z : Matrix (Fin c) (Fin r) K => X * D * Z.transpose)
    (by intro X X' Z; simp only [Matrix.add_mul])
    (by intro t X Z; simp only [Matrix.smul_mul])
    (by intro X Z Z'; simp only [Matrix.transpose_add, Matrix.mul_add])
    (by intro t X Z; simp only [Matrix.transpose_smul, Matrix.mul_smul])
  exact LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

private theorem frameGram_fderiv_apply {K : Type*} [RCLike K] {c r : ℕ}
    (D : Matrix (Fin r) (Fin r) K) (Y Z : Matrix (Fin c) (Fin r) K) :
    fderiv K (fun W : Matrix (Fin c) (Fin r) K => W * D * W.transpose) Y Z =
      Z * D * Y.transpose + Y * D * Z.transpose := by
  let B := framePairing (c := c) D
  have h := B.hasFDerivAt_of_bilinear (hasFDerivAt_id Y) (hasFDerivAt_id Y)
  exact (DFunLike.congr_fun h.fderiv Z).trans (add_comm _ _)

/-- Full row rank of the paired frame supplies every symmetric normal, at any Gram level. -/
theorem gramFDeriv_range_of_fullRowRank {K : Type*} [RCLike K] {c r : ℕ}
    (Y : Matrix (Fin c) (Fin r) K) (D : Matrix (Fin r) (Fin r) K)
    (hD : D.IsSymm) (hfull : (Y * D).rank = c) :
    LinearMap.range (fderiv K (fun W : Matrix (Fin c) (Fin r) K =>
      W * D * W.transpose) Y).toLinearMap =
      selfAdjointMatricesSubmodule (1 : Matrix (Fin c) (Fin c) K) := by
  ext H
  rw [mem_selfAdjointMatricesSubmodule]
  change (∃ Z, fderiv K (fun W : Matrix (Fin c) (Fin r) K => W * D * W.transpose) Y Z = H) ↔
    H.transpose * 1 = 1 * H
  simp only [Matrix.mul_one, Matrix.one_mul]
  constructor
  · rintro ⟨Z, rfl⟩
    rw [frameGram_fderiv_apply]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hD.eq,
      ← Matrix.mul_assoc]
    exact add_comm _ _
  · intro hH
    have hs : Function.Surjective (Y * D).mulVec :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa only [Fintype.card_fin] using hfull)
    obtain ⟨R, hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
    let Z := (2 : K)⁻¹ • (H * R.transpose)
    refine ⟨Z, ?_⟩
    rw [frameGram_fderiv_apply]
    have hlift := CriticalEmbedding.Coefficients.Phase1Check.gramDifferential (Y * D) R H hR hH
    change Z * (Y * D).transpose + (Y * D) * Z.transpose = H at hlift
    simpa only [Matrix.transpose_mul, hD.eq, ← Matrix.mul_assoc] using hlift

/-- On the nondegenerate quotient an independent isotropic frame has at most
half the ambient dimension, and the homogeneous Gram normal has triangular rank. -/
theorem isotropicFrame_rank_and_normalRank {K : Type*} [RCLike K] {c r : ℕ}
    (Y : Matrix (Fin c) (Fin r) K) (D : Matrix (Fin r) (Fin r) K)
    (hD : D.IsSymm) (hdet : D.det ≠ 0) (hframe : Y.rank = c)
    (hzero : Y * D * Y.transpose = 0) :
    2 * c ≤ r ∧
      Module.finrank K (LinearMap.range (fderiv K
        (fun W : Matrix (Fin c) (Fin r) K => W * D * W.transpose)
        Y).toLinearMap) = c * (c + 1) / 2 := by
  have hfull : (Y * D).rank = c := (Matrix.rank_mul_eq_left_of_det_ne_zero D Y hdet).trans hframe
  constructor
  · rw [two_mul]
    simpa only [hfull, Matrix.rank_transpose, hframe, Fintype.card_fin] using
      Matrix.rank_add_rank_le_card_of_mul_eq_zero hzero
  · rw [gramFDeriv_range_of_fullRowRank Y D hD hfull, symmetricMatrix_finrank]

set_option pp.universes true in
#check @gramFDeriv_range_of_fullRowRank
set_option pp.universes true in
#check @isotropicFrame_rank_and_normalRank
#print axioms gramFDeriv_range_of_fullRowRank
#print axioms isotropicFrame_rank_and_normalRank

end CriticalEmbedding.ThirdBatch04.GramRegularity
