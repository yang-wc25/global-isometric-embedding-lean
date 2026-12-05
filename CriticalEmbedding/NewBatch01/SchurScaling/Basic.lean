import Upgrade.RankQSchur

/-! Nonzero scalar covariance of the literal fixed-reference Schur residual. -/

noncomputable section

open GlobalEmbedding.Upgrade

namespace CriticalEmbedding.NewBatch01

/-- Scaling the nearby operator preserves the fixed pivot domain and scales its
Schur residual, including at singular pivots. -/
theorem rankQSchur_smul_and_pivot_iff
    {S W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (B₀ C : S →L[ℝ] W) {a : ℝ} (ha : a ≠ 0) :
    ((rankQBlockA B₀ (a • C)).IsInvertible ↔ (rankQBlockA B₀ C).IsInvertible) ∧
      rankQSchur B₀ (a • C) = a • rankQSchur B₀ C := by
  let u : B₀.range ≃L[ℝ] B₀.range := ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)
  have hu (x : B₀.range) : u x = a • x := rfl
  have hA : rankQBlockA B₀ (a • C) = u.toContinuousLinearMap.comp (rankQBlockA B₀ C) := by
    apply ContinuousLinearMap.ext
    intro y
    change B₀.range.orthogonalProjectionOnto (a • C (rankQRangeSection B₀ y)) =
      u (B₀.range.orthogonalProjectionOnto (C (rankQRangeSection B₀ y)))
    rw [map_smul, hu]
  have hN : rankQBlockN B₀ (a • C) = u.toContinuousLinearMap.comp (rankQBlockN B₀ C) := by
    apply ContinuousLinearMap.ext
    intro y
    change B₀.range.orthogonalProjectionOnto (a • C (y : S)) =
      u (B₀.range.orthogonalProjectionOnto (C (y : S)))
    rw [map_smul, hu]
  have hM : rankQBlockM B₀ (a • C) = a • rankQBlockM B₀ C := by
    simp only [rankQBlockM, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
  have hD : rankQBlockD B₀ (a • C) = a • rankQBlockD B₀ C := by
    simp only [rankQBlockD, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
  have hmid : (rankQBlockA B₀ (a • C)).inverse.comp (rankQBlockN B₀ (a • C)) =
      (rankQBlockA B₀ C).inverse.comp (rankQBlockN B₀ C) := by
    rw [hA, hN, ContinuousLinearMap.inverse_equiv_comp]
    apply ContinuousLinearMap.ext
    intro y
    change (rankQBlockA B₀ C).inverse (u.symm (u (rankQBlockN B₀ C y))) =
      (rankQBlockA B₀ C).inverse (rankQBlockN B₀ C y)
    rw [u.symm_apply_apply]
  constructor
  · rw [hA]
    exact ContinuousLinearMap.isInvertible_equiv_comp
  · simp only [rankQSchur, hD, hM, hmid, ContinuousLinearMap.smul_comp, smul_sub]

end CriticalEmbedding.NewBatch01
