import CriticalEmbedding.NewBatch09.Normal.BilinearEntryNorms

/-! Operator-norm bounds for the Euclidean reading of all ordered entries.
The inner-product form realizes the norm of the reading in every dimension. -/

noncomputable section
open scoped BigOperators

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

private local instance dualNorm (n : ℕ) : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance dualSpace (n : ℕ) : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance formNorm (n : ℕ) : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace (n : ℕ) : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance

/-- The Euclidean norm of the complete array controls the original
bilinear operator norm, with constant one. -/
theorem norm_le_bilinearEntries (n : ℕ) (T : E n →L[ℝ] E n →L[ℝ] ℝ) :
    ‖T‖ ≤ ‖bilinearEntries n T‖ := by
  apply T.opNorm_le_bound (norm_nonneg _)
  intro v
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  have hrepr : ∑ i, v i • e i = v := by
    simpa only [e, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  have hTv : T v = ∑ i, v i • T (e i) := by
    calc
      T v = T (∑ i, v i • e i) := congrArg T hrepr.symm
      _ = _ := by simp only [map_sum, map_smul]
  calc
    ‖T v‖ ≤ ∑ i, ‖v i‖ * ‖T (e i)‖ := by
      rw [hTv]
      simpa only [norm_smul] using norm_sum_le Finset.univ (fun i => v i • T (e i))
    _ ≤ ‖bilinearEntries n T‖ * ‖v‖ := by
      apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      calc
        _ ≤ (∑ i, ‖v i‖^2) * ∑ i, ‖T (e i)‖^2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖T (e i)‖)
        _ = (‖bilinearEntries n T‖ * ‖v‖)^2 := by
          rw [mul_pow, norm_bilinearEntries_sq, EuclideanSpace.norm_sq_eq v]
          exact mul_comm _ _

/-- The upper bound is attained on the real inner-product form. The same
row-square computation covers an empty ordered basis. -/
theorem norm_bilinearEntries (n : ℕ) : ‖bilinearEntries n‖ = Real.sqrt (n : ℝ) := by
  apply le_antisymm ((bilinearEntries n).opNorm_le_bound (Real.sqrt_nonneg _) (norm_bilinearEntries_le n))
  let T : E n →L[ℝ] E n →L[ℝ] ℝ := innerSL ℝ
  have hrow (i : Fin n) : ‖T (EuclideanSpace.single i 1)‖ = 1 := by
    rw [show T = innerSL ℝ (E := E n) from rfl, innerSL_apply_norm,
      EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hsq : ‖bilinearEntries n T‖^2 = (n : ℝ) := by
    rw [norm_bilinearEntries_sq]
    simp [hrow]
  have hattain : ‖bilinearEntries n T‖ = Real.sqrt (n : ℝ) :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hsq.trans (Real.sq_sqrt (Nat.cast_nonneg n)).symm)
  rw [← hattain]
  exact ((bilinearEntries n).le_opNorm T).trans
    (mul_le_of_le_one_right (bilinearEntries n).opNorm_nonneg (show ‖T‖ ≤ 1 from norm_innerSL_le ℝ))

end CriticalEmbedding.NewBatch09
