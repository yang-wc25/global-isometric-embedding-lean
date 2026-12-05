import CriticalEmbedding.NewBatch09.Normal.BilinearEntries
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Norms of all ordered Euclidean entries of an actual bilinear form. -/

noncomputable section
open scoped BigOperators

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private local instance dualNorm (n : ℕ) : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance dualSpace (n : ℕ) : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance formNorm (n : ℕ) : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The squared Euclidean norm of the entries is the sum of the squared
operator norms of the rows of the original form. -/
theorem norm_bilinearEntries_sq (n : ℕ) (T : E n →L[ℝ] E n →L[ℝ] ℝ) :
    ‖bilinearEntries n T‖^2 = ∑ i : Fin n, ‖T (EuclideanSpace.single i 1)‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [bilinearEntries_apply, EuclideanSpace.basisFun_apply] using
    ((EuclideanSpace.basisFun (Fin n) ℝ).norm_dual (T (EuclideanSpace.single i 1))).symm

/-- Reading all ordered entries costs at most the square root of the dimension
in the original bilinear operator norm. -/
theorem norm_bilinearEntries_le (n : ℕ) (T : E n →L[ℝ] E n →L[ℝ] ℝ) :
    ‖bilinearEntries n T‖ ≤ Real.sqrt (n : ℝ) * ‖T‖ := by
  have hrow (i : Fin n) : ‖T (EuclideanSpace.single i 1)‖ ≤ ‖T‖ := by
    have hunit : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      simpa only [EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i
    simpa only [hunit, mul_one] using T.le_opNorm (EuclideanSpace.single i 1)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) T.opNorm_nonneg)).mp
  rw [norm_bilinearEntries_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    _ ≤ ∑ _i : Fin n, ‖T‖^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (T (EuclideanSpace.single i 1)).opNorm_nonneg (hrow i) 2
    _ = (n : ℝ) * ‖T‖^2 := by simp [nsmul_eq_mul]

end CriticalEmbedding.NewBatch09
