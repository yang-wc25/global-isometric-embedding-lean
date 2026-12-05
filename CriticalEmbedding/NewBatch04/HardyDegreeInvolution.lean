module

public import CriticalEmbedding.NewBatch04.HardyModel

/-! The degree sign on the normalized Hardy coefficients. -/

@[expose] public section
noncomputable section

namespace CriticalEmbedding.NewBatch04

/-- Multiplication by the sign of the total holomorphic degree. -/
def hardyDegreeInvolution (m : ℕ) : HardySpace m →L[ℂ] HardySpace m :=
  weightedDiagonal (fun a : HardyIndex m => (-1 : ℂ) ^ degree a) 1 zero_le_one (fun a => by simp)

theorem hardyDegreeInvolution_apply {m : ℕ} (x : HardySpace m) (a : HardyIndex m) :
    hardyDegreeInvolution m x a = (-1 : ℂ) ^ degree a * x a :=
  weightedDiagonal_apply _ _ _ _ _ _

theorem hardyDegreeInvolution_single {m : ℕ} (a : HardyIndex m) (z : ℂ) :
    hardyDegreeInvolution m (lp.single 2 a z) = lp.single 2 a ((-1 : ℂ) ^ degree a * z) :=
  weightedDiagonal_single _ _ _ _ _ _

theorem hardyDegreeInvolution_norm_le (m : ℕ) : ‖hardyDegreeInvolution m‖ ≤ 1 :=
  weightedDiagonal_norm_le _ _ _ _

theorem hardyDegreeInvolution_adjoint (m : ℕ) :
    (hardyDegreeInvolution m).adjoint = hardyDegreeInvolution m := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext a
  have h := (hardyDegreeInvolution m).adjoint_inner_right (lp.single 2 a (1 : ℂ)) x
  rw [hardyDegreeInvolution_single] at h
  simpa [hardyDegreeInvolution_apply, lp.inner_single_left, RCLike.inner_apply', mul_comm] using h

theorem hardyDegreeInvolution_square (m : ℕ) :
    (hardyDegreeInvolution m).comp (hardyDegreeInvolution m) = ContinuousLinearMap.id ℂ (HardySpace m) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext a
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    hardyDegreeInvolution_apply, hardyDegreeInvolution_apply]
  rcases neg_one_pow_eq_or ℂ (degree a) with h | h <;> simp [h]

theorem hardyDegreeInvolution_shift {m : ℕ} (j : Fin m) :
    (hardyDegreeInvolution m).comp (hardyShift j) = -((hardyShift j).comp (hardyDegreeInvolution m)) := by
  apply lp.ext_continuousLinearMap (by norm_num)
  intro a
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, neg_apply,
    hardyDegreeInvolution_single, hardyShift_single, degree_raise, pow_succ, ← lp.single_neg]
  congr 1
  ring

end CriticalEmbedding.NewBatch04
