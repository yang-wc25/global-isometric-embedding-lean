module

public import CriticalEmbedding.NewBatch04.HardyModel

/-! The sphere relation on the normalized monomial coefficient space, used in TeX 1749. -/

@[expose] public section

noncomputable section

set_option maxHeartbeats 80000

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

theorem sum_shiftWeight_sq (hm : 0 < m) (α : HardyIndex m) :
    ∑ j, (shiftWeight j α) ^ 2 = 1 := by
  have hd : (0 : ℝ) < (degree α : ℝ) + m := by positivity
  have hs (j : Fin m) : (shiftWeight j α) ^ 2 =
      ((α j : ℝ) + 1) / ((degree α : ℝ) + m) :=
    Real.sq_sqrt (by positivity)
  simp_rw [hs]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hdeg : (∑ j, (α j : ℝ)) = (degree α : ℝ) := by simp [degree]
  rw [hdeg]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] using div_self hd.ne' 

/-- On any positive-dimensional sphere, the sum of the squared coordinate
multipliers is the identity, including the constant monomial. -/
theorem hardyShift_sum_adjoint_comp (hm : 0 < m) :
    (∑ j : Fin m, (hardyShift j).adjoint.comp (hardyShift j)) =
      ContinuousLinearMap.id ℂ (HardySpace m) := by
  apply lp.ext_continuousLinearMap (by norm_num)
  intro α
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    sum_apply, hardyShift_single, hardyShift_adjoint_single_raise, ContinuousLinearMap.id_apply]
  have h (j : Fin m) : (shiftWeight j α : ℂ) * ((shiftWeight j α : ℂ) * z) =
      (((shiftWeight j α) ^ 2 : ℝ) : ℂ) * z := by rw [Complex.ofReal_pow, sq, mul_assoc]
  simp_rw [h]
  change (∑ j : Fin m, (lp.lsingle (𝕜 := ℂ) (E := fun _ : HardyIndex m => ℂ) 2 α)
    ((((shiftWeight j α) ^ 2 : ℝ) : ℂ) * z)) = (lp.lsingle (𝕜 := ℂ) 2 α) z
  rw [← map_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, sum_shiftWeight_sq hm]
  simp

end CriticalEmbedding.NewBatch04
