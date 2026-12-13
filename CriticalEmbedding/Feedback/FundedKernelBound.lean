import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

noncomputable section
namespace CriticalEmbedding.Convergence
open scoped InnerProductSpace

section FundedKernelBound
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Orthogonal projection onto the raised transpose range gives a
representative of the same constraint with a controlled norm. -/
theorem funded_transpose_representative (a : Y →L[ℝ] StrongDual ℝ X)
    {K : ℝ} (hK : 0 ≤ K) (lower : ∀ u, ‖u‖ ≤ K * ‖a.flip u‖) (v : Y) :
    ∃ p : Y, a (v-p) = 0 ∧ ‖p‖ ≤ K * ‖a v‖ := by
  let T : X →L[ℝ] Y :=
    (InnerProductSpace.toDual ℝ Y).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp a.flip
  have dual (u : X) (w : Y) : inner ℝ (T u) w = a w u := by
    change inner ℝ ((InnerProductSpace.toDual ℝ Y).symm (a.flip u)) w = (a.flip u) w
    exact InnerProductSpace.toDual_symm_apply
  let p := T.range.starProjection v
  have mem : p ∈ T.range := Submodule.starProjection_apply_mem _ _
  refine ⟨p,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro u
    change a (v-p) u = 0
    rw [← dual,real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero v (T u) (show T u ∈ T.range from ⟨u,rfl⟩)
  by_cases zero : ‖p‖ = 0
  · rw [zero]
    exact mul_nonneg hK (norm_nonneg _)
  have orth : inner ℝ (v-p) p = 0 :=
    Submodule.starProjection_inner_eq_zero v p mem
  rw [inner_sub_left,sub_eq_zero,real_inner_self_eq_norm_sq] at orth
  obtain ⟨u,hu⟩ := mem
  change T u = p at hu
  have normT : ‖a.flip u‖ = ‖p‖ := by
    rw [← hu]
    change _ = ‖(InnerProductSpace.toDual ℝ Y).symm (a.flip u)‖
    rw [LinearIsometryEquiv.norm_map]
  have square : ‖p‖ ^ 2 = a v u := by
    calc
      _ = inner ℝ v p := orth.symm
      _ = inner ℝ p v := real_inner_comm _ _
      _ = a v u := by rw [← hu,dual]
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne' (norm_nonneg p) zero)
  calc
    ‖p‖ * ‖p‖ = a v u := (sq ‖p‖).symm.trans square
    _ ≤ ‖a v u‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ ‖a v‖ * ‖u‖ := (a v).le_opNorm u
    _ ≤ ‖a v‖ * (K * ‖p‖) := by
      rw [← normT]
      exact mul_le_mul_of_nonneg_left (lower u) (norm_nonneg _)
    _ = K * ‖a v‖ * ‖p‖ := by ring

/-- A kernel lower bound and the transpose lower bound give a joint
lower bound on the entire source. The constant is dimension-free. -/
theorem funded_joint_kernel_bound (a : Y →L[ℝ] StrongDual ℝ X) (b : Y →L[ℝ] Z)
    {K : ℝ} (hK : 0 ≤ K) (price : ‖b‖ ≤ K) (lower : ∀ u, ‖u‖ ≤ K * ‖a.flip u‖)
    (kernel : ∀ v, a v = 0 → ‖v‖ ≤ K * ‖b v‖) (v : Y) :
    ‖v‖ ≤ (1+K)^3 * (‖a v‖ + ‖b v‖) := by
  obtain ⟨p,zero,hp⟩ := funded_transpose_representative a hK lower v
  have small : ‖b p‖ ≤ K * (K * ‖a v‖) :=
    (b.le_opNorm p).trans (mul_le_mul price hp (norm_nonneg _) hK)
  have residual : ‖b (v-p)‖ ≤ ‖b v‖ + K * (K * ‖a v‖) := by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl small)
  have coeff : K + K^3 ≤ (1+K)^3 := by
    nlinarith only [hK,sq_nonneg K]
  have coeff' := (le_add_of_nonneg_right (pow_nonneg hK 3)).trans coeff
  calc
    ‖v‖ ≤ ‖v-p‖ + ‖p‖ := by simpa only [sub_add_cancel] using norm_add_le (v-p) p
    _ ≤ K * (‖b v‖ + K * (K * ‖a v‖)) + K * ‖a v‖ :=
      add_le_add ((kernel _ zero).trans (mul_le_mul_of_nonneg_left residual hK)) hp
    _ = (K + K^3) * ‖a v‖ + K * ‖b v‖ := by ring
    _ ≤ (1+K)^3 * (‖a v‖ + ‖b v‖) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right coeff (norm_nonneg _))
        (mul_le_mul_of_nonneg_right coeff' (norm_nonneg _))

#print axioms funded_transpose_representative
#print axioms funded_joint_kernel_bound

end FundedKernelBound
end CriticalEmbedding.Convergence
end
