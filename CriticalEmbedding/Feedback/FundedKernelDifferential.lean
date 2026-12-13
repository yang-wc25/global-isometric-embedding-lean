import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter CriticalEmbedding.Phase1
open scoped Topology ContDiff
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

variable {S W X : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A moving output isometry cancels from the projection on a whole
neighborhood. The derivative only charges the row in the measured coordinates.
The constant is chosen before the rows, the point and the isometries. -/
theorem exists_funded_kernel_differential_price
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (row test : X → S →L[ℝ] W) (O : Set X) (x : X),
      IsOpen O → x ∈ O → DifferentiableAt ℝ test x →
      (∀ y ∈ O, Surjective (row y) ∧ Surjective (test y) ∧
        ∃ U : W ≃ₗᵢ[ℝ] W, ∀ v, row y v = U (test y v)) →
      ‖metricRowRightInverse met (row x)‖ ≤ B →
      ‖fderiv ℝ (fun y ↦ metricKernelProjection met (row y)) x‖ ≤ D * ‖fderiv ℝ test x‖ := by
  obtain ⟨D,hD,price⟩ := exists_metricKernelProjection_derivative_price_of_rightInverse
    (W:=W) met positive B 1
  refine ⟨D,hD,?_⟩
  intro row test O x opened hx diff whole paid
  let proj := (metricKernelProjection met : (S →L[ℝ] W) → (S →L[ℝ] S))
  have same : (fun y ↦ metricKernelProjection met (row y)) =ᶠ[𝓝 x] proj ∘ test := by
    filter_upwards [opened.mem_nhds hx] with y hy
    obtain ⟨onto,ontoTest,U,rotate⟩ := whole y hy
    apply ContinuousLinearMap.ext
    intro v
    exact (metricKernelProjection_change met met positive positive (test y) (row y)
      ontoTest onto (ContinuousLinearEquiv.refl ℝ S) U.toContinuousLinearEquiv
      (fun _ _ ↦ rfl) rotate v).symm
  obtain ⟨onto,_,U,rotate⟩ := whole x hx
  let R := metricRowRightInverse met (row x)
  let T := R.comp U.toContinuousLinearEquiv.toContinuousLinearMap
  have right : (test x).comp T = ContinuousLinearMap.id ℝ W := by
    apply ContinuousLinearMap.ext
    intro v
    apply U.injective
    change U (test x (R (U v))) = U v
    rw [← rotate]
    exact metricRowRightInverse_rightInverse met positive (row x) onto (U v)
  have small : ‖T‖ ≤ B := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans paid)
    intro v
    change ‖R (U v)‖ ≤ B * ‖v‖
    exact (R.le_opNorm (U v)).trans (by rw [U.norm_map]; exact mul_le_mul_of_nonneg_right paid (norm_nonneg _))
  obtain ⟨smooth,jet⟩ := price (test x) T right small
  have outer : ‖fderiv ℝ proj (test x)‖ ≤ D := by
    simpa only [proj,norm_iteratedFDeriv_one] using jet 1 le_rfl
  rw [same.fderiv_eq, fderiv_comp x (smooth.differentiableAt (by simp)) diff]
  exact ((fderiv ℝ proj (test x)).opNorm_comp_le (fderiv ℝ test x)).trans
    (mul_le_mul_of_nonneg_right outer (norm_nonneg _))

#print axioms exists_funded_kernel_differential_price
/-- A change of output basis contributes no derivative on a true kernel
input. The nominal first-jet fee therefore also pays this part of the raw row. -/
theorem funded_kernel_row_differential_price
    {row test : X → S →L[ℝ] W} {x : X} {U : W ≃ₗᵢ[ℝ] W} {B : ℝ}
    (rotate : ∀ v, row x v = U (test x v))
    (jet : ∀ h v, v ∈ (test x).ker → fderiv ℝ row x h v = U (fderiv ℝ test x h v))
    (cost : ‖fderiv ℝ test x‖ ≤ B) :
    ∀ h v, v ∈ (row x).ker → ‖fderiv ℝ row x h v‖ ≤ B * ‖h‖ * ‖v‖ := by
  intro h v hv
  have member : v ∈ (test x).ker := by
    change test x v = 0
    apply U.injective
    rw [← rotate,map_zero]
    exact hv
  rw [jet h v member,U.norm_map]
  exact ((fderiv ℝ test x).le_opNorm₂ h v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right cost (norm_nonneg _)) (norm_nonneg _))

#print axioms funded_kernel_row_differential_price

end CriticalEmbedding.Convergence
end
