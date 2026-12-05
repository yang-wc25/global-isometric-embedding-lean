import CriticalEmbedding.NewBatch08.ProjectedCovectorCutoff

/-!
# Row-coefficient error when the forcing is supported in the cutoff plateau

At TeX 2722–2729 the final covector is cut using nested radii. The normal
coefficient is then reconstructed with the original forcing. The plateau
cancels its explicit forcing contribution in the cutoff commutator.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Phase1 GlobalEmbedding.Paper

variable {S E V W : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The original forcing lies in the plateau, so the difference of the two
actual row coefficients is the row inverse applied to the mixed reading. -/
theorem projectedCovectorCoefficient_cutoff_of_forcing_support
    (H : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W)
    (j : S ≃ₗ[ℝ] SymmetricSquare E) (P : E → V) (c : E → StrongDual ℝ E)
    (T : E → StrongDual ℝ S) (χ : E → ℝ) (x : E)
    (hP : ContDiffAt ℝ 2 P x) (hc : DifferentiableAt ℝ c x)
    (hχ : DifferentiableAt ℝ χ x) (hinj : Function.Injective (fderiv ℝ P x))
    (hplateau : ∀ y ∈ tsupport T, χ y = 1) :
    projectedCovectorCoefficient H B j P (fun y ↦ χ y • c y) (T x) x -
        χ x • projectedCovectorCoefficient H B j P c (T x) x =
      metricRowCoefficient H B (mixedStressCovector j (fderiv ℝ χ x) (c x)) := by
  have hz : ((χ x - 1) / 2) • T x = 0 := by
    by_cases h : T x = 0
    · rw [h, smul_zero]
    · rw [hplateau x (subset_tsupport T h), sub_self, zero_div, zero_smul]
  rw [projectedCovectorCoefficient_cutoff H B j P c (T x) χ x hP hc hχ hinj,
    hz, add_zero]

/-- The grade-zero price uses the norm of the same row inverse and chart
contraction that appear in the actual coefficient. -/
theorem norm_projectedCovectorCoefficient_cutoff_le_of_forcing_support
    (H : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W)
    (j : S ≃ₗ[ℝ] SymmetricSquare E) (P : E → V) (c : E → StrongDual ℝ E)
    (T : E → StrongDual ℝ S) (χ : E → ℝ) (x : E)
    (hP : ContDiffAt ℝ 2 P x) (hc : DifferentiableAt ℝ c x)
    (hχ : DifferentiableAt ℝ χ x) (hinj : Function.Injective (fderiv ℝ P x))
    (hplateau : ∀ y ∈ tsupport T, χ y = 1) :
    ‖projectedCovectorCoefficient H B j P (fun y ↦ χ y • c y) (T x) x -
        χ x • projectedCovectorCoefficient H B j P c (T x) x‖ ≤
      ‖metricRowRightInverse H B‖ * ‖contractionKernelCovectorOperator j.toLinearMap‖ *
        ‖fderiv ℝ χ x‖ * ‖c x‖ := by
  rw [projectedCovectorCoefficient_cutoff_of_forcing_support H B j P c T χ x
    hP hc hχ hinj hplateau]
  let R := metricRowRightInverse H B
  let K := contractionKernelCovectorOperator j.toLinearMap
  let ξ := fderiv ℝ χ x
  change ‖(ξ.comp (K (c x))).comp R‖ ≤ ‖R‖ * ‖K‖ * ‖ξ‖ * ‖c x‖
  calc
    ‖(ξ.comp (K (c x))).comp R‖ ≤ ‖ξ.comp (K (c x))‖ * ‖R‖ :=
      (ξ.comp (K (c x))).opNorm_comp_le R
    _ ≤ (‖ξ‖ * ‖K (c x)‖) * ‖R‖ :=
      mul_le_mul_of_nonneg_right (ξ.opNorm_comp_le (K (c x))) (norm_nonneg R)
    _ ≤ (‖ξ‖ * (‖K‖ * ‖c x‖)) * ‖R‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (K.le_opNorm (c x)) (norm_nonneg ξ)) (norm_nonneg R)
    _ = ‖R‖ * ‖K‖ * ‖ξ‖ * ‖c x‖ := by ring

#print axioms projectedCovectorCoefficient_cutoff_of_forcing_support
#print axioms norm_projectedCovectorCoefficient_cutoff_le_of_forcing_support

end CriticalEmbedding.NewBatch08
