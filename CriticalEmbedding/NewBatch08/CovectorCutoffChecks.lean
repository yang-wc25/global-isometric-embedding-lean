import CriticalEmbedding.NewBatch08.ProjectedCovectorCutoff
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Pointwise checks of the cutoff before the projected normal solve. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Phase1 GlobalEmbedding.Paper

private abbrev TestPlane := EuclideanSpace ℝ (Fin 2)
private abbrev readX : StrongDual ℝ TestPlane := EuclideanSpace.proj 0
private abbrev readY : StrongDual ℝ TestPlane := EuclideanSpace.proj 1
private abbrev axisX : TestPlane := EuclideanSpace.single 0 1
private abbrev axisY : TestPlane := EuclideanSpace.single 1 1

-- At the origin χ=x is zero, but cutting the constant covector dy produces
-- the mixed stress dx⊙dy, whose value on the two coordinate axes is one half.
example {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare TestPlane) :
    tangentCovectorStrain j (id : TestPlane → TestPlane)
      (fun y ↦ readX y • readY) 0
      (j.symm (symmetricSquareProduct TestPlane axisX axisY)) = 1/2 := by
  have h := tangentCovectorStrain_cutoff j (id : TestPlane → TestPlane)
    (fun _ ↦ readY) (readX : TestPlane → ℝ) 0
    contDiffAt_id (differentiableAt_const _) readX.differentiableAt
    (by simpa using (Function.injective_id : Function.Injective (@id TestPlane)))
  have he : tangentCovectorStrain j (id : TestPlane → TestPlane)
      (fun y ↦ readX y • readY) 0 = mixedStressCovector j readX readY := by
    have hd : fderiv ℝ (readX : TestPlane → ℝ) 0 = readX := readX.fderiv
    rwa [hd, map_zero, zero_smul, zero_add] at h
  have hxx : readX axisX = 1 := by
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1
    simp
  have hyx : readY axisX = 0 := by
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0
    simp
  have hyy : readY axisY = 1 := by
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1
    simp
  rw [he, mixedStressCovector_apply, j.apply_symm_apply, contractionKernelCovectorEval_apply,
    contractionKernelQuotientMap_product readY.toLinearMap axisX axisY]
  change readX ((1/2 : ℝ) • (readY axisX • axisY + readY axisY • axisX)) = 1/2
  rw [hyx, hyy, zero_smul, one_smul, zero_add, map_smul, hxx]
  exact mul_one _

-- A zero cutoff kills the source field. Reconstructing with the original
-- forcing still returns its negative half through the actual row coefficient.
example {S E V W : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (H : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W)
    (j : S ≃ₗ[ℝ] SymmetricSquare E) (P : E → V) (c : E → StrongDual ℝ E)
    (T : StrongDual ℝ S) (x : E) (hP : ContDiffAt ℝ 2 P x)
    (hc : DifferentiableAt ℝ c x) (hinj : Function.Injective (fderiv ℝ P x)) :
    projectedCovectorCoefficient H B j P (fun _ ↦ 0) T x =
      metricRowCoefficient H B ((-(1/2 : ℝ)) • T) := by
  have h := projectedCovectorCoefficient_cutoff H B j P c T (fun _ ↦ 0) x
    hP hc (differentiableAt_const _) hinj
  simpa [mixedStressCovector, neg_div] using h

-- For B(x,y)=x and l(x,y)=y, the entire reconstructed coefficient is
-- zero. Its unmatched residual reads one on the second basis vector.
example :
    let H := (InnerProductSpace.toDual ℝ TestPlane).toContinuousLinearEquiv
    metricRowCoefficient H readX readY = 0 ∧
      (readY - (metricRowCoefficient H readX readY).comp readX) axisY = 1 := by
  intro H
  have hx : readX axisY = 0 := by
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0
    simp
  have hy : readY axisY = 1 := by
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1
    simp
  have hread (v : TestPlane) : readY v = H v axisY := by
    change v 1 = inner ℝ v (EuclideanSpace.single 1 1)
    simp [EuclideanSpace.inner_single_right]
  have hz (w : ℝ) : H (metricRowRightInverse H readX w) axisY = 0 := by
    change H (H.symm (metricRowTranspose readX ((metricRowGram H readX).inverse w))) axisY = 0
    rw [H.apply_symm_apply]
    change (metricRowGram H readX).inverse w (readX axisY) = 0
    rw [hx, map_zero]
  constructor
  · apply ContinuousLinearMap.ext
    intro w
    change readY (metricRowRightInverse H readX w) = 0
    exact (hread _).trans (hz w)
  · rw [metricRowCoefficient_residual_eq_kernelProjection H readX readY]
    change readY (metricKernelProjection H readX axisY) = 1
    rw [metricKernelProjection_of_mem H readX axisY hx, hy]

#check @tangentCovectorStrain_product
#check @tangentCovectorStrain_cutoff
#check @projectedCovectorCoefficient_cutoff
#check @metricRowCoefficient_comp_eq_sub_kernelProjection
#check @metricRowCoefficient_residual_eq_kernelProjection

#print axioms tangentCovectorStrain
#print axioms tangentCovectorStrain_product
#print axioms tangentCovectorStrain_cutoff
#print axioms projectedCovectorCoefficient
#print axioms projectedCovectorCoefficient_cutoff
#print axioms metricRowCoefficient_comp_eq_sub_kernelProjection
#print axioms metricRowCoefficient_residual_eq_kernelProjection

end CriticalEmbedding.NewBatch08
