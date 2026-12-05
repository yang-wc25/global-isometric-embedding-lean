import CriticalEmbedding.NewBatch08.ForcingSupportedCutoffJets
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A moving one-dimensional stress chart contributes an actual derivative of the row reading. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Phase1 GlobalEmbedding.Paper
open CriticalEmbedding.Installation.NativeAccelerationJets

section Line

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

private abbrev dt : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ

private def lineReading (H : S ≃L[ℝ] StrongDual ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare ℝ)
    (q : S) (t : ℝ) : ℝ :=
  (projectedCovectorCoefficient H (.id ℝ S) j id (fun y : ℝ ↦ y • dt) 0 t -
    t • projectedCovectorCoefficient H (.id ℝ S) j id (fun _ ↦ dt) 0 t) q

example (j₀ : S ≃ₗ[ℝ] SymmetricSquare ℝ) (H : S ≃L[ℝ] StrongDual ℝ S)
    (hpos : ∀ v : S, v ≠ 0 → 0 < H v v) :
    let j := fun t : ℝ ↦ (LinearEquiv.smulOfNeZero ℝ S (Real.exp t) (Real.exp_ne_zero t)).trans j₀
    let q := j₀.symm (symmetricSquareProduct ℝ 1 1)
    HasDerivAt (fun t : ℝ ↦ lineReading H (j t) q t) 1 0 ∧
      HasDerivAt (fun t : ℝ ↦ lineReading H j₀ q t) 0 0 := by
  intro j q
  have he (j' : S ≃ₗ[ℝ] SymmetricSquare ℝ) (t : ℝ) :
      lineReading H j' q t = contractionKernelCovectorOperator j'.toLinearMap dt q := by
    have h := projectedCovectorCoefficient_cutoff_of_forcing_support H (.id ℝ S) j'
      (id : ℝ → ℝ) (fun _ ↦ dt) (fun _ ↦ 0) (id : ℝ → ℝ) t
      contDiffAt_id (differentiableAt_const _) differentiableAt_id
      (by simpa using (Function.injective_id : Function.Injective (@id ℝ))) (by simp)
    simp only [id_eq] at h
    have hR : metricRowRightInverse H (.id ℝ S) q = q :=
      metricRowRightInverse_rightInverse H hpos (.id ℝ S) Function.surjective_id q
    unfold lineReading
    rw [h]
    change (fderiv ℝ (id : ℝ → ℝ) t) (contractionKernelCovectorOperator j'.toLinearMap dt
      (metricRowRightInverse H (.id ℝ S) q)) = _
    simp only [hR, fderiv_id, ContinuousLinearMap.id_apply]
  have hunit : contractionKernelCovectorOperator j₀.toLinearMap dt q = 1 := by
    rw [contractionKernelCovectorOperator_apply]
    change contractionKernelQuotientMap dt.toLinearMap
      (j₀ (j₀.symm (symmetricSquareProduct ℝ 1 1))) = 1
    rw [j₀.apply_symm_apply, contractionKernelQuotientMap_product]
    norm_num [dt]
  have hmov : (fun t : ℝ ↦ lineReading H (j t) q t) = Real.exp := by
    funext t
    have hJ : relativeStressChart j₀ (j t) q = Real.exp t • q := by
      change j₀.symm (j₀ (Real.exp t • q)) = _
      exact j₀.symm_apply_apply _
    rw [he, contractionKernelCovectorOperator_relativeStressChart j₀ (j t) dt,
      ContinuousLinearMap.comp_apply, hJ, map_smul, hunit, smul_eq_mul, mul_one]
  have hfix : (fun t : ℝ ↦ lineReading H j₀ q t) = fun _ : ℝ ↦ 1 :=
    funext fun t ↦ (he j₀ t).trans hunit
  rw [hmov, hfix]
  exact ⟨by simpa only [Real.exp_zero] using (Real.hasDerivAt_exp 0), hasDerivAt_const 0 1⟩

end Line

example {S E V W : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (H : E → S ≃L[ℝ] StrongDual ℝ S) (B : E → S →L[ℝ] W)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare E) (j : E → S ≃ₗ[ℝ] SymmetricSquare E)
    (P : E → V) (c : E → StrongDual ℝ E) (χ : E → ℝ)
    (r : {t : ℝ // 0 < t}) {O U : Set E} (hO : IsOpen O) (hU : U ⊆ O)
    (hP : ∀ y ∈ O, ContDiffAt ℝ 2 P y) (hinj : ∀ y ∈ O, Function.Injective (fderiv ℝ P y))
    (hc₁ : ∀ y ∈ O, DifferentiableAt ℝ c y) (x : E) (hx : x ∈ U)
    {AR AJ Ac Aχ : ℝ}
    (hR : JetBudget 0 r O U (fun y ↦ metricRowRightInverse (H y) (B y)) AR)
    (hJ : JetBudget 0 r O U (fun y ↦ relativeStressChart j₀ (j y)) AJ)
    (hc : JetBudget 0 r O U c Ac) (hχ : JetBudget 1 r O U χ Aχ) :
    ‖projectedCovectorCoefficient (H x) (B x) (j x) P (fun y ↦ χ y • c y) 0 x -
      χ x • projectedCovectorCoefficient (H x) (B x) (j x) P c 0 x‖ ≤
      ‖contractionKernelCovectorOperator j₀.toLinearMap‖ * AR * AJ * Ac * (Aχ / (r : ℝ)) := by
  have h := projectedCovectorCoefficient_cutoff_jetBudget_of_forcing_support
    H B j₀ j P c (fun _ ↦ 0) χ 0 r hO hU hP hinj hc₁ (by simp) hR hJ hc hχ
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using h.2.2 0 le_rfl x hx

#check @relativeStressChart
#check @contractionKernelCovectorOperator_relativeStressChart
#check @projectedCovectorCoefficient_cutoff_jetBudget_of_forcing_support
#print axioms relativeStressChart
#print axioms contractionKernelCovectorOperator_relativeStressChart
#print axioms projectedCovectorCoefficient_cutoff_jetBudget_of_forcing_support

end CriticalEmbedding.NewBatch08
