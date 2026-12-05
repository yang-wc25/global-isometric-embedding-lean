import CriticalEmbedding.Convergence.MetricHistory

/-! Restore the physical scale of the original covariant residual error
and its full chart jet budget. -/

noncomputable section
open Set Filter Bundle Manifold IsManifold
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.NewBatch09
open Convergence Convergence.Smoothing Installation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "Form" => ChartForm D
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

/-- The error in the original residual targets the physical forcing
`μ² • T`. Its price is obtained by scaling all full derivatives, including
at zero scale where the updated endpoint equals the original map. -/
theorem originalResidual_change_weightedJetBound_of_divided
    (a : OpenPartialHomeomorph M D) (g : MetricM) (μ : ℝ)
    (Fphys Nphys : M → Y) (T : Correction.Phase1.TensorSection (I := IM) (M := M))
    (S : Set D) (J : ℕ) (δ : {r : ℝ // 0 < r}) {L : ℝ}
    (hb : WeightedJetBound J δ S (fun z =>
      chartHistoryTensor g μ (Fphys + μ • Nphys) a z -
        chartHistoryTensor g μ Fphys a z - chartTensorField a T z) L) :
    WeightedJetBound J δ S
      (chartTensorField a (originalResidual g (Fphys + μ • Nphys) -
        originalResidual g Fphys - μ ^ 2 • T)) (μ ^ 2 * L) := by
  let A := chartTensorField a (originalResidual g (Fphys + μ • Nphys))
  let B := chartTensorField a (originalResidual g Fphys)
  let C := chartTensorField a T
  let divided := fun z => chartHistoryTensor g μ (Fphys + μ • Nphys) a z -
    chartHistoryTensor g μ Fphys a z - C z
  have hraw : chartTensorField a (originalResidual g (Fphys + μ • Nphys) -
      originalResidual g Fphys - μ ^ 2 • T) = μ ^ 2 • divided := by
    rw [chartTensorField_sub, chartTensorField_sub, chartTensorField_smul]
    change A - B - μ ^ 2 • C = μ ^ 2 • ((μ ^ 2)⁻¹ • A - (μ ^ 2)⁻¹ • B - C)
    rw [smul_sub, smul_sub, smul_smul, smul_smul]
    by_cases hμ : μ = 0
    · subst μ
      simp [A, B]
    · rw [mul_inv_cancel₀ (pow_ne_zero 2 hμ), one_smul, one_smul]
  rw [hraw]
  refine ⟨mul_nonneg (sq_nonneg μ) hb.1, ?_⟩
  intro j hj z hz
  by_cases hc : μ ^ 2 = 0
  · simp only [hc, zero_smul, zero_mul, iteratedFDeriv_zero, Pi.zero_apply, norm_zero,
      mul_zero, le_refl]
  · let e : Form ≃L[ℝ] Form := ContinuousLinearEquiv.smulLeft (Units.mk0 (μ ^ 2) hc)
    have hjet : iteratedFDeriv ℝ j (μ ^ 2 • divided) z =
        μ ^ 2 • iteratedFDeriv ℝ j divided z := by
      change iteratedFDeriv ℝ j (e ∘ divided) z = _
      rw [e.iteratedFDeriv_comp_left]
      ext m
      rfl
    rw [hjet, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg μ)]
    calc
      _ = μ ^ 2 * ((δ : ℝ) ^ j * ‖iteratedFDeriv ℝ j divided z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb.2 j hj z hz) (sq_nonneg μ)

end CriticalEmbedding.NewBatch09
