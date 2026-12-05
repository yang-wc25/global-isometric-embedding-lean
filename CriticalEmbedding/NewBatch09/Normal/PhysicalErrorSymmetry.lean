import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates

/-! Fiberwise symmetry of the chart-source forcing and the two genuine
covariant residual errors of the same physical update. -/

noncomputable section
open Set Bundle Manifold
open scoped Classical ContDiff
namespace CriticalEmbedding.NewBatch09
open Convergence.Smoothing Installation Correction.Phase1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "Form" => ChartForm D
local notation "SectionM" => TensorSection (I := IM) (M := M)
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

/-- Symmetry on the true chart target transfers to the physical forcing,
its normalized error and its original-scale error at every base point. -/
theorem chartSourceTensor_physicalErrors_isSymmetric
    (a : OpenPartialHomeomorph M D) (W : D → Form)
    (hW : ∀ z ∈ a.target, (W z).toLinearMap₁₂.IsSymm)
    (g : MetricM) (μ : ℝ) (F Nphys : M → Y) :
    let T : (x : M) → TangentForm D x := fun x =>
      if x ∈ a.source then maximalTensorReconstruct a W x else 0
    let Tlin : SectionM := fun x => (T x).toLinearMap₁₂
    let Rchange := originalResidual g (F + μ • Nphys) - originalResidual g F
    let Err := (μ ^ 2)⁻¹ • Rchange - Tlin
    let Raw := Rchange - μ ^ 2 • Tlin
    IsSymmetricSection Tlin ∧ IsSymmetricSection Err ∧ IsSymmetricSection Raw := by
  intro T Tlin Rchange Err Raw
  have hT : IsSymmetricSection Tlin := by
    intro x
    change LinearMap.BilinForm.IsSymm (T x).toLinearMap₁₂
    by_cases hx : x ∈ a.source
    · rw [show T x = maximalTensorReconstruct a W x from ite_eq_left hx]
      refine ⟨fun v w => ?_⟩
      exact (hW (a x) (a.map_source hx)).eq (forwardChartFrame a x v) (forwardChartFrame a x w)
    · rw [show T x = 0 from ite_eq_right hx]
      exact LinearMap.BilinForm.isSymm_zero
  have hR (P : M → Y) (x : M) : (originalResidual g P x).IsSymm :=
    (show LinearMap.BilinForm.IsSymm (g.inner x).toLinearMap₁₂ from ⟨g.symm x⟩).sub
      (GlobalEmbedding.Paper.inducedMetric_isPosSemidef (I := IM) P x).isSymm
  have hchange (x : M) : (Rchange x).IsSymm :=
    (hR (F + μ • Nphys) x).sub (hR F x)
  exact ⟨hT, fun x => (LinearMap.BilinForm.IsSymm.smul ((μ ^ 2)⁻¹) (hchange x)).sub (hT x),
    fun x => (hchange x).sub (LinearMap.BilinForm.IsSymm.smul (μ ^ 2) (hT x))⟩

end CriticalEmbedding.NewBatch09
