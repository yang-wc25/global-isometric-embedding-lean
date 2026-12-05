import CriticalEmbedding.Convergence.MetricHistory

/-! Locality of the full prescribed residual on physical maps and in any observing chart. -/

noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09

open Installation Convergence Convergence.Smoothing
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

/-- Equality on a neighborhood gives the same prescribed residual bilinear form in each
physical tangent fiber on a neighborhood. -/
theorem originalResidual_eventuallyEq_of_physical_germ
    (g : MetricM) (F₁ F₂ : M → Y) {x : M} (hF : F₁ =ᶠ[𝓝 x] F₂) :
    ∀ᶠ y in 𝓝 x, originalResidual g F₁ y = originalResidual g F₂ y := by
  filter_upwards [hF.eventuallyEq_nhds] with y hy
  have hD : mvfderiv IM F₁ y = mvfderiv IM F₂ y := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L : TangentSpace IM y →L[ℝ] TangentSpace 𝓘(ℝ,Y) (F₁ y) =>
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F₁ y)) (L v))
      (hy.mfderiv_eq (I := IM) (I' := 𝓘(ℝ,Y)))
  ext v w
  change g.inner y v w - inner ℝ (mvfderiv IM F₁ y v) (mvfderiv IM F₁ y w) =
    g.inner y v w - inner ℝ (mvfderiv IM F₂ y v) (mvfderiv IM F₂ y w)
  rw [hD]

/-- Reading the same physical residual in both actual inverse-chart slots preserves
its germ at every point of the chart target. -/
theorem chartHistoryTensor_eventuallyEq_of_physical_germ
    (g : MetricM) (μ : ℝ) (F₁ F₂ : M → Y) (a : OpenPartialHomeomorph M D)
    {z : D} (hz : z ∈ a.target) (hF : F₁ =ᶠ[𝓝 (a.symm z)] F₂) :
    chartHistoryTensor g μ F₁ a =ᶠ[𝓝 z] chartHistoryTensor g μ F₂ a := by
  have hraw := originalResidual_eventuallyEq_of_physical_germ g F₁ F₂ hF
  have hread : ∀ᶠ t in 𝓝 z,
      originalResidual g F₁ (a.symm t) = originalResidual g F₂ (a.symm t) :=
    (a.continuousAt_symm hz).eventually hraw
  filter_upwards [hread] with t ht
  ext v w
  exact congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace IM (a.symm t)) =>
    (μ^2)⁻¹ * B (inverseChartTangent a t v) (inverseChartTangent a t w)) ht

end CriticalEmbedding.NewBatch09
