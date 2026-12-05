import CriticalEmbedding.NewBatch09.Transfer.FiniteMaterialCharts
import CriticalEmbedding.Endpoint.NativeSeriesEndpoint

/-! A bound for the physical divided residual on a fixed finite family of
material charts yields the pointwise fixed-chart input of the series endpoint.
The index of the chart reporting the estimate may depend on the operation. -/

noncomputable section
set_option autoImplicit false

open Filter Manifold Bundle
open scoped ContDiff

namespace CriticalEmbedding.NewBatch09

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]
local notation "IM" => 𝓘(ℝ, E n)

/-- At each physical point the same observer chart and the same constant
work for all pairs of basis vectors. The material tensor estimate is already
normalized by the amplitude of its own state. -/
theorem fixedChartResidualBounds_of_finite_material_normalized_bounds
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F : ℕ → M → E (criticalDim n)) (μ : ℝ) (h : ℕ → ℝ)
    (e : ι → OpenPartialHomeomorph M (E n)) (he : ∀ i, e i ∈ IsManifold.maximalAtlas IM ∞ M)
    (hmat : ∀ x : M, ∃ C : ℝ, ∀ᶠ j in atTop, ∃ i : ι, x ∈ (e i).source ∧
      ‖Convergence.Smoothing.chartTensorField (e i)
        (Convergence.physicalDividedResidual g F μ h j) (e i x)‖ ≤ C) :
    Endpoint.FixedChartResidualBounds g F μ h := by
  intro x
  obtain ⟨C, hC⟩ := hmat x
  refine ⟨chartAt (E n) x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source (E n) x, ?_⟩
  intro k l
  refine ⟨C * materialChartTensorPrice e x, ?_⟩
  filter_upwards [hC] with j hj
  obtain ⟨i, hi, hnorm⟩ := hj
  exact (chartBilinCoefficient_le_material e he (Convergence.physicalDividedResidual g F μ h j)
    x i hi k l).trans (mul_le_mul_of_nonneg_right hnorm (materialChartTensorPrice_nonneg e x))

end CriticalEmbedding.NewBatch09
