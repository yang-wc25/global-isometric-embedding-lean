import CriticalEmbedding.Convergence.MetricHistory

/-! Coordinates of the physical correction error and locality of a tangent tensor. -/

noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology
namespace CriticalEmbedding.NewBatch09
open Installation Convergence Convergence.Smoothing Correction.Phase1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "SectionM" => TensorSection (I := IM) (M := M)
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

/-- Read the normalized difference of the two actual residuals, then subtract
the physical forcing in its original scale in both chart tangent slots. -/
theorem chartTensorField_normalizedOriginalMetricChange [IsManifold IM ∞ M]
    (g : MetricM) (μ : ℝ) (F N : M → Y) (T : SectionM) (a : OpenPartialHomeomorph M D) :
    chartTensorField a
        ((μ ^ 2)⁻¹ • (originalResidual g (F + μ • N) - originalResidual g F) - T) =
      fun z => chartHistoryTensor g μ (F + μ • N) a z - chartHistoryTensor g μ F a z -
        chartTensorField a T z := by
  calc
    _ = ((μ ^ 2)⁻¹ • chartTensorField a (originalResidual g (F + μ • N)) -
        (μ ^ 2)⁻¹ • chartTensorField a (originalResidual g F)) - chartTensorField a T := by
      rw [chartTensorField_sub, chartTensorField_smul, chartTensorField_sub]
      funext z
      ext v w
      exact congrArg (fun t : ℝ => t - chartTensorField a T z v w)
        (mul_sub ((μ ^ 2)⁻¹) (chartTensorField a (originalResidual g (F + μ • N)) z v w)
          (chartTensorField a (originalResidual g F) z v w))
    _ = _ := rfl

/-- An arbitrary fiberwise bilinear form has zero coordinate germ at any true
observation point outside its closed physical nonzero carrier. -/
theorem chartTensorField_eventuallyEq_zero_off_carrier
    (T : SectionM) (d : OpenPartialHomeomorph M D) {z : D} (hz : z ∈ d.target)
    (hout : d.symm z ∉ closure {x : M | T x ≠ 0}) :
    chartTensorField d T =ᶠ[𝓝 z] (fun _ => 0) := by
  have hzero : ∀ᶠ x in 𝓝 (d.symm z), T x = 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hout] with x hx
    by_contra hT
    exact hx (subset_closure hT)
  have hread : ∀ᶠ y in 𝓝 z, T (d.symm y) = 0 := (d.continuousAt_symm hz).eventually hzero
  filter_upwards [hread] with y hy
  ext v w
  exact congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace IM (d.symm y)) =>
    B (inverseChartTangent d y v) (inverseChartTangent d y w)) hy

end CriticalEmbedding.NewBatch09
