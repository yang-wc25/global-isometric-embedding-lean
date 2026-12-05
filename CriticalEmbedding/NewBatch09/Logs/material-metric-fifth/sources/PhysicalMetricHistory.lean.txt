import CriticalEmbedding.Convergence.MetricHistory
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates

/-! Recover the normalized residual of a physical endpoint from the
material metric and a representative in the same observing chart. -/

noncomputable section
open Set Filter Bundle Manifold IsManifold
open scoped ContDiff Topology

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
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)
local notation "MetricD" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : D → Type _)

private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

/-- On the unit plateau both metric slots and the first derivative of the
physical endpoint agree with their material representatives. -/
theorem chartHistoryTensor_eq_of_cutoffMetric_germ
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (ψ : D → ℝ) (g : MetricM) (gMat : MetricD)
    (hmetric : ∀ z, maximalTensorCoordinates (OpenPartialHomeomorph.refl D) gMat.inner z =
      ψ z • maximalTensorCoordinates a g.inner z +
        (1 - ψ z) • (nativeRealInner D : Form))
    (μ : ℝ) (P : M → Y) (p : D → Y) (hP : ContMDiff IM 𝓘(ℝ,Y) ∞ P)
    (hp : ContDiff ℝ ∞ p) {z : D} (hz : z ∈ a.target)
    (hone : ψ =ᶠ[𝓝 z] (fun _ => 1))
    (hrep : p =ᶠ[𝓝 z] P ∘ (a.symm : D → M)) :
    chartHistoryTensor gMat μ p (OpenPartialHomeomorph.refl D) =ᶠ[𝓝 z]
      chartHistoryTensor g μ P a := by
  let e := OpenPartialHomeomorph.refl D
  have he : e ∈ maximalAtlas IM ∞ D := IsManifold.chart_mem_maximalAtlas (I := IM) (0 : D)
  have hleft (y : D) : chartTensorField e (originalResidual gMat p) y =
      maximalTensorCoordinates e gMat.inner y -
        (nativeRealInner Y).bilinearComp (fderiv ℝ p y) (fderiv ℝ p y) :=
    chartTensorField_originalResidual_eqOn e he gMat p hp.contMDiff (show y ∈ e.target from mem_univ y)
  have hright := chartTensorField_originalResidual_eqOn a ha g P hP
  filter_upwards [a.open_target.mem_nhds hz, hone, hrep.fderiv (𝕜 := ℝ)] with y hy hψ hd
  have hg : maximalTensorCoordinates e gMat.inner y = maximalTensorCoordinates a g.inner y := by
    simpa only [hψ, one_smul, sub_self, zero_smul, add_zero] using hmetric y
  change (μ^2)⁻¹ • chartTensorField e (originalResidual gMat p) y =
    (μ^2)⁻¹ • chartTensorField a (originalResidual g P) y
  rw [hleft y, hright hy, hg, hd]

end CriticalEmbedding.NewBatch09
