import CriticalEmbedding.NewBatch09.Normal.CutoffMetricForm
import CriticalEmbedding.Foundations.Phase1.MetricBounds
import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorSmoothing

/-! Realize the cutoff coordinate form as a metric on the material tangent
bundle, with the prescribed full bilinear form in its identity chart. -/

noncomputable section
open Set Filter Bundle Manifold IsManifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09
open Convergence Convergence.Smoothing
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "IM" => 𝓘(ℝ,D)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)
local notation "MetricD" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : D → Type _)

private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

/-- The material metric reconstructs the same two-slot form on every
fiber. Each fiber's strict unit sublevel is bounded using its own positive
quadratic lower bound. -/
theorem exists_materialMetric_cutoffChart
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (ψ : D → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hsψ : tsupport ψ ⊆ a.target)
    (hrange : ∀ z, ψ z ∈ Icc (0 : ℝ) 1) (g : MetricM) :
    ∃ gMat : MetricD, ∀ z,
      maximalTensorCoordinates (OpenPartialHomeomorph.refl D) gMat.inner z =
        ψ z • maximalTensorCoordinates a g.inner z +
          (1 - ψ z) • (nativeRealInner D : Form) := by
  let B : D → Form := fun z => ψ z • maximalTensorCoordinates a g.inner z +
    (1 - ψ z) • (nativeRealInner D : Form)
  have hdata : ContDiff ℝ ∞ B ∧ (∀ z v w, B z v w = B z w v) ∧
      ∀ z v, v ≠ 0 → 0 < B z v v := cutoffChartMetricForm_smooth_positive a ha ψ hψ hsψ hrange g
  obtain ⟨hB, hsymm, hpos⟩ := hdata
  have hbounded (x : D) : Bornology.IsVonNBounded ℝ {v : D | B x v v < 1} := by
    obtain ⟨c, _, hc, _, hq⟩ := Phase1.compactMetric_quadratic_bounds
      (K := ({x} : Set D)) isCompact_singleton B hB.continuous.continuousOn
      (fun z _ v hv => hpos z v hv)
    refine (NormedSpace.isVonNBounded_ball ℝ D (Real.sqrt (1 / c))).subset ?_
    intro v hv
    rw [Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg v), lt_div_iff₀ hc, mul_comm]
    exact ((hq x (mem_singleton x) v).1).trans_lt hv
  let e := OpenPartialHomeomorph.refl D
  have he : e ∈ maximalAtlas IM ∞ D := IsManifold.chart_mem_maximalAtlas (I := IM) (0 : D)
  let φ (x : D) := maximalChartFrame he (show x ∈ e.source from mem_univ x)
  let gMat : MetricD := {
    inner := maximalTensorReconstruct e B
    symm := fun x v w => hsymm x (φ x v) (φ x w)
    pos := fun x v hv => hpos x (φ x v) ((φ x).map_ne_zero_iff.mpr hv)
    isVonNBounded := fun x => by
      apply ((hbounded x).image (φ x).symm.toContinuousLinearMap).subset
      intro v hv
      exact ⟨φ x v, hv, (φ x).symm_apply_apply v⟩
    contMDiff := contMDiffOn_univ.mp
      (maximalTensorReconstruct_contMDiffOn he (B := B) hB.contDiffOn)
  }
  refine ⟨gMat, ?_⟩
  intro z
  exact maximalTensorCoordinates_reconstruct_self he (show z ∈ e.target from mem_univ z) B

end CriticalEmbedding.NewBatch09
