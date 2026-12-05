import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorSmoothing
import CriticalEmbedding.Convergence.Smoothing.RealGramSmooth
import CriticalEmbedding.Foundations.Target

/-! Extend the prescribed metric in its actual inverse chart by a smooth convex combination. -/

noncomputable section
open Set Filter Bundle Manifold IsManifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09

open Convergence.Smoothing
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "IM" => 𝓘(ℝ,D)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

/-- The true chart metric, cut off against the Euclidean scalar product, is globally
smooth and positive on every nonzero vector. -/
theorem cutoffChartMetricForm_smooth_positive
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (ψ : D → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hsψ : tsupport ψ ⊆ a.target)
    (hrange : ∀ z, ψ z ∈ Icc (0 : ℝ) 1) (g : MetricM) :
    let B : D → Form := fun z => ψ z • maximalTensorCoordinates a g.inner z +
      (1 - ψ z) • (nativeRealInner D : Form)
    ContDiff ℝ ∞ B ∧ (∀ z v w, B z v w = B z w v) ∧
      ∀ z v, v ≠ 0 → 0 < B z v v := by
  let S : Form := nativeRealInner D
  let B : D → Form := fun z => ψ z • maximalTensorCoordinates a g.inner z + (1 - ψ z) • S
  have hform (z v w : D) : B z v w =
      ψ z * g.inner (a.symm z) (backwardChartFrame a z v) (backwardChartFrame a z w) +
        (1 - ψ z) * inner ℝ v w := rfl
  change ContDiff ℝ ∞ B ∧ (∀ z v w, B z v w = B z w v) ∧ ∀ z v, v ≠ 0 → 0 < B z v v
  refine ⟨?_, ?_, ?_⟩
  · have hcoord := maximalTensorCoordinates_contDiffOn ha g.contMDiff
    have hstd : ContDiff ℝ ∞ (fun z : D => (1 - ψ z) • S) :=
      (contDiff_const.sub hψ).smul contDiff_const
    have htarget : ContDiffOn ℝ ∞ B a.target := (hψ.contDiffOn.smul hcoord).add hstd.contDiffOn
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ a.target
    · exact htarget.contDiffAt (a.open_target.mem_nhds hz)
    · have hzero : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hsψ h))
      have hloc : B =ᶠ[𝓝 z] (fun _ => S) := by
        filter_upwards [hzero] with x hx
        change ψ x = 0 at hx
        simp [B, hx]
      exact contDiffAt_const.congr_of_eventuallyEq hloc
  · intro z v w
    rw [hform z v w, hform z w v,
      g.symm (a.symm z) (backwardChartFrame a z v) (backwardChartFrame a z w),
      real_inner_comm w v]
  · intro z v hv
    rw [hform]
    have hvpos : 0 < inner ℝ v v := real_inner_self_pos.mpr hv
    by_cases hzero : ψ z = 0
    · simpa [hzero] using hvpos
    · have hz : z ∈ a.target := hsψ (subset_tsupport ψ hzero)
      have hinj : Function.Injective (backwardChartFrame a z) :=
        ((maximalChart_mdifferentiable ha).symm.mfderiv_injective hz).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.injective
      have hne : backwardChartFrame a z v ≠ 0 := fun h =>
        hv (hinj (h.trans (map_zero (backwardChartFrame a z)).symm))
      exact add_pos_of_pos_of_nonneg
        (mul_pos (lt_of_le_of_ne (hrange z).1 (Ne.symm hzero)) (g.pos _ _ hne))
        (mul_nonneg (sub_nonneg.mpr (hrange z).2) hvpos.le)

end CriticalEmbedding.NewBatch09
