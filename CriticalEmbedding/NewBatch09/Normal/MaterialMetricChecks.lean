import CriticalEmbedding.NewBatch09.Normal.MaterialChartMetric
import CriticalEmbedding.NewBatch09.Normal.PhysicalMetricChangeBudget

/-! Independent endpoint, plateau and chart-boundary checks for the material metric. -/

noncomputable section
open Set Manifold IsManifold
open CriticalEmbedding.Convergence.Smoothing
open scoped ContDiff Topology
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 120000

namespace CriticalEmbedding.NewBatch09

/-- The same genuine material metric reads the Euclidean form at every zero of
the cutoff and the full original chart metric at every point where it is one. -/
example {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M]
    (a : OpenPartialHomeomorph M (E n)) (ha : a ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (ψ : E n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hsψ : tsupport ψ ⊆ a.target)
    (hrange : ∀ z, ψ z ∈ Icc (0 : ℝ) 1)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _)) :
    ∃ gMat : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : E n → Type _),
      (∀ z, ψ z = 0 →
        maximalTensorCoordinates (OpenPartialHomeomorph.refl (E n)) gMat.inner z =
          nativeRealInner (E n)) ∧
      (∀ z, ψ z = 1 →
        maximalTensorCoordinates (OpenPartialHomeomorph.refl (E n)) gMat.inner z =
          maximalTensorCoordinates a g.inner z) := by
  obtain ⟨gMat, hmetric⟩ := exists_materialMetric_cutoffChart a ha ψ hψ hsψ hrange g
  have reading (z v w : E n) :
      maximalTensorCoordinates (OpenPartialHomeomorph.refl (E n)) gMat.inner z v w =
        ψ z * maximalTensorCoordinates a g.inner z v w +
          (1 - ψ z) * nativeRealInner (E n) v w :=
    congrArg (fun B : E n →L[ℝ] E n →L[ℝ] ℝ => B v w) (hmetric z)
  refine ⟨gMat, ?_, ?_⟩
  all_goals
    intro z hz
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simpa [hz] using reading z v w

/-- For g=2I the unit diagonal entry of the convex extension is 1+ψ.
It equals 2 at the observed origin but differs from 2 in every neighborhood. -/
example : 1 + Real.exp (-((0 : ℝ)^2)) = 2 ∧
    ∀ ε : ℝ, 0 < ε → ∃ x ∈ Metric.ball (0 : ℝ) ε, 1 + Real.exp (-(x^2)) < 2 := by
  refine ⟨by norm_num, ?_⟩
  intro ε hε
  have hp : 0 < ε / 2 := by positivity
  refine ⟨ε / 2, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp]
    linarith
  · have he := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_pos hp))
    linarith

/-- The bounded smooth chart coefficient has two different values along
the two indicated sequences escaping the stereographic chart. -/
example (k : ℕ) :
    Real.sin (Real.pi / 2 + k * (2 * Real.pi)) = 1 ∧
    Real.sin (-(Real.pi / 2) + k * (2 * Real.pi)) = -1 := by
  constructor
  · rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  · rw [Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]

/-- The native real bilinear map and Mathlib's original real inner-product
map agree for every pair, including off-diagonal arguments. -/
example {n : ℕ} (v w : E n) :
    nativeRealInner (E n) v w = innerSL ℝ (E := E n) v w :=
  (nativeRealInner_apply v w).trans (innerSL_apply_apply ℝ v w).symm

set_option pp.deepTerms true
set_option pp.maxSteps 100000

#check @cutoffChartMetricForm_smooth_positive
#check @exists_materialMetric_cutoffChart
#check @chartHistoryTensor_eq_of_cutoffMetric_germ
#check @chartHistoryChange_weightedJetBound_of_cutoffMetric

#print axioms CriticalEmbedding.Convergence.Smoothing.maximalTensorCoordinates_contDiffOn
#print axioms CriticalEmbedding.Phase1.compactMetric_quadratic_bounds
#print axioms CriticalEmbedding.Convergence.Smoothing.maximalTensorCoordinates_reconstruct_self
#print axioms CriticalEmbedding.Convergence.Smoothing.chartTensorField_originalResidual_eqOn
#print axioms CriticalEmbedding.Convergence.Smoothing.nativeRealInner_apply
#print axioms cutoffChartMetricForm_smooth_positive
#print axioms exists_materialMetric_cutoffChart
#print axioms chartHistoryTensor_eq_of_cutoffMetric_germ
#print axioms chartHistoryChange_weightedJetBound_of_cutoffMetric

end CriticalEmbedding.NewBatch09
