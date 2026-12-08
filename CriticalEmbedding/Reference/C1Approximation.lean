import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ContDiff Topology Convolution Pointwise BigOperators

namespace CriticalEmbedding.Reference

/-- One compactly supported smooth convolution controls a C¹ map and its
derivative, and stays inside the prescribed open support neighborhood. -/
theorem exists_smooth_c1_approximation_supported_in_open
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (hK : HasCompactSupport f)
    {U : Set E} (hU : IsOpen U) (hKU : tsupport f ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E → F, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ U ∧
      (∀ x, ‖u x - f x‖ < ε) ∧ ∀ x, ‖fderiv ℝ u x - fderiv ℝ f x‖ < ε := by
  classical
  borelize E
  let μ : Measure E := .addHaar
  have hDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hfuc := hf.continuous.uniformContinuous_of_tendsto_cocompact hK.is_zero_at_infty
  have hDuc := hDf.uniformContinuous_of_tendsto_cocompact (hK.fderiv ℝ).is_zero_at_infty
  obtain ⟨δ₁, hδ₁, hosc₁⟩ := Metric.uniformContinuous_iff.mp hfuc (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hosc₂⟩ := Metric.uniformContinuous_iff.mp hDuc (ε / 2) (half_pos hε)
  obtain ⟨ρ, hρ, hbuffer⟩ := hK.isCompact.exists_cthickening_subset_open hU hKU
  let r : ℝ := min ρ (min δ₁ δ₂)
  have hr : 0 < r := lt_min hρ (lt_min hδ₁ hδ₂)
  have hr₁ : r ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₂ : r ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  let φ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  let u : E → F := φ.normed μ ⋆[L, μ] f
  have hbil : L.precompR E =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F)) := by
    ext a A v
    rfl
  have hdu (x : E) : fderiv ℝ u x =
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fderiv ℝ f) x := by
    rw [← hbil]
    exact (hK.hasFDerivAt_convolution_right L
      (φ.continuous_normed.locallyIntegrable (μ := μ)) hf x).fderiv
  have hsupport : Function.support u ⊆ Metric.cthickening ρ (tsupport f) := by
    have hs : Function.support u ⊆ Function.support (φ.normed μ) + Function.support f :=
      MeasureTheory.support_convolution_subset L
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hs hx
    have ha' : ‖a‖ < r := by
      rw [φ.support_normed_eq] at ha
      simpa only [Metric.mem_ball, dist_zero_right] using ha
    apply Metric.closedBall_subset_cthickening (subset_tsupport f hb) ρ
    simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right] using
      ha'.le.trans (min_le_left ρ (min δ₁ δ₂))
  refine ⟨u, φ.hasCompactSupport_normed.contDiff_convolution_left L φ.contDiff_normed
    (hf.continuous.locallyIntegrable (μ := μ)), φ.hasCompactSupport_normed.convolution L hK,
    (closure_minimal hsupport Metric.isClosed_cthickening).trans hbuffer, ?_, ?_⟩
  · intro x
    have h := φ.dist_normed_convolution_le (μ := μ) (x₀ := x) hf.continuous.aestronglyMeasurable
      (fun y hy ↦ (hosc₁ ((Metric.mem_ball.mp hy).trans_le hr₁)).le)
    simpa only [dist_eq_norm] using h.trans_lt (half_lt_self hε)
  · intro x
    rw [hdu]
    have h := φ.dist_normed_convolution_le (μ := μ) (x₀ := x) hDf.aestronglyMeasurable
      (fun y hy ↦ (hosc₂ ((Metric.mem_ball.mp hy).trans_le hr₂)).le)
    simpa only [dist_eq_norm] using h.trans_lt (half_lt_self hε)

end CriticalEmbedding.Reference
