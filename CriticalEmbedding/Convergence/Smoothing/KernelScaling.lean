import CriticalEmbedding.Convergence.Checks.UniformMomentKernel

/-! Positive physical widths for the signed kernels of TeX 3424–3444. -/

noncomputable section
open GlobalEmbedding.Offline MeasureTheory Filter Set
open scoped Topology BigOperators ContDiff

namespace CriticalEmbedding.Convergence.Smoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonzero value near a point in the dilated support requires a nonzero
value near the inverse-scaled point in the original support. -/
theorem inverse_smul_mem_tsupport_of_scaled {K : E → ℝ} {b : ℝ} {x : E}
    (hx : x ∈ tsupport (scaledMomentKernel b K)) : b⁻¹ • x ∈ tsupport K := by
  by_contra hy
  have hz := (notMem_tsupport_iff_eventuallyEq.mp hy).comp_tendsto
    (show Tendsto (fun t : E => b⁻¹ • t) (𝓝 x) (𝓝 (b⁻¹ • x)) from
      (continuous_const.smul continuous_id).continuousAt)
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [hz] with y h
  change K (b⁻¹ • y) = 0 at h
  simp [scaledMomentKernel, h]

/-- The ball controlling the actual topological support scales with its width. -/
theorem scaledKernel_tsupport_ball {K : E → ℝ} {b R : ℝ} (hb : 0 < b)
    (hK : tsupport K ⊆ Metric.ball 0 R) :
    tsupport (scaledMomentKernel b K) ⊆ Metric.ball (0 : E) (b * R) := by
  intro x hx
  have hin := hK (inverse_smul_mem_tsupport_of_scaled hx)
  rw [Metric.mem_ball, dist_zero_right] at hin ⊢
  have heq : ‖x‖ = b * ‖b⁻¹ • x‖ := by
    calc
      ‖x‖ = ‖b • (b⁻¹ • x)‖ := by rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
  rw [heq]
  exact mul_lt_mul_of_pos_left hin hb

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The scaled kernel has exactly the same absolute integral, including in dimension zero. -/
theorem scaledKernel_integral_abs (K : E → ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ x, |scaledMomentKernel b K x| ∂μ) = ∫ x, |K x| ∂μ := by
  have hfun (x : E) : |scaledMomentKernel b K x| =
      scaledMomentKernel b (fun y => |K y|) x := by
    simp only [scaledMomentKernel, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hb.le _))]
  simp_rw [hfun]
  exact scaledMomentKernel_integral μ _ hb

/-- A single chosen unit-scale kernel works at every positive width. The
centered moment identity and the mass are for the same scaled kernel used in the L¹ bound. -/
theorem exists_kernel_for_all_widths (d M : ℕ) :
    ∃ K : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
      tsupport K ⊆ Metric.ball 0 1 ∧
      (∫ x, |K x|) ≤ 1 + ((1 : ℝ) / 2) ^ M ∧
      ∀ b : ℝ, 0 < b →
        tsupport (scaledMomentKernel b K) ⊆ Metric.ball 0 b ∧
        (∫ x, scaledMomentKernel b K x) = 1 ∧
        (∫ x, |scaledMomentKernel b K x|) = (∫ x, |K x|) ∧
        (∀ α : Fin d → ℕ, 0 < ∑ i, α i → (∑ i, α i) ≤ M + 2 →
          (∫ x, coordinateMonomial α x * scaledMomentKernel b K x) = 0) := by
  obtain ⟨K, hs, hc, hball, hmass, hmom, hcost, _, _⟩ :=
    Checks.exists_uniform_moment_kernel d M
  refine ⟨K, hs, hc, hball, hcost, fun b hb => ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa only [mul_one] using scaledKernel_tsupport_ball hb hball
  · rw [scaledMomentKernel_integral volume K hb, hmass]
  · exact scaledKernel_integral_abs volume K hb
  · intro α hpos hgrade
    rw [scaledMomentKernel_homogeneous_integral volume K (coordinateMonomial α) hb
      (∑ i, α i) (coordinateMonomial_smul α), hmom α hpos hgrade, mul_zero]

#print axioms inverse_smul_mem_tsupport_of_scaled
#print axioms scaledKernel_tsupport_ball
#print axioms scaledKernel_integral_abs
#print axioms exists_kernel_for_all_widths

end CriticalEmbedding.Convergence.Smoothing
end
