import CriticalEmbedding.Convergence.Checks.NearUnitMoments
import CriticalEmbedding.Convergence.Checks.WeightedKernel
import GlobalEmbedding.Offline.MomentKernelExistence

/-!
# One actual compact kernel with uniformly small absolute integral

Phase-one isolated verification for fixed TeX 3424–3440. The same finite
signed dilation kernel has unit mass, all the required zero moments, and
absolute integral at most 1 + 2⁻ᴹ. This does not assert any manifold chart
smoothing estimate or existence of a geometric correction sequence.
-/

noncomputable section
open MeasureTheory GlobalEmbedding.Offline
open scoped BigOperators ContDiff

namespace CriticalEmbedding.Convergence.Checks

/-- Every finite moment order admits one smooth kernel with the quantitative
absolute-integral bound required by the convergence construction. All dimensions,
including zero, use the same Lebesgue-volume statement. -/
theorem exists_uniform_moment_kernel (d M : ℕ) :
    ∃ K : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ K ∧
      HasCompactSupport K ∧
      tsupport K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      (∫ x, K x) = 1 ∧
      (∀ α : Fin d → ℕ, 0 < ∑ i, α i → (∑ i, α i) ≤ M + 2 →
        (∫ x, coordinateMonomial α x * K x) = 0) ∧
      (∫ x, |K x|) ≤ 1 + ((1 : ℝ) / 2) ^ M ∧
      (∀ j : ℕ, Integrable (fun x => ‖iteratedFDeriv ℝ j K x‖)) ∧
      (∀ α : Fin d → ℕ, Integrable (fun x => |coordinateMonomial α x * K x|)) := by
  classical
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    { rIn := 1 / 4
      rOut := 1 / 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let κ : EuclideanSpace ℝ (Fin d) → ℝ := b.normed volume
  have hs : ContDiff ℝ ∞ κ := b.contDiff_normed
  have hc : HasCompactSupport κ := b.hasCompactSupport_normed
  have hm : (∫ x, κ x) = 1 := b.integral_normed
  obtain ⟨scale, hinj, hscale, hmom, hcost⟩ :=
    exists_near_unit_moment_dilations (M + 2)
      (ε := ((1 : ℝ) / 2) ^ M) (by positivity)
  let weight := momentCoefficient scale
  have hp : ∀ i, 0 < scale i := fun i => (hscale i).1
  let K := weightedKernel scale weight κ
  have hKs : ContDiff ℝ ∞ K := weightedKernel_contDiff scale weight hs
  have hKc : HasCompactSupport K := weightedKernel_hasCompactSupport scale weight hc hp
  have hzero : ∀ x : EuclideanSpace ℝ (Fin d), (1 / 2 : ℝ) ≤ ‖x‖ → κ x = 0 := by
    intro x hx
    have hn : x ∉ Function.support (b.normed volume) := by
      rw [b.support_normed_eq]
      simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hx
    by_contra hne
    exact hn hne
  refine ⟨K, hKs, hKc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (weightedKernel_tsupport_subset scale weight hp
      (fun i => (hscale i).2) hzero).trans
        (Metric.closedBall_subset_ball (by norm_num))
  · change (∫ x, weightedKernel scale weight κ x) = 1
    rw [weightedKernel_integral scale weight volume hs hc hp, hm, mul_one]
    exact momentCoefficient_sum scale hinj
  · intro α hpos hle
    have heq := weightedKernel_homogeneous_integral scale weight volume hs hc hp
      (coordinateMonomial α) (coordinateMonomial_continuous α) (∑ i, α i)
      (coordinateMonomial_smul α)
    have hscalar : (∑ i, weight i * scale i ^ (∑ j, α j)) = 0 := by
      simpa only [weight, ite_eq_right (Nat.ne_of_gt hpos)] using hmom (∑ i, α i) hle
    simpa only [K, hscalar, zero_mul] using heq
  · exact (weightedKernel_integral_abs_le scale weight volume hs hc hp
      (fun x => b.nonneg_normed (μ := volume) x) hm).trans hcost
  · intro j
    have hcont : Continuous (iteratedFDeriv ℝ j K) :=
      ContDiff.continuous_iteratedFDeriv (by simp) hKs
    exact (hcont.integrable_of_hasCompactSupport (hKc.iteratedFDeriv j)).norm
  · intro α
    have hint : Integrable (fun x => coordinateMonomial α x * K x) :=
      ((coordinateMonomial_continuous α).mul hKs.continuous).integrable_of_hasCompactSupport
        hKc.mul_left
    simpa only [Real.norm_eq_abs] using hint.norm

#print axioms exists_uniform_moment_kernel

end CriticalEmbedding.Convergence.Checks
end
