import CriticalEmbedding.Installation.UniformPolar
import CriticalEmbedding.Installation.DividedResponse

/-!
The spatial first derivative of the actual normal-polar difference quotient,
TeX 2228–2241. The response constants depend on a prescribed numerical
first-jet class. They precede the graph, its perturbation, and the positive
defect scale. Both normal projections are those of the displayed maps.
-/

noncomputable section

namespace CriticalEmbedding.Installation.NormalResponse

open Set Filter Metric GlobalEmbedding.NormalPolar
open PolarGap FirstJetClass UniformPolar DividedResponse
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The anchored operator response formed from the actual first arrays. -/
def frameResponse (A D : E → E →L[ℝ] F) (μ : ℝ) (x : E) : F →L[ℝ] F :=
  μ⁻¹ • transportRemainder (A x, μ • D x)

/-- Uniform value and spatial derivative bounds for the genuine old-to-new
operator. In particular the first derivative has no inverse defect scale. -/
theorem exists_uniform_frame_response_bounds (B a : ℝ) (ha : 0 < a) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (A D : E → E →L[ℝ] F) (x : E),
      DifferentiableAt ℝ A x → DifferentiableAt ℝ D x →
      A x ∈ firstJets B a → ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ‖D x‖ ≤ a / 6 →
      DifferentiableAt ℝ (frameResponse A D μ) x ∧
        ‖frameResponse A D μ x‖ ≤ C₁ * ‖D x‖ ∧
        ‖fderiv ℝ (frameResponse A D μ) x‖ ≤
          C₂ * ‖D x‖ * ‖fderiv ℝ A x‖ + C₁ * ‖fderiv ℝ D x‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_transport_jet_bounds (E := E) (F := F) B a ha
  refine ⟨C 1, hC 1, C 2, hC 2, ?_⟩
  intro A D x hA hD hAx μ hμ hμ1 hsmall
  have hμD : μ * ‖D x‖ ≤ a / 6 := calc
    _ ≤ 1 * ‖D x‖ := mul_le_mul_of_nonneg_right hμ1 (norm_nonneg _)
    _ ≤ a / 6 := by simpa only [one_mul] using hsmall
  apply norm_and_fderiv_dividedResponse transportRemainder transportRemainder_zero
    A D x hA hD μ (a / 6) (C 1) (C 2) hμ hμD
  · intro w hw
    exact (contDiffAt_transportRemainder (A x) w a ha hAx.2 hw).of_le (by simp)
  · intro w hw
    exact hbound 1 (A x, w) ⟨hAx, by simpa only [mem_closedBall, dist_zero_right] using hw⟩
  · intro w hw
    exact hbound 2 (A x, w) ⟨hAx, by simpa only [mem_closedBall, dist_zero_right] using hw⟩

/-- The response uses the derivative of the actual perturbed position. -/
def actualNormalResponse (f u : E → F) (μ : ℝ) (x : E) : F →L[ℝ] F :=
  μ⁻¹ • (actualPolarOperator
    (firstJetNormal (fderiv ℝ (f + μ • u) x)).starProjection
    (firstJetNormal (fderiv ℝ f x)).starProjection -
      (firstJetNormal (fderiv ℝ f x)).starProjection)

omit [FiniteDimensional ℝ F] in
/-- At every point of a true open chart domain, the first-array response
is the same germ as the polar computed from the actual new position. -/
theorem actualNormalResponse_eventuallyEq (f u : E → F) (μ : ℝ)
    (Ω : Set E) (hΩ : IsOpen Ω) (x : E) (hx : x ∈ Ω)
    (hf : ContDiffOn ℝ 2 f Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    actualNormalResponse f u μ =ᶠ[𝓝 x] frameResponse (fderiv ℝ f) (fderiv ℝ u) μ := by
  filter_upwards [hΩ.mem_nhds hx] with y hy
  have hfy := (hf y hy).contDiffAt (hΩ.mem_nhds hy) |>.differentiableAt (by norm_num)
  have huy := (hu y hy).contDiffAt (hΩ.mem_nhds hy) |>.differentiableAt (by norm_num)
  dsimp only [actualNormalResponse, frameResponse, transportRemainder]
  simp only [fderiv_add hfy (huy.const_smul μ), fderiv_const_smul huy]

/-- The same uniform constants apply to actual chart maps and their genuine
second derivatives. No equality of the old and new metrics is required. -/
theorem exists_uniform_actual_normal_response_bounds (B a : ℝ) (ha : 0 < a) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (f u : E → F) (Ω : Set E), IsOpen Ω →
      ContDiffOn ℝ 2 f Ω → ContDiffOn ℝ 2 u Ω → ∀ x ∈ Ω,
      fderiv ℝ f x ∈ firstJets B a → ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
      ‖fderiv ℝ u x‖ ≤ a / 6 →
      DifferentiableAt ℝ (actualNormalResponse f u μ) x ∧
        ‖actualNormalResponse f u μ x‖ ≤ C₁ * ‖fderiv ℝ u x‖ ∧
        ‖fderiv ℝ (actualNormalResponse f u μ) x‖ ≤
          C₂ * ‖fderiv ℝ u x‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ +
            C₁ * ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hb⟩ := exists_uniform_frame_response_bounds (E := E) (F := F) B a ha
  refine ⟨C₁, hC₁, C₂, hC₂, ?_⟩
  intro f u Ω hΩ hf hu x hx hfx μ hμ hμ1 hdu
  have hf' := ((hf x hx).contDiffAt (hΩ.mem_nhds hx)).fderiv_right
    (m := 1) (by norm_num)
  have hu' := ((hu x hx).contDiffAt (hΩ.mem_nhds hx)).fderiv_right
    (m := 1) (by norm_num)
  obtain ⟨hreg, hval, hder⟩ := hb (fderiv ℝ f) (fderiv ℝ u) x
    (hf'.differentiableAt (by norm_num)) (hu'.differentiableAt (by norm_num))
    hfx μ hμ hμ1 hdu
  have heq := actualNormalResponse_eventuallyEq f u μ Ω hΩ x hx hf hu
  refine ⟨heq.differentiableAt_iff.mpr hreg, ?_, ?_⟩
  · simpa only [heq.eq_of_nhds] using hval
  · simpa only [heq.fderiv_eq] using hder

#print axioms exists_uniform_frame_response_bounds
#print axioms actualNormalResponse_eventuallyEq
#print axioms exists_uniform_actual_normal_response_bounds

end CriticalEmbedding.Installation.NormalResponse
