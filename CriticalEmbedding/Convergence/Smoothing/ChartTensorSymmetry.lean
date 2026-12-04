import CriticalEmbedding.Convergence.Smoothing.ChartTensorSmoothing
import CriticalEmbedding.Convergence.Smoothing.TensorSymmetry

/-! Symmetry, regularity and integrability for the actual atlas tensor smoother. -/

noncomputable section
open Set MeasureTheory Manifold IsManifold Bundle
open scoped ContDiff Convolution BigOperators
namespace CriticalEmbedding.Convergence.Smoothing

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The cutoff only admits samples in its own chart. Pulling both tensor slots
through its inverse differential there preserves symmetry of the input. -/
theorem tensorCoordinateInput_isSymm (c : M) (θ : E → ℝ)
    (hs : tsupport θ ⊆ (chartAt E c).target) (D : (x : M) → TangentForm E x)
    (hD : ∀ x, (D x).toLinearMap₁₂.IsSymm) (y : E) :
    (tensorCoordinateInput E c θ D y).toLinearMap₁₂.IsSymm := by
  refine ⟨fun v w => ?_⟩
  let x := (chartAt E c).symm y
  change θ y * formToChart E c x (D x) v w = θ y * formToChart E c x (D x) w v
  by_cases hy : θ y = 0
  · simp [hy]
  · have hx := (chartAt E c).map_target (hs (subset_tsupport θ hy))
    rw [formToChart_apply E hx, formToChart_apply E hx]
    exact congrArg (fun z : ℝ => θ y * z) ((hD _).eq _ _)

variable [MeasurableSpace E] [BorelSpace E]

/-- Bochner integrability of the coordinate convolution integrand, using the
normed target's topology. This specialization fixes the target instance before
instantiating it with the iterated continuous-linear-map space. -/
abbrev coordinateConvolutionIntegrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) (K : E → ℝ) (f : E → F) (z : E) : Prop :=
  Integrable (fun y => K y • f (z - y)) μ

omit [NormedSpace ℝ E] in
private theorem modelConvolution_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) {K : E → ℝ} (hK : LocallyIntegrable K μ) {f : E → F}
    (hc : HasCompactSupport f) (hf : Continuous f) (z : E) :
    Integrable (fun y => K y • f (z - y)) μ :=
  hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hK hf z

/-- Each actual chart convolution is a Bochner integral of an integrable
function for every observation point, even before applying the inner partition. -/
theorem chartTensor_integrable (μ : Measure E) {K : E → ℝ} (hK : LocallyIntegrable K μ)
    (c : M) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ (chartAt E c).target) {D : (x : M) → TangentForm E x}
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (D x))) (z : E) :
    coordinateConvolutionIntegrable E μ K (tensorCoordinateInput E c θ D) z :=
  modelConvolution_integrable (F := ChartForm E) E μ hK
    (cutoffCoordinateInput_hasCompactSupport (chartAt E c) hc (fun x => formToChart E c x (D x)))
    (tensorCoordinateInput_contDiff E c hθ hs hD).continuous z

omit [BorelSpace E] in
theorem chartTensorTerm_isSymm (μ : Measure E) (K : E → ℝ) (c : M) {θ : E → ℝ}
    (hs : tsupport θ ⊆ (chartAt E c).target) (D : (x : M) → TangentForm E x)
    (hD : ∀ x, (D x).toLinearMap₁₂.IsSymm) {x : M} (hx : x ∈ (chartAt E c).source) :
    (chartTensorTerm E μ K c θ D x).toLinearMap₁₂.IsSymm := by
  let B := ∫ y, K y • tensorCoordinateInput E c θ D (chartAt E c x - y) ∂μ
  have hB : B.toLinearMap₁₂.IsSymm := by
    apply integral_bilinear_isSymm
    apply Filter.Eventually.of_forall
    intro y
    refine ⟨fun v w => ?_⟩
    exact congrArg (fun z : ℝ => K y * z)
      ((tensorCoordinateInput_isSymm E c θ hs D hD (chartAt E c x - y)).eq v w)
  refine ⟨fun v w => ?_⟩
  change formFromChart E c x B v w = formFromChart E c x B w v
  rw [formFromChart_apply E hx, formFromChart_apply E hx]
  exact hB.eq _ _

/-- A symmetric smooth input on the tangent Hom bundle gives a symmetric
smooth output on the same bundle. Every chart integrand for this very same
kernel and data is integrable. No prescribed frame or orientability is needed. -/
theorem chartTensorSmoothing_smooth_symm [Fintype ι]
    (μ : Measure E) {K : E → ℝ} (hK : LocallyIntegrable K μ)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (c : ι → M)
    (hpart : part.IsSubordinate (fun i => (chartAt E (c i)).source)) {θ : ι → E → ℝ}
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (chartAt E (c i)).target)
    {D : (x : M) → TangentForm E x}
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (D x)))
    (hsym : ∀ x, (D x).toLinearMap₁₂.IsSymm) :
    (∀ i z, coordinateConvolutionIntegrable E μ K (tensorCoordinateInput E (c i) (θ i) D) z) ∧
    ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (chartTensorSmoothing E μ K part c θ D x)) ∧
    ∀ x, (chartTensorSmoothing E μ K part c θ D x).toLinearMap₁₂.IsSymm := by
  refine ⟨fun i => chartTensor_integrable E μ hK (c i) (hθ i) (hc i) (hs i) hD,
    chartTensorSmoothing_contMDiff E μ hK part c hpart hθ hc hs hD, ?_⟩
  intro x
  refine ⟨fun v w => ?_⟩
  change (∑ i, part i x • chartTensorTerm E μ K (c i) (θ i) D x) v w =
    (∑ i, part i x • chartTensorTerm E μ K (c i) (θ i) D x) w v
  simp only [sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : part i x = 0
  · simp [hi]
  · have hx := hpart i (subset_tsupport (part i) hi)
    exact congrArg (fun z : ℝ => part i x * z)
      ((chartTensorTerm_isSymm E μ K (c i) (hs i) D hsym hx).eq v w)

#print axioms tensorCoordinateInput_isSymm
#print axioms chartTensor_integrable
#print axioms chartTensorTerm_isSymm
#print axioms chartTensorSmoothing_smooth_symm
end CriticalEmbedding.Convergence.Smoothing
end
