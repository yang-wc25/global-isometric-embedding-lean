import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorSmoothing
import CriticalEmbedding.Convergence.Smoothing.TensorSymmetry

/-! Symmetry of the genuine covariant tensor smoother in a supplied smooth atlas. -/

noncomputable section
open Set MeasureTheory Manifold IsManifold Bundle
open scoped ContDiff Convolution BigOperators

namespace CriticalEmbedding.Convergence.Smoothing

local instance (priority := 2100) maximalChartTensorSymmetrySeminormedGroup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem maximalTensorInput_isSymm (e : OpenPartialHomeomorph M E) (θ : E → ℝ)
    (D : (x : M) → TangentForm E x) (hD : ∀ x, (D x).toLinearMap₁₂.IsSymm) (z : E) :
    (maximalTensorInput e θ D z).toLinearMap₁₂.IsSymm := by
  refine ⟨fun v w => ?_⟩
  exact congrArg (fun a : ℝ => θ z * a) ((hD (e.symm z)).eq
    (backwardChartFrame e z v) (backwardChartFrame e z w))

variable [MeasurableSpace E]

/-- Both tangent arguments are pulled back through the same actual forward differential.
The model convolution integrates symmetric coefficient forms at each sample. -/
theorem maximalChartTensorTerm_isSymm (μ : Measure E) (K : E → ℝ)
    (e : OpenPartialHomeomorph M E) (θ : E → ℝ) (D : (x : M) → TangentForm E x)
    (hD : ∀ x, (D x).toLinearMap₁₂.IsSymm) (x : M) :
    (maximalChartTensorTerm μ K e θ D x).toLinearMap₁₂.IsSymm := by
  let B : ChartForm E := chartKernelIntegral μ K (maximalTensorInput e θ D) (e x)
  have hB : B.toLinearMap₁₂.IsSymm := by
    change (∫ y, K y • maximalTensorInput e θ D (e x - y) ∂μ).toLinearMap₁₂.IsSymm
    apply integral_bilinear_isSymm
    apply Filter.Eventually.of_forall
    intro y
    refine ⟨fun v w => ?_⟩
    exact congrArg (fun a : ℝ => K y * a)
      ((maximalTensorInput_isSymm e θ D hD (e x - y)).eq v w)
  refine ⟨fun v w => ?_⟩
  change B (forwardChartFrame e x v) (forwardChartFrame e x w) =
    B (forwardChartFrame e x w) (forwardChartFrame e x v)
  exact hB.eq _ _

theorem maximalChartTensorSmoothing_isSymm [Fintype ι]
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (e : ι → OpenPartialHomeomorph M E)
    (θ : ι → E → ℝ) (μ : Measure E) (K : E → ℝ) (D : (x : M) → TangentForm E x)
    (hD : ∀ x, (D x).toLinearMap₁₂.IsSymm) (x : M) :
    (maximalChartTensorSmoothing μ K part e θ D x).toLinearMap₁₂.IsSymm := by
  refine ⟨fun v w => ?_⟩
  change (∑ i, part i x • maximalChartTensorTerm μ K (e i) (θ i) D x) v w =
    (∑ i, part i x • maximalChartTensorTerm μ K (e i) (θ i) D x) w v
  simp only [sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a : ℝ => part i x * a)
    ((maximalChartTensorTerm_isSymm μ K (e i) (θ i) D hD x).eq v w)

/-- The same atlas, kernel and tensor have genuine integrable sample families in every chart
and give one smooth symmetric section of the original tangent Hom bundle. -/
theorem maximalChartTensorSmoothing_smooth_symm [Fintype ι] [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace E]
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (e : ι → OpenPartialHomeomorph M E)
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hpart : part.IsSubordinate (fun i => (e i).source))
    (θ : ι → E → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (e i).target) (μ : Measure E) {K : E → ℝ} (hK : LocallyIntegrable K μ)
    (D : (x : M) → TangentForm E x)
    (hD : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (D x)))
    (hsym : ∀ x, (D x).toLinearMap₁₂.IsSymm) :
    (∀ i z, chartKernelIntegralExists μ K (maximalTensorInput (e i) (θ i) D) z) ∧
    ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ChartForm E)) ∞
      (fun x => TotalSpace.mk' (ChartForm E) x (maximalChartTensorSmoothing μ K part e θ D x)) ∧
    ∀ x, (maximalChartTensorSmoothing μ K part e θ D x).toLinearMap₁₂.IsSymm :=
  ⟨fun i => maximalTensorInput_integrable μ hK (he i) (hθ i) (hc i) (hs i) hD,
    maximalChartTensorSmoothing_contMDiff μ hK part e he hpart hθ hc hs hD,
    maximalChartTensorSmoothing_isSymm part e θ μ K D hsym⟩

#print axioms maximalTensorInput_isSymm
#print axioms maximalChartTensorTerm_isSymm
#print axioms maximalChartTensorSmoothing_isSymm
#print axioms maximalChartTensorSmoothing_smooth_symm

end CriticalEmbedding.Convergence.Smoothing
end
