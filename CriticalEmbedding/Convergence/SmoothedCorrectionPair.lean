import CriticalEmbedding.Convergence.FullTensorTransfer
import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorSymmetry
import CriticalEmbedding.Convergence.Smoothing.UnifiedEstimates

/-! The actual coupled smoother on the displacement and correction tensor. -/

noncomputable section
open Manifold Bundle Set MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.Convergence
open Correction.Phase1 Smoothing Installation

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) correctionPairChartSeminorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The global original residual identity makes D a smooth section of the actual tangent Hom bundle. -/
theorem incoming_tensor_total_contMDiff
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    (F : M → E (criticalDim n)) (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    {h μ : ℝ} (hh : h ≠ 0) (D : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M))
    (hdef : ∀ p, (μ^2)⁻¹ • originalResidual g F p = h • D.val p) :
    ContMDiff 𝓘(ℝ,E n) (𝓘(ℝ,E n).prod 𝓘(ℝ,ChartForm (E n))) ∞
      (fun p => TotalSpace.mk' (ChartForm (E n)) p (continuousTensorSection D.val p)) := by
  intro p
  let e := chartAt (E n) p
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E n)) p
  have coord := incoming_tensor_contDiffOn e he g F hF hh D (fun z _ => hdef (e.symm z))
  rw [chartTensorField_eq_maximalCoordinates] at coord
  have restore := maximalTensorReconstruct_contMDiffOn he coord
  have actual : ContMDiffOn 𝓘(ℝ,E n) (𝓘(ℝ,E n).prod 𝓘(ℝ,ChartForm (E n))) ∞
      (fun z => TotalSpace.mk' (ChartForm (E n)) z (continuousTensorSection D.val z)) e.source :=
    restore.congr fun z hz => congrArg (TotalSpace.mk' (ChartForm (E n)) z)
      (maximalTensorReconstruct_coordinates_self he (continuousTensorSection D.val) hz).symm
  exact actual.contMDiffAt (e.open_source.mem_nhds (mem_chart_source (E n) p))

/-- Both outputs use exactly the same scaled kernel and partition in the supplied atlas. -/
def smoothedCorrectionPair {ι : Type*} [Fintype ι] (M₀ : ℕ) (b : ℝ)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E n) M univ)
    (e : ι → OpenPartialHomeomorph M (E n)) (θ : ι → E n → ℝ)
    (W : M → E (criticalDim n)) (D : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M)) :
    (M → E (criticalDim n)) × SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M) :=
  let K := scaledMomentKernel b (smoothingKernel n M₀)
  let S := maximalChartTensorSmoothing volume K part e θ (continuousTensorSection D.val)
  ⟨chartSmoothing volume K part e θ W,
    ⟨fun x => (S x).toLinearMap₁₂,
      fun x => ⟨fun v w => (maximalChartTensorSmoothing_isSymm part e θ volume K
        (continuousTensorSection D.val) (fun y => ⟨fun a b => (D.property y).eq a b⟩) x).eq v w⟩⟩⟩

/-- The actual patch integrals for both outputs exist at every center. -/
theorem smoothedCorrectionPair_spec {ι : Type*} [Fintype ι] (M₀ : ℕ) (b : ℝ)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E n) M univ) (e : ι → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (hpart : part.IsSubordinate (fun i => (e i).source))
    (θ : ι → E n → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (W : M → E (criticalDim n)) (hW : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ W)
    (D : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M))
    (hD : ContMDiff 𝓘(ℝ,E n) (𝓘(ℝ,E n).prod 𝓘(ℝ,ChartForm (E n))) ∞
      (fun x => TotalSpace.mk' (ChartForm (E n)) x (continuousTensorSection D.val x))) :
    let K := scaledMomentKernel b (smoothingKernel n M₀)
    let pair := smoothedCorrectionPair M₀ b part e θ W D
    (∀ i z, chartKernelIntegralExists volume K (cutoffCoordinateInput (e i) (θ i) W) z) ∧
    (∀ i z, chartKernelIntegralExists volume K (maximalTensorInput (e i) (θ i) (continuousTensorSection D.val)) z) ∧
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ pair.1 ∧
    ContMDiff 𝓘(ℝ,E n) (𝓘(ℝ,E n).prod 𝓘(ℝ,ChartForm (E n))) ∞
      (fun x => TotalSpace.mk' (ChartForm (E n)) x (continuousTensorSection pair.2.val x)) := by
  intro K pair
  have hK : LocallyIntegrable K volume :=
    (scaledMomentKernel_contDiff (smoothingKernel_spec n M₀).1 b).continuous.locallyIntegrable
  have tensor := maximalChartTensorSmoothing_smooth_symm part e he hpart θ hθ hc hs
    volume hK (continuousTensorSection D.val) hD (fun x => ⟨fun v w => (D.property x).eq v w⟩)
  refine ⟨?_, tensor.1, chartSmoothing_contMDiff volume hK part he hpart hθ hc hs hW, ?_⟩
  · intro i z
    exact (cutoffCoordinateInput_hasCompactSupport (e i) (hc i) W).convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E (criticalDim n) →L[ℝ] E (criticalDim n))
      hK (cutoffCoordinateInput_contDiff (he i) (hθ i) (hs i) hW).continuous z
  · exact tensor.2.1

#print axioms incoming_tensor_total_contMDiff
#print axioms smoothedCorrectionPair
#print axioms smoothedCorrectionPair_spec
end CriticalEmbedding.Convergence
end
