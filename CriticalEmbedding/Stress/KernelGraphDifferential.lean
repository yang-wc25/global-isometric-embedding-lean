import CriticalEmbedding.Stress.SphereCompressionPath
import GlobalEmbedding.Paper.SupportedKernelParametrization

/-!
# Actual kernel-graph derivatives along fixed-energy coefficient paths

At a fixed complete mark, W may be the actual held kernel. The row functionals
are evaluated on that W. The graph and its derivative below are the existing
kernel chart of the actual compression, not a newly chosen subspace.
-/

noncomputable section
open GlobalEmbedding.Paper
open scoped InnerProductSpace BigOperators Topology

namespace CriticalEmbedding.Stress

variable {W E I : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

/-- Continuous-linear form of the actual named-row sum at one mark. -/
def markedCompression (row : I → W →L[ℝ] ℝ)
    (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (r : I → EuclideanSpace ℝ (Fin 4)) : W →L[ℝ] E :=
  ∑ i, (row i).smulRight (A i (r i))

@[simp] theorem markedCompression_apply (row : I → W →L[ℝ] ℝ)
    (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (r : I → EuclideanSpace ℝ (Fin 4)) (w : W) :
    markedCompression row A r w = ∑ i, row i w • A i (r i) := by
  simp [markedCompression]

/-- Differentiate the same finite row sum as an operator, rather than merely
checking a different scalar curve for each stress vector. -/
theorem row_sum_hasDerivAt (row : I → W →L[ℝ] ℝ)
    (f : I → ℝ → E) (v : I → E)
    (hf : ∀ i, HasDerivAt (f i) (v i) 0) :
    HasDerivAt (fun t => ∑ i, (row i).smulRight (f i t))
      (∑ i, (row i).smulRight (v i)) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  exact (ContinuousLinearMap.smulRightL ℝ W E (row i)).hasFDerivAt.comp_hasDerivAt 0 (hf i)

variable [FiniteDimensional ℝ W]

/-- Near the base point, the graph parameterizes precisely the kernel of
the actual operator curve. The totalized graph away from its valid chart is
not used as a substitute for that kernel. -/
theorem eventually_kernel_graph_range_eq
    (B : W →L[ℝ] E) (hB : Function.Surjective B)
    (C : ℝ → W →L[ℝ] E) (hC : ContinuousAt C 0) (hC₀ : C 0 = B) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (supportedKernelParametrization B hB (C t)).range = (C t).ker := by
  let R : (W →L[ℝ] E) →L[ℝ] (B.kerᗮ →L[ℝ] B.kerᗮ) :=
    supportedKernelRightBlock.comp (supportedRankKernelChartOperator B hB)
  have hbase : (R (C 0)).IsInvertible := by
    rw [hC₀]
    exact ⟨ContinuousLinearEquiv.refl ℝ B.kerᗮ,
      (supportedRankKernelChartOperator_right B hB).symm⟩
  have hnear := (R.continuous.continuousAt.comp hC)
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hbase)
  filter_upwards [hnear] with t ht
  obtain ⟨e, he⟩ := ht
  exact supportedKernelParametrization_range B hB (C t) e he.symm

/-- Every kernel-graph velocity is realized by one actual smooth fixed-energy
coefficient path, together with arbitrary second readings. This is a statement
at one mark; producing a supported smooth family over the slow base is a
separate obligation. -/
theorem exists_fixedEnergy_kernel_graph_path
    (row : I → W →L[ℝ] ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hfloor : ∀ w, κ * ‖w‖ ^ 2 ≤ ∑ i, (row i w) ^ 2)
    (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (R : I → ℝ) (hR : ∀ i, 0 < R i)
    (hA : ∀ i, (∑ a : Fin 4, ‖A i (EuclideanSpace.single a 1)‖ ^ 2) = (R i) ^ 2)
    (r : I → Fin 2 → EuclideanSpace ℝ (Fin 4))
    (hlin : ∀ i, LinearIndependent ℝ (r i)) (hr : ∀ i, 3 ≤ Module.finrank ℝ (A i).range)
    (honto : Function.Surjective (markedCompression row A (fun i => r i 0)))
    (Y : (markedCompression row A (fun i => r i 0)).ker →L[ℝ]
      (markedCompression row A (fun i => r i 0)).kerᗮ)
    (second : I → E) :
    ∃ P : I → ℝ → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      (∀ i, P i 0 = A i) ∧
      (∀ i t, (∑ a : Fin 4, ‖P i t (EuclideanSpace.single a 1)‖ ^ 2) = (R i) ^ 2) ∧
      (∀ i u (n : WithTop ℕ∞), ContDiff ℝ n (fun t => P i t u)) ∧
      HasDerivAt (fun t => supportedRankKernelGraph
        (markedCompression row A (fun i => r i 0)) honto
        (markedCompression row (fun i => P i t) (fun i => r i 0))) Y 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), (supportedKernelParametrization
        (markedCompression row A (fun i => r i 0)) honto
        (markedCompression row (fun i => P i t) (fun i => r i 0))).range =
        (markedCompression row (fun i => P i t) (fun i => r i 0)).ker) ∧
      ∀ i, HasDerivAt (fun t => P i t (r i 1)) (second i) 0 := by
  let B := markedCompression row A (fun i => r i 0)
  have hsur : Function.Surjective (supportedRankKernelGraphDerivative B honto) := by
    simpa only [(supportedRankKernelGraph_hasFDerivAt B honto).fderiv] using
      supportedKernelGraph_fderiv_surjective B honto
  obtain ⟨Δ, hΔ⟩ := hsur Y
  obtain ⟨H, htan, hfirst, hsecond⟩ := exists_compression_tangent_of_gram_floor
    (fun i => (row i).toLinearMap) κ hκ hfloor A r hlin hr Δ.toLinearMap second
  let P := fun i => coefficientSpherePath (R i) (A i) (H i)
  let C := fun t => markedCompression row (fun i => P i t) (fun i => r i 0)
  have hzero (i : I) : P i 0 = A i := coefficientSpherePath_zero (hR i) _ _
  have hC₀ : C 0 = B := by simp only [C, B, hzero]
  have hsum : (∑ i, (row i).smulRight (H i (r i 0))) = Δ := by
    ext w
    simpa only [sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe] using hfirst w
  have hderiv : HasDerivAt C Δ 0 := by
    rw [← hsum]
    exact row_sum_hasDerivAt row (fun i t => P i t (r i 0)) (fun i => H i (r i 0))
      (fun i => coefficientSpherePath_hasDerivAt (hR i) _ _ _)
  refine ⟨P, hzero, ?_, fun i u n => coefficientSpherePath_contDiff_apply (hR i) _ _ u n,
    ?_, eventually_kernel_graph_range_eq B honto C hderiv.continuousAt hC₀, ?_⟩
  · intro i t
    apply coefficientSpherePath_energy (hR i) _ _ (hA i) _ t
    change (∑ a, ⟪A i (EuclideanSpace.basisFun (Fin 4) ℝ a),
      H i (EuclideanSpace.basisFun (Fin 4) ℝ a)⟫_ℝ) = 0
    simpa only [EuclideanSpace.basisFun_apply] using htan i
  · rw [← hΔ]
    have hout : HasFDerivAt (supportedRankKernelGraph B honto)
        (supportedRankKernelGraphDerivative B honto) (C 0) := by
      rw [hC₀]
      exact supportedRankKernelGraph_hasFDerivAt B honto
    change HasDerivAt ((supportedRankKernelGraph B honto) ∘ C)
      (supportedRankKernelGraphDerivative B honto Δ) 0
    exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (f := C)
      (l := supportedRankKernelGraph B honto)
      (l' := supportedRankKernelGraphDerivative B honto) 0 hout hderiv
  · intro i
    rw [← hsecond i]
    exact coefficientSpherePath_hasDerivAt (hR i) _ _ _

#print axioms row_sum_hasDerivAt
#print axioms eventually_kernel_graph_range_eq
#print axioms exists_fixedEnergy_kernel_graph_path

end CriticalEmbedding.Stress
