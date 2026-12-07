import CriticalEmbedding.Stress.ReferenceNormalSphereFamily
import CriticalEmbedding.Stress.KernelGraphDifferential

open Manifold GlobalEmbedding.Paper
open scoped InnerProductSpace BigOperators Topology

namespace CriticalEmbedding.Stress

universe u v w z uW uι

variable {E : Type u} {H : Type v} {M : Type w} {T : Type z}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type uW} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type uι} [Fintype ι] {N : ℕ}

local notation "D₄" => EuclideanSpace ℝ (Fin 4)

private theorem kernelGraph_curve_of_hasDerivAt
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : W →L[ℝ] V) (hB : Function.Surjective B) (C : ℝ → W →L[ℝ] V)
    (Δ : W →L[ℝ] V) (hzero : C 0 = B) (h : HasDerivAt C Δ 0) :
    HasDerivAt ((supportedRankKernelGraph B hB) ∘ C)
      (supportedRankKernelGraphDerivative B hB Δ) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (supportedKernelParametrization B hB (C t)).range = (C t).ker := by
  have hout : HasFDerivAt (supportedRankKernelGraph B hB)
      (supportedRankKernelGraphDerivative B hB) (C 0) := by
    rw [hzero]
    exact supportedRankKernelGraph_hasFDerivAt B hB
  refine ⟨?_, eventually_kernel_graph_range_eq B hB C h.hasFDerivAt.continuousAt hzero⟩
  exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (f := C) (l := supportedRankKernelGraph B hB)
    (l' := supportedRankKernelGraphDerivative B hB) 0 hout h

set_option maxHeartbeats 800000 in
/-- At one mark, one tuple of ambient four-column parameters realizes both the
prescribed velocity of the actual kernel graph and every second reading. -/
theorem referenceNormalSphereSpray_realizes_kernelGraphVelocity
    (f : M → EuclideanSpace ℝ (Fin N)) (π : T → M) (R χ : ι → T → ℝ)
    (A : ι → T → D₄ →L[ℝ] EuclideanSpace ℝ (Fin N)) (y : T)
    (hn : ∀ i u, A i y u ∈ normalSpace (I := I) f (π y))
    (hR : ∀ i, 0 < R i y) (hχ : ∀ i, χ i y = 1)
    (row : ι → W →L[ℝ] ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hfloor : ∀ w, κ * ‖w‖ ^ 2 ≤ ∑ i, (row i w) ^ 2)
    (r : ι → Fin 2 → D₄) (hlin : ∀ i, LinearIndependent ℝ (r i)) :
    let S := normalSpace (I := I) f (π y)
    let A₀ : ι → D₄ →ₗ[ℝ] S := fun i ↦ ((A i y).codRestrict S (hn i)).toLinearMap
    let P : (ι → D₄ →L[ℝ] EuclideanSpace ℝ (Fin N)) → ℝ → ι → D₄ →ₗ[ℝ] S :=
      fun a t i ↦
        (referenceNormalSphereSpray (I := I) f π (R i) (χ i) (A i) (t • a i) 1 y).codRestrict
          S (referenceNormalSphereSpray_normal (I := I) f π (R i) (χ i) (A i) (t • a i) 1 y (hn i))
    let B := markedCompression row A₀ (fun i ↦ r i 0)
    let C := fun a t ↦ markedCompression row (P a t) (fun i ↦ r i 0)
    ∀ (_hr : ∀ i, 3 ≤ Module.finrank ℝ (A₀ i).range) (honto : Function.Surjective B)
      (velocity : B.ker →L[ℝ] B.kerᗮ) (second : ι → S),
      ∃ a : ι → D₄ →L[ℝ] EuclideanSpace ℝ (Fin N),
        C a 0 = B ∧
        HasDerivAt (fun t ↦ supportedRankKernelGraph B honto (C a t)) velocity 0 ∧
        (∀ᶠ t in 𝓝 (0 : ℝ),
          (supportedKernelParametrization B honto (C a t)).range = (C a t).ker) ∧
        ∀ i, HasDerivAt (fun t ↦ P a t i (r i 1)) (second i) 0 := by
  classical
  intro S A₀ P B C hr honto velocity second
  have hsur : Function.Surjective (supportedRankKernelGraphDerivative B honto) := by
    simpa only [(supportedRankKernelGraph_hasFDerivAt B honto).fderiv] using
      supportedKernelGraph_fderiv_surjective B honto
  obtain ⟨Δ, hΔ⟩ := hsur velocity
  obtain ⟨H', htan, hfirst, hsecond⟩ := exists_compression_tangent_of_gram_floor
    (fun i ↦ (row i).toLinearMap) κ hκ hfloor A₀ r hlin hr Δ.toLinearMap second

  let K : ι → D₄ →L[ℝ] S := fun i ↦ (H' i).toContinuousLinearMap
  let a : ι → D₄ →L[ℝ] EuclideanSpace ℝ (Fin N) := fun i ↦ S.subtypeL.comp (K i)
  have hK (i : ι) : (K i).toLinearMap = H' i :=
    LinearMap.coe_toContinuousLinearMap (H' i)
  have hrad (i : ι) :
      coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A₀ i) (K i).toLinearMap = 0 := by
    rw [hK]
    change (∑ j : Fin 4, ⟪A₀ i (EuclideanSpace.basisFun (Fin 4) ℝ j),
      H' i (EuclideanSpace.basisFun (Fin 4) ℝ j)⟫_ℝ) = 0
    simpa only [EuclideanSpace.basisFun_apply] using htan i
  have hpath (i : ι) (t : ℝ) :
      P a t i = coefficientSpherePath (R i y) (A₀ i) (H' i) t := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    have h := referenceNormalSphereSpray_eq_coefficientSpherePath (I := I)
      f π (R i) (χ i) (A i) y (hχ i) (hn i) (K i) (hrad i) t u
    rw [hK i] at h
    exact h

  have hzero (i : ι) : P a 0 i = A₀ i := (hpath i 0).trans (coefficientSpherePath_zero (hR i) _ _)
  have hC₀ : C a 0 = B := by
    have htable : P a 0 = A₀ := funext hzero
    change markedCompression row (P a 0) (fun i ↦ r i 0) =
      markedCompression row A₀ (fun i ↦ r i 0)
    rw [htable]
  have hsum : (∑ i, (row i).smulRight (H' i (r i 0))) = Δ := by
    apply ContinuousLinearMap.ext
    intro w
    simpa only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_coe]
      using hfirst w
  have hreading (i : ι) (u : D₄) : HasDerivAt (fun t ↦ P a t i u) (H' i u) 0 := by
    simpa only [hpath] using coefficientSpherePath_hasDerivAt (hR i) (A₀ i) (H' i) u
  have hderiv : HasDerivAt (C a) Δ 0 := by
    rw [← hsum]
    exact row_sum_hasDerivAt row (fun i t ↦ P a t i (r i 0)) (fun i ↦ H' i (r i 0))
      (fun i ↦ hreading i (r i 0))

  obtain ⟨hgraph, hnear⟩ := kernelGraph_curve_of_hasDerivAt B honto (C a) Δ hC₀ hderiv
  refine ⟨a, hC₀, ?_, hnear, ?_⟩
  · rw [← hΔ]
    exact hgraph
  · intro i
    rw [← hsecond i]
    exact hreading i (r i 1)

end CriticalEmbedding.Stress
