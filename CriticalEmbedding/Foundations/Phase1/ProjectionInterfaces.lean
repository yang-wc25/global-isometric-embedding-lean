import GlobalEmbedding.Paper.SmoothFrameNormalProjection
import GlobalEmbedding.Paper.SupportedKernelRadicalClosed

/-!
# Smooth kernel projections in fixed Hilbert coordinates

TeX 25, 772–775, 1939 and 2514–2527 use the actual orthogonal projection
onto a row kernel. On a chart with fixed fiber inner products, a smooth
surjective row family yields a smooth projection on that chart.
-/

noncomputable section
open scoped ContDiff

namespace CriticalEmbedding.Phase1

/-- A family of surjective operators between finite-dimensional real inner
product spaces has a kernel projection of the same differentiability class.
Surjectivity and smoothness are required only on the parameter set `s`. -/
theorem contDiffOn_kernel_starProjection
    {X S W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {k : ℕ∞ω} {s : Set X} (B : X → S →L[ℝ] W) (hB : ContDiffOn ℝ k B s)
    (honto : ∀ x ∈ s, Function.Surjective (B x)) :
    ContDiffOn ℝ k (fun x ↦ (B x).ker.starProjection) s := by
  let adj : (S →L[ℝ] W) →L[ℝ] (W →L[ℝ] S) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := S) (F := W)).toContinuousLinearEquiv.toContinuousLinearMap
  have hAdj : ContDiffOn ℝ k (fun x ↦ (B x).adjoint) s :=
    adj.contDiff.comp_contDiffOn hB
  have hProj := GlobalEmbedding.Paper.smooth_frame_normal_projection
    (fun x ↦ (B x).adjoint) hAdj
    (fun x hx ↦ GlobalEmbedding.Paper.supportedKernel_adjoint_injective (B x) (honto x hx))
  simpa only [ContinuousLinearMap.orthogonal_range, ContinuousLinearMap.adjoint_adjoint] using hProj

section Overlap

variable {S S' W W' : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]
  [SeminormedAddCommGroup W'] [NormedSpace ℝ W']

/-- Intertwining the row maps transports their kernels when the change on
the row values is injective. -/
theorem map_kernel_of_intertwining (e : S ≃ₗᵢ[ℝ] S') (c : W →ₗ[ℝ] W')
    (hc : Function.Injective c) (B : S →L[ℝ] W) (B' : S' →L[ℝ] W')
    (hcomm : ∀ v, B' (e v) = c (B v)) :
    B.ker.map e.toLinearEquiv.toLinearMap = B'.ker := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    change B v = 0 at hv
    change B' (e v) = 0
    rw [hcomm, hv, map_zero]
  · intro hy
    obtain ⟨v, rfl⟩ := e.surjective y
    refine ⟨v, ?_, rfl⟩
    change B v = 0
    apply hc
    rw [← hcomm v, map_zero]
    exact hy

/-- TeX 25 and 2514–2516. In isometric representations of the stress
fiber, the actual orthogonal kernel projections agree on an overlap. -/
theorem kernel_starProjection_intertwines [FiniteDimensional ℝ S] [FiniteDimensional ℝ S']
    (e : S ≃ₗᵢ[ℝ] S') (c : W →ₗ[ℝ] W') (hc : Function.Injective c)
    (B : S →L[ℝ] W) (B' : S' →L[ℝ] W') (hcomm : ∀ v, B' (e v) = c (B v)) (v : S) :
    e (B.ker.starProjection v) = B'.ker.starProjection (e v) := by
  have hker := map_kernel_of_intertwining e c hc B B' hcomm
  simpa only [e.symm_apply_apply, hker] using
    (Submodule.starProjection_map_apply e B.ker (e v)).symm

end Overlap

end CriticalEmbedding.Phase1
