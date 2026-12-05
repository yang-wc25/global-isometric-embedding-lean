import CriticalEmbedding.Foundations.Target
import CriticalEmbedding.NewBatch10.StableSplitAlgebra
import CriticalEmbedding.NewBatch10.SmoothTwoFrame
import CriticalEmbedding.NewBatch10.TwoNormalProjection

/-!
# A non-isometric stable tangent splitting gives actual orthogonal data

The input is one smooth tangent family with two transverse smooth columns in
the original ambient space. Gram–Schmidt changes the columns without changing
their span. Projecting the tangent family to their common orthogonal complement
preserves injectivity because its image is transverse to that same span.

The projection is not asserted to preserve the input Gram form. Its purpose is
to produce the formal tangent monomorphism used before the isometric iteration.
-/

noncomputable section
open Manifold Bundle
open scoped ContDiff

namespace CriticalEmbedding.NewBatch10

/-- Produce the orthogonal input for B02's actual line cancellations from an
arbitrary smooth stable injection, without an isometric trivialization premise. -/
theorem exists_smooth_transverse_tangent_data
    {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (s₁ s₂ : M → E N)
    (hs₁ : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ s₁)
    (hs₂ : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ s₂)
    (A : (x : M) → TangentSpace 𝓘(ℝ, E n) x →L[ℝ] E N)
    (hA : ContMDiff (𝓘(ℝ, E n)).tangent 𝓘(ℝ, E N) ∞
      (fun z : TangentBundle 𝓘(ℝ, E n) M ↦ A z.1 z.2))
    (hJ : ∀ x, Function.Injective (jointStableMap (A x).toLinearMap (s₁ x) (s₂ x))) :
    ∃ (a b : M → E N)
      (A' : (x : M) → TangentSpace 𝓘(ℝ, E n) x →L[ℝ] E N),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ a ∧
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ b ∧
      (∀ x, ‖a x‖ = 1 ∧ ‖b x‖ = 1 ∧ inner ℝ (a x) (b x) = 0) ∧
      (∀ x, Submodule.span ℝ {s₁ x, s₂ x} = Submodule.span ℝ {a x, b x}) ∧
      ContMDiff (𝓘(ℝ, E n)).tangent 𝓘(ℝ, E N) ∞
        (fun z : TangentBundle 𝓘(ℝ, E n) M ↦ A' z.1 z.2) ∧
      (∀ x, A' x = (twoNormalProjection (a x) (b x)).comp (A x)) ∧
      (∀ x, Function.Injective (A' x)) ∧
      (∀ x v, inner ℝ (a x) (A' x v) = 0 ∧ inner ℝ (b x) (A' x v) = 0) := by
  have hind (x : M) : LinearIndependent ℝ ![s₁ x, s₂ x] :=
    jointStableMap_columns_independent (A x).toLinearMap (s₁ x) (s₂ x) (hJ x)
  obtain ⟨a, b, ha, hb, hunit, hspan⟩ :=
    exists_smooth_orthonormal_twoFrame s₁ s₂ hs₁ hs₂ hind
  let A' (x : M) := (twoNormalProjection (a x) (b x)).comp (A x)
  have hp : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N →L[ℝ] E N) ∞
      (fun x ↦ twoNormalProjection (a x) (b x)) :=
    contMDiff_twoNormalProjection a b ha hb
  refine ⟨a, b, A', ha, hb, hunit, hspan, ?_, fun _ ↦ rfl, ?_, ?_⟩
  · exact (hp.comp (contMDiff_proj (TangentSpace 𝓘(ℝ, E n)))).clm_apply hA
  · intro x
    apply twoNormalProjection_comp_injective (a x) (b x)
      (hunit x).1 (hunit x).2.1 (hunit x).2.2 (A x).toLinearMap
      (jointStableMap_left_injective (A x).toLinearMap (s₁ x) (s₂ x) (hJ x))
    have htrans := jointStableMap_transverse (A x).toLinearMap (s₁ x) (s₂ x) (hJ x)
    simpa only [hspan x, Submodule.span_insert] using htrans
  · intro x v
    have hv : A' x v ∈ (ℝ ∙ a x)ᗮ ⊓ (ℝ ∙ b x)ᗮ := by
      rw [← twoNormalProjection_range (a x) (b x)
        (hunit x).1 (hunit x).2.1 (hunit x).2.2]
      exact LinearMap.mem_range_self _ (A x v)
    exact ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv.1,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv.2⟩

end CriticalEmbedding.NewBatch10
