import CriticalEmbedding.NewBatch05.SmoothBundleIsomorphism
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Smoothing with an independently prescribed target metric

The target's original norm need not induce the supplied metric. The
official metric-induced instances retain the original topology and bundle
atlas. The existing convex-selection theorem is used once, and the
conclusions concern the original actual Hom and total spaces.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff

namespace CriticalEmbedding.NewBatch05

set_option autoImplicit false

variable {G H B F K : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace H] {I : ModelWithCorners ℝ G H}
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [T2Space B] [CompactSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {U W : B → Type*}
  [∀ x, NormedAddCommGroup (U x)] [∀ x, NormedSpace ℝ (U x)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, NormedSpace ℝ (W x)]
  [TopologicalSpace (TotalSpace F U)] [FiberBundle F U] [VectorBundle ℝ F U]
  [TopologicalSpace (TotalSpace K W)] [FiberBundle K W] [VectorBundle ℝ K W]
  [ContMDiffVectorBundle ∞ F U I] [ContMDiffVectorBundle ∞ K W I]

set_option backward.isDefEq.respectTransparency false in
/-- Smooth a continuous bundle equivalence using the independently given
continuous target metric. Both smooth Hom sections refer to the original
bundle atlases; positivity is stated in that same prescribed metric. -/
theorem exists_smooth_bundle_isomorphism_of_metric
    (g : ContinuousRiemannianMetric K W)
    (A : (x : B) → U x ≃L[ℝ] W x)
    (hA : Continuous (fun z : TotalSpace F U =>
      TotalSpace.mk' K z.proj (A z.proj z.snd))) :
    ∃ S : (x : B) → U x ≃L[ℝ] W x,
      ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] K)) ∞
        (fun x => TotalSpace.mk' (F →L[ℝ] K) x (S x).toContinuousLinearMap) ∧
      ContMDiff I (I.prod 𝓘(ℝ, K →L[ℝ] F)) ∞
        (fun x => TotalSpace.mk' (K →L[ℝ] F) x (S x).symm.toContinuousLinearMap) ∧
      ∀ x v, v ≠ 0 → 0 < g.inner x (A x v) (S x v) := by
  letI : RiemannianBundle W := ⟨g.toRiemannianMetric⟩
  letI : ∀ x, NormedAddCommGroup (W x) := fun x =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := W) x
  letI : ∀ x, InnerProductSpace ℝ (W x) := fun x =>
    Bundle.instInnerProductSpaceReal (E := W) x
  letI : IsContinuousRiemannianBundle K W :=
    ⟨⟨g.inner, g.continuous, fun _ _ _ => rfl⟩⟩
  obtain ⟨S, hS, hSi, hp⟩ := exists_smooth_bundle_isomorphism_of_continuous
    (I := I) (F := F) (K := K) A hA
  exact ⟨S, hS, hSi, hp⟩

/-- The same selected smooth fiber equivalence and its inverse give a
genuine diffeomorphism of the two original total spaces. -/
theorem exists_smooth_bundle_diffeomorph_of_metric
    (g : ContinuousRiemannianMetric K W)
    (A : (x : B) → U x ≃L[ℝ] W x)
    (hA : Continuous (fun z : TotalSpace F U =>
      TotalSpace.mk' K z.proj (A z.proj z.snd))) :
    ∃ S : (x : B) → U x ≃L[ℝ] W x,
      ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] K)) ∞
        (fun x => TotalSpace.mk' (F →L[ℝ] K) x (S x).toContinuousLinearMap) ∧
      ContMDiff I (I.prod 𝓘(ℝ, K →L[ℝ] F)) ∞
        (fun x => TotalSpace.mk' (K →L[ℝ] F) x (S x).symm.toContinuousLinearMap) ∧
      (∀ x v, v ≠ 0 → 0 < g.inner x (A x v) (S x v)) ∧
      ∃ Ψ : Diffeomorph (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, K))
          (TotalSpace F U) (TotalSpace K W) ∞,
        (∀ z, Ψ z = TotalSpace.mk' K z.proj (S z.proj z.snd)) ∧
        ∀ z, Ψ.symm z = TotalSpace.mk' F z.proj ((S z.proj).symm z.snd) := by
  obtain ⟨S, hS, hSi, hp⟩ := exists_smooth_bundle_isomorphism_of_metric
    (I := I) (F := F) (K := K) g A hA
  have hf : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, K)) ∞
      (fun z : TotalSpace F U => TotalSpace.mk' K z.proj (S z.proj z.snd)) :=
    (hS.comp (contMDiff_proj U)).clm_bundle_apply (F₁ := F) (F₂ := K) contMDiff_id
  have hi : ContMDiff (I.prod 𝓘(ℝ, K)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace K W => TotalSpace.mk' F z.proj ((S z.proj).symm z.snd)) :=
    (hSi.comp (contMDiff_proj W)).clm_bundle_apply (F₁ := K) (F₂ := F) contMDiff_id
  let Ψ : Diffeomorph (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, K))
      (TotalSpace F U) (TotalSpace K W) ∞ := {
    toFun := fun z => ⟨z.proj, S z.proj z.snd⟩
    invFun := fun z => ⟨z.proj, (S z.proj).symm z.snd⟩
    left_inv := fun z => congrArg (TotalSpace.mk' F z.proj)
      ((S z.proj).symm_apply_apply z.snd)
    right_inv := fun z => congrArg (TotalSpace.mk' K z.proj)
      ((S z.proj).apply_symm_apply z.snd)
    contMDiff_toFun := hf
    contMDiff_invFun := hi }
  exact ⟨S, hS, hSi, hp, Ψ, fun _ => rfl, fun _ => rfl⟩

#print axioms exists_smooth_bundle_isomorphism_of_metric
#print axioms exists_smooth_bundle_diffeomorph_of_metric

end CriticalEmbedding.NewBatch05
