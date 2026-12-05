import CriticalEmbedding.NewBatch05.ElectedLineCancellation
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

noncomputable section
open Bundle
open scoped Manifold ContDiff

namespace CriticalEmbedding.NewBatch05.PrivateVerification

variable {G H A S F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {I : ModelWithCorners ℝ G H} [TopologicalSpace A] [ChartedSpace H A]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U E : A → Type*}
  [∀ a, NormedAddCommGroup (U a)] [∀ a, NormedSpace ℝ (U a)]
  [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)]
  [TopologicalSpace (TotalSpace S U)] [FiberBundle S U] [VectorBundle ℝ S U]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

set_option backward.isDefEq.respectTransparency false in
theorem stable_equivalence_with_independent_metrics
    (gU : ContMDiffRiemannianMetric I ∞ S U) (gE : ContMDiffRiemannianMetric I ∞ F E)
    (J : (a : A) → (U a × ℝ) ≃L[ℝ] E a)
    (hJ : Continuous (fun z : TotalSpace (S × ℝ) (U ×ᵇ Bundle.Trivial A ℝ) =>
      TotalSpace.mk' F z.proj (J z.proj z.snd)))
    (hJi : Continuous (fun z : TotalSpace F E => TotalSpace.mk' (S × ℝ)
      (E := U ×ᵇ Bundle.Trivial A ℝ) z.proj ((J z.proj).symm z.snd))) :
    letI : RiemannianBundle U := ⟨gU.toRiemannianMetric⟩
    letI : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
    letI : ∀ a, NormedAddCommGroup (U a) := fun a =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := U) a
    letI : ∀ a, NormedAddCommGroup (E a) := fun a =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := E) a
    letI : ∀ a, InnerProductSpace ℝ (U a) := fun a => Bundle.instInnerProductSpaceReal (E := U) a
    letI : ∀ a, InnerProductSpace ℝ (E a) := fun a => Bundle.instInnerProductSpaceReal (E := E) a
    IsContMDiffRiemannianBundle I ∞ S U ∧ IsContMDiffRiemannianBundle I ∞ F E ∧
    ∃ K : (a : A) → (U a × ℝ) ≃L[ℝ] E a,
      (∀ a v, K a v = J a v) ∧
      (∀ a v, (K a).symm v = (J a).symm v) ∧
      Continuous (fun z : TotalSpace (S × ℝ) (U ×ᵇ Bundle.Trivial A ℝ) =>
        TotalSpace.mk' F z.proj (K z.proj z.snd)) ∧
      Continuous (fun z : TotalSpace F E => TotalSpace.mk' (S × ℝ)
        (E := U ×ᵇ Bundle.Trivial A ℝ) z.proj ((K z.proj).symm z.snd)) := by
  let : RiemannianBundle U := ⟨gU.toRiemannianMetric⟩
  let : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
  let : ∀ a, NormedAddCommGroup (U a) := fun a =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := U) a
  let : ∀ a, NormedAddCommGroup (E a) := fun a =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := E) a
  let : ∀ a, InnerProductSpace ℝ (U a) := fun a => Bundle.instInnerProductSpaceReal (E := U) a
  let : ∀ a, InnerProductSpace ℝ (E a) := fun a => Bundle.instInnerProductSpaceReal (E := E) a
  exact ⟨⟨gU.inner, gU.contMDiff, fun _ _ _ => rfl⟩,
    ⟨gE.inner, gE.contMDiff, fun _ _ _ => rfl⟩, J, fun _ _ => rfl, fun _ _ => rfl, hJ, hJi⟩

#print axioms stable_equivalence_with_independent_metrics
end CriticalEmbedding.NewBatch05.PrivateVerification
