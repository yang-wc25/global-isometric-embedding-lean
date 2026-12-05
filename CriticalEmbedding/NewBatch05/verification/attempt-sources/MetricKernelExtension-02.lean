import CriticalEmbedding.Foundations.Phase1.BundleMetricProjection
import CriticalEmbedding.Foundations.Phase1.KernelLift
import CriticalEmbedding.Foundations.Phase1.ModelTransport
import CriticalEmbedding.Foundations.Phase1.BundleHomOperations

/-! # Extend the same kernel map using its prescribed metric projection -/

noncomputable section

open Bundle Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch05

open Phase1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {EB HB B F W G : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V D E : B → Type*}
  [∀ z, NormedAddCommGroup (V z)] [∀ z, NormedSpace ℝ (V z)]
  [∀ z, NormedAddCommGroup (D z)] [∀ z, NormedSpace ℝ (D z)]
  [∀ z, TopologicalSpace (E z)] [∀ z, AddCommGroup (E z)]
  [∀ z, Module ℝ (E z)] [∀ z, IsTopologicalAddGroup (E z)]
  [∀ z, ContinuousSMul ℝ (E z)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [TopologicalSpace (TotalSpace W D)] [FiberBundle W D] [VectorBundle ℝ W D]
  [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℝ G E]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ W D I]

local notation "Q" => EuclideanSpace ℝ
  (Fin (Module.finrank ℝ F - Module.finrank ℝ W))

/-- The prescribed metric projection extends the same smooth kernel map to the
ambient bundle, with its exact restriction and restricted surjectivity retained. -/
theorem smooth_metric_kernel_extension
    (g : ContMDiffRiemannianMetric I ∞ F V)
    (H : (z : B) → V z →L[ℝ] D z)
    (hH : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] W)) ∞
      (fun z => TotalSpace.mk' (F →L[ℝ] W) z (H z)))
    (ho : ∀ z, Function.Surjective (H z)) :
    let a := euclideanModelPrebundle
      (bundleKernelPrebundle F W I V D H hH ho)
    letI : TopologicalSpace (TotalSpace Q (fun z => (H z).ker)) := a.totalSpaceTopology
    letI : FiberBundle Q (fun z => (H z).ker) := a.toFiberBundle
    letI : VectorBundle ℝ Q (fun z => (H z).ker) := a.toVectorBundle
    let P (z : B) : V z →L[ℝ] (H z).ker :=
      (bundleMetricProjection g W H z).codRestrict (H z).ker
        (bundleMetricProjection_mem g W H z (ho z))
    ∀ T : (z : B) → (H z).ker →L[ℝ] E z,
      ContMDiff I (I.prod 𝓘(ℝ, Q →L[ℝ] G)) ∞
        (fun z => TotalSpace.mk' (Q →L[ℝ] G) z (T z)) →
      let A (z : B) : V z →L[ℝ] E z := (T z).comp (P z)
      ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
        (fun z => TotalSpace.mk' (F →L[ℝ] G) z (A z)) ∧
      (∀ z, (A z).comp (H z).ker.subtypeL = T z) ∧
      (∀ (z : B) (v : V z) (w : (H z).ker),
        g.inner z (v - (P z v : V z)) (w : V z) = 0) ∧
      ((∀ z, Function.Surjective (T z)) →
        ∀ z, Function.Surjective ((A z).toLinearMap.domRestrict (H z).ker)) := by
  let a₀ := bundleKernelPrebundle F W I V D H hH ho
  let a := euclideanModelPrebundle a₀
  let _ : TopologicalSpace (TotalSpace Q (fun z => (H z).ker)) := a.totalSpaceTopology
  let _ : FiberBundle Q (fun z => (H z).ker) := a.toFiberBundle
  let _ : VectorBundle ℝ Q (fun z => (H z).ker) := a.toVectorBundle
  let P (z : B) : V z →L[ℝ] (H z).ker :=
    (bundleMetricProjection g W H z).codRestrict (H z).ker
      (bundleMetricProjection_mem g W H z (ho z))
  dsimp only
  intro T hT
  let A (z : B) : V z →L[ℝ] E z := (T z).comp (P z)
  have hP₀ :
      letI : TopologicalSpace (TotalSpace (KernelAtlasModel F W) (fun z => (H z).ker)) :=
        a₀.totalSpaceTopology
      letI : FiberBundle (KernelAtlasModel F W) (fun z => (H z).ker) := a₀.toFiberBundle
      letI : VectorBundle ℝ (KernelAtlasModel F W) (fun z => (H z).ker) := a₀.toVectorBundle
      ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] KernelAtlasModel F W)) ∞
        (fun z => TotalSpace.mk' (F →L[ℝ] KernelAtlasModel F W) z (P z)) :=
    bundleKernelCodRestrict_contMDiff I F W V D H hH ho F V
      (bundleMetricProjection g W H)
      (fun z => bundleMetricProjection_mem g W H z (ho z))
      (contMDiff_bundleMetricProjection g W H hH ho)
  have hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] Q)) ∞
      (fun z => TotalSpace.mk' (F →L[ℝ] Q) z (P z)) :=
    recoord_hom_target_contMDiff (W := F) (U := V) I a₀ (kernelModelEuclidean _) P hP₀
  have hrestriction (z : B) : (A z).comp (H z).ker.subtypeL = T z := by
    apply ContinuousLinearMap.ext
    intro w
    change T z (P z (w : V z)) = T z w
    congr 1
    apply Subtype.ext
    exact bundleMetricProjection_of_mem g W H z w w.property
  refine ⟨contMDiff_bundle_comp (S := F) (T := Q) (U := G) P T hP hT,
    hrestriction, ?_, ?_⟩
  · intro z v w
    exact bundleMetricProjection_orthogonal g W H z v w w.property
  · intro honto z y
    obtain ⟨w, hw⟩ := honto z y
    refine ⟨w, ?_⟩
    exact (congrArg (fun L : (H z).ker →L[ℝ] E z => L w) (hrestriction z)).trans hw

#print axioms smooth_metric_kernel_extension

end CriticalEmbedding.NewBatch05
