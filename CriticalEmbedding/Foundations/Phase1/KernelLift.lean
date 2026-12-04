import CriticalEmbedding.Foundations.Phase1.KernelSubbundle

/-!
# Smooth restriction of the target of a bundle morphism to the actual kernel

A smooth morphism landing pointwise in the kernel is smooth as a morphism
to the constructed kernel bundle. In each kernel chart its coordinates are
obtained by applying the fixed graph-coordinate operator to the ambient
coordinates. No choice of frame outside the chart occurs in this argument.
-/

noncomputable section
open Bundle Manifold Set Topology
open scoped ContDiff

namespace CriticalEmbedding.Phase1

variable {EB HB M : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [TopologicalSpace M] [ChartedSpace HB M]
  (I : ModelWithCorners ℝ EB HB)
  (S W : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (V T : M → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, NormedAddCommGroup (T x)] [∀ x, NormedSpace ℝ (T x)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace W T)] [FiberBundle W T] [VectorBundle ℝ W T]
  [ContMDiffVectorBundle ∞ S V I] [ContMDiffVectorBundle ∞ W T I]
  (L : ∀ x, V x →L[ℝ] T x)
  (hL : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
    (fun x ↦ TotalSpace.mk' (S →L[ℝ] W) x (L x)))
  (honto : ∀ x, Function.Surjective (L x))
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (U : M → Type*) [∀ x, NormedAddCommGroup (U x)] [∀ x, NormedSpace ℝ (U x)]
  [TopologicalSpace (TotalSpace F U)] [FiberBundle F U] [VectorBundle ℝ F U]
  [ContMDiffVectorBundle ∞ F U I]
  (A : ∀ x, U x →L[ℝ] V x) (hker : ∀ x u, A x u ∈ (L x).ker)

local notation "Kₘ" => KernelAtlasModel S W
local notation "𝒜" => bundleKernelPrebundle S W I V T L hL honto
local notation "𝒞" => bundleKernelChart S W I V T L hL

/-- The literal codomain restriction, read in a kernel chart and any ordinary
source chart centered at the same point. -/
theorem bundleKernelCodRestrict_inCoordinates (i x : M)
    (hu : x ∈ (trivializationAt F U i).baseSet) (hk : x ∈ (𝒞 i (honto i)).domain) :
    letI := (𝒜).totalSpaceTopology
    letI := (𝒜).toFiberBundle
    letI := (𝒜).toVectorBundle
    ContinuousLinearMap.inCoordinates F U Kₘ (fun y ↦ (L y).ker) i x i x
        ((A x).codRestrict (L x).ker (hker x)) =
      (𝒞 i (honto i)).coordinates.comp
        (ContinuousLinearMap.inCoordinates F U S V i x i x (A x)) := by
  letI := (𝒜).totalSpaceTopology
  letI := (𝒜).toFiberBundle
  letI := (𝒜).toVectorBundle
  let c := 𝒞 i (honto i)
  let e := trivializationAt Kₘ (fun y ↦ (L y).ker) i
  have he : x ∈ e.baseSet := hk
  have hs : x ∈ (trivializationAt S V i).baseSet := (c.withinCharts hk).1
  have hforward (v : (L x).ker) :
      e.continuousLinearEquivAt ℝ x he v = (c.fiberEquiv x hk).symm v := by
    apply (e.continuousLinearEquivAt ℝ x he).symm.injective
    rw [ContinuousLinearEquiv.symm_apply_apply]
    change v = c.pretrivialization.symm x ((c.fiberEquiv x hk).symm v)
    rw [c.pretrivialization_symm hk, ContinuousLinearEquiv.apply_symm_apply]
  rw [ContinuousLinearMap.inCoordinates_eq hu he, ContinuousLinearMap.inCoordinates_eq hu hs]
  apply ContinuousLinearMap.ext
  intro u
  let v := (A x).codRestrict (L x).ker (hker x)
    (((trivializationAt F U i).continuousLinearEquivAt ℝ x hu).symm u)
  change e.continuousLinearEquivAt ℝ x he v =
    c.coordinates ((trivializationAt S V i).continuousLinearEquivAt ℝ x hs (v : V x))
  exact (hforward v).trans (c.coordinates_eq x hk v).symm

/-- The induced map to the kernel is a smooth Hom-section in the atlas
constructed from the given row family. -/
theorem bundleKernelCodRestrict_contMDiff
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] S)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] S) x (A x))) :
    letI := (𝒜).totalSpaceTopology
    letI := (𝒜).toFiberBundle
    letI := (𝒜).toVectorBundle
    letI := bundleKernelPrebundle_isContMDiff S W I V T L hL honto
    letI := (𝒜).contMDiffVectorBundle (n := ∞) I
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] Kₘ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] Kₘ) x ((A x).codRestrict (L x).ker (hker x))) := by
  letI := (𝒜).totalSpaceTopology
  letI := (𝒜).toFiberBundle
  letI := (𝒜).toVectorBundle
  letI := bundleKernelPrebundle_isContMDiff S W I V T L hL honto
  letI := (𝒜).contMDiffVectorBundle (n := ∞) I
  intro i
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  let c := 𝒞 i (honto i)
  have hcoord : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] S) ∞
      (fun x ↦ ContinuousLinearMap.inCoordinates F U S V i x i x (A x)) i :=
    ((contMDiffAt_hom_bundle _).mp (hA i)).2
  apply ((contMDiffAt_const (c := c.coordinates)).clm_comp hcoord).congr_of_eventuallyEq
  filter_upwards [c.isOpen_domain.mem_nhds c.center_mem,
    (trivializationAt F U i).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F U i)] with x hx hu
  exact bundleKernelCodRestrict_inCoordinates I S W V T L hL honto F U A hker i x hu hx

end CriticalEmbedding.Phase1
