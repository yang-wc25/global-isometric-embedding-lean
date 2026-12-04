import CriticalEmbedding.Foundations.Phase1.BundleKernel

/-!
# Smooth inclusion of the actual kernel bundle

The charts of the kernel prebundle express its inclusion into the ambient
source bundle as the smooth family of graph operators. This gives a smooth
Hom-section and a smooth map of total spaces over the identity.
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

local notation "Kₘ" => KernelAtlasModel S W
local notation "𝒜" => bundleKernelPrebundle S W I V T L hL honto
local notation "𝒞" => bundleKernelChart S W I V T L hL

/-- The coordinate expression of the subtype inclusion is the actual graph
operator in the ambient fiber chart. -/
theorem bundleKernelSubtype_inCoordinates (i x : M) (hx : x ∈ (𝒞 i (honto i)).domain) :
    letI := (𝒜).totalSpaceTopology
    letI := (𝒜).toFiberBundle
    letI := (𝒜).toVectorBundle
    ContinuousLinearMap.inCoordinates Kₘ (fun x ↦ (L x).ker) S V i x i x (L x).ker.subtypeL =
      (𝒞 i (honto i)).inclusion x := by
  letI := (𝒜).totalSpaceTopology
  letI := (𝒜).toFiberBundle
  letI := (𝒜).toVectorBundle
  let c := 𝒞 i (honto i)
  have hk : x ∈ (trivializationAt Kₘ (fun x ↦ (L x).ker) i).baseSet := hx
  have hs : x ∈ (trivializationAt S V i).baseSet := (c.withinCharts hx).1
  rw [ContinuousLinearMap.inCoordinates_eq hk hs]
  ext v
  change (trivializationAt S V i).continuousLinearEquivAt ℝ x hs
    (c.pretrivialization.symm x v : V x) = c.inclusion x v
  rw [c.pretrivialization_symm hx]
  exact (c.inclusion_eq x hx v).symm

/-- The family of literal kernel inclusions is a smooth section of the Hom bundle. -/
theorem bundleKernelSubtype_contMDiff :
    letI := (𝒜).totalSpaceTopology
    letI := (𝒜).toFiberBundle
    letI := (𝒜).toVectorBundle
    letI := bundleKernelPrebundle_isContMDiff S W I V T L hL honto
    letI := (𝒜).contMDiffVectorBundle (n := ∞) I
    ContMDiff I (I.prod 𝓘(ℝ, Kₘ →L[ℝ] S)) ∞
      (fun x ↦ TotalSpace.mk' (Kₘ →L[ℝ] S) x (L x).ker.subtypeL) := by
  letI := (𝒜).totalSpaceTopology
  letI := (𝒜).toFiberBundle
  letI := (𝒜).toVectorBundle
  letI := bundleKernelPrebundle_isContMDiff S W I V T L hL honto
  letI := (𝒜).contMDiffVectorBundle (n := ∞) I
  intro i
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  let c := 𝒞 i (honto i)
  apply (c.smooth_inclusion.contMDiffAt (c.isOpen_domain.mem_nhds c.center_mem)).congr_of_eventuallyEq
  filter_upwards [c.isOpen_domain.mem_nhds c.center_mem] with x hx
  exact bundleKernelSubtype_inCoordinates I S W V T L hL honto i x hx

/-- The smooth inclusion on total spaces sends `(x,v)` to `(x,v.val)`. -/
theorem bundleKernelTotalInclusion_contMDiff :
    letI := (𝒜).totalSpaceTopology
    letI := (𝒜).toFiberBundle
    letI := (𝒜).toVectorBundle
    letI := bundleKernelPrebundle_isContMDiff S W I V T L hL honto
    letI := (𝒜).contMDiffVectorBundle (n := ∞) I
    ContMDiff (I.prod 𝓘(ℝ, Kₘ)) (I.prod 𝓘(ℝ, S)) ∞
      (fun p : TotalSpace Kₘ (fun x ↦ (L x).ker) ↦ TotalSpace.mk' S p.1 (p.2 : V p.1)) := by
  letI := (𝒜).totalSpaceTopology
  letI := (𝒜).toFiberBundle
  letI := (𝒜).toVectorBundle
  letI := bundleKernelPrebundle_isContMDiff S W I V T L hL honto
  letI := (𝒜).contMDiffVectorBundle (n := ∞) I
  have h := bundleKernelSubtype_contMDiff I S W V T L hL honto
  have hπ : ContMDiff (I.prod 𝓘(ℝ, Kₘ)) I ∞ (TotalSpace.proj (F := Kₘ) (E := (fun x ↦ (L x).ker))) :=
    contMDiff_proj (fun x ↦ (L x).ker)
  have hv : ContMDiff (I.prod 𝓘(ℝ, Kₘ)) (I.prod 𝓘(ℝ, Kₘ)) ∞ (id : TotalSpace Kₘ (fun x ↦ (L x).ker) → _) :=
    contMDiff_id
  exact ContMDiff.clm_bundle_apply (F₁ := Kₘ) (E₁ := fun x ↦ (L x).ker) (F₂ := S) (E₂ := V)
    (IB := I) (IM := I.prod 𝓘(ℝ, Kₘ)) (b := TotalSpace.proj (F := Kₘ) (E := fun x ↦ (L x).ker))
    (v := fun p : TotalSpace Kₘ (fun x ↦ (L x).ker) ↦ p.2)
    (ϕ := fun p : TotalSpace Kₘ (fun x ↦ (L x).ker) ↦ (L p.1).ker.subtypeL) (h.comp hπ) hv

end CriticalEmbedding.Phase1
