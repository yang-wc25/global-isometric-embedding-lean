import CriticalEmbedding.Foundations.Phase1.ConstantRankBundleKernel
import CriticalEmbedding.Foundations.Phase1.BundleSmooth

/-! # The ambient metric restricted to a constant-rank kernel

The kernel inclusions are smooth in the atlas made from the actual constant-rank
row. Restriction in both slots therefore gives the exact same metric on each
kernel fiber, with its original subspace topology.
-/

noncomputable section
open Bundle Manifold Set Topology
open scoped ContDiff

namespace CriticalEmbedding.Phase1

variable {EB HB M : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [TopologicalSpace M] [ChartedSpace HB M]
  (I : ModelWithCorners ℝ EB HB)
  (S W : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (V T : M → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, NormedAddCommGroup (T x)] [∀ x, NormedSpace ℝ (T x)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace W T)] [FiberBundle W T] [VectorBundle ℝ W T]
  [ContMDiffVectorBundle ∞ S V I] [ContMDiffVectorBundle ∞ W T I]
  (L : ∀ x, V x →L[ℝ] T x) (r : ℕ)

local notation "Z" => Fin (Module.finrank ℝ S - r) → ℝ

variable (hL : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
    (fun x => TotalSpace.mk' (S →L[ℝ] W) x (L x)))
  (hr : ∀ x, Module.finrank ℝ (L x).range = r)

local notation "𝒜" => constantRankBundleKernelPrebundle I S W V T L r hL hr
local notation "𝒞" => constantRankBundleChart I S W V T L r hL hr

/-- The coordinate expression of the subtype inclusion is the actual graph
operator in the ambient fiber chart. -/
theorem constantRankBundleKernelSubtype_inCoordinates (i x : M) (hx : x ∈ (𝒞 i).domain) :
    letI := (𝒜).totalSpaceTopology
    letI := (𝒜).toFiberBundle
    letI := (𝒜).toVectorBundle
    ContinuousLinearMap.inCoordinates Z (fun x ↦ (L x).ker) S V i x i x (L x).ker.subtypeL =
      (𝒞 i).inclusion x := by
  letI := (𝒜).totalSpaceTopology
  letI := (𝒜).toFiberBundle
  letI := (𝒜).toVectorBundle
  let c := 𝒞 i
  have hk : x ∈ (trivializationAt Z (fun x ↦ (L x).ker) i).baseSet := hx
  have hs : x ∈ (trivializationAt S V i).baseSet := c.withinChart hx
  rw [ContinuousLinearMap.inCoordinates_eq hk hs]
  ext v
  change (trivializationAt S V i).continuousLinearEquivAt ℝ x hs
    (c.pretrivialization.symm x v : V x) = c.inclusion x v
  rw [c.pretrivialization_symm hx]
  exact (c.inclusion_eq x hx v).symm

/-- The family of literal kernel inclusions is a smooth section of the Hom bundle. -/
theorem constantRankBundleKernelSubtype_contMDiff :
    letI := (𝒜).totalSpaceTopology
    letI := (𝒜).toFiberBundle
    letI := (𝒜).toVectorBundle
    letI := constantRankBundleKernelPrebundle_isContMDiff I S W V T L r hL hr
    letI := (𝒜).contMDiffVectorBundle (n := ∞) I
    ContMDiff I (I.prod 𝓘(ℝ, Z →L[ℝ] S)) ∞
      (fun x ↦ TotalSpace.mk' (Z →L[ℝ] S) x (L x).ker.subtypeL) := by
  letI := (𝒜).totalSpaceTopology
  letI := (𝒜).toFiberBundle
  letI := (𝒜).toVectorBundle
  letI := constantRankBundleKernelPrebundle_isContMDiff I S W V T L r hL hr
  letI := (𝒜).contMDiffVectorBundle (n := ∞) I
  intro i
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  let c := 𝒞 i
  apply (c.smooth_inclusion.contMDiffAt (c.isOpen_domain.mem_nhds c.center_mem)).congr_of_eventuallyEq
  filter_upwards [c.isOpen_domain.mem_nhds c.center_mem] with x hx
  exact constantRankBundleKernelSubtype_inCoordinates I S W V T L r hL hr i x hx

/-- The smooth inclusion on total spaces sends `(x,v)` to `(x,v.val)`. -/
theorem constantRankBundleKernelTotalInclusion_contMDiff :
    letI := (𝒜).totalSpaceTopology
    letI := (𝒜).toFiberBundle
    letI := (𝒜).toVectorBundle
    letI := constantRankBundleKernelPrebundle_isContMDiff I S W V T L r hL hr
    letI := (𝒜).contMDiffVectorBundle (n := ∞) I
    ContMDiff (I.prod 𝓘(ℝ, Z)) (I.prod 𝓘(ℝ, S)) ∞
      (fun p : TotalSpace Z (fun x ↦ (L x).ker) ↦ TotalSpace.mk' S p.1 (p.2 : V p.1)) := by
  letI := (𝒜).totalSpaceTopology
  letI := (𝒜).toFiberBundle
  letI := (𝒜).toVectorBundle
  letI := constantRankBundleKernelPrebundle_isContMDiff I S W V T L r hL hr
  letI := (𝒜).contMDiffVectorBundle (n := ∞) I
  have h := constantRankBundleKernelSubtype_contMDiff I S W V T L r hL hr
  have hπ : ContMDiff (I.prod 𝓘(ℝ, Z)) I ∞ (TotalSpace.proj (F := Z) (E := (fun x ↦ (L x).ker))) :=
    contMDiff_proj (fun x ↦ (L x).ker)
  have hv : ContMDiff (I.prod 𝓘(ℝ, Z)) (I.prod 𝓘(ℝ, Z)) ∞ (id : TotalSpace Z (fun x ↦ (L x).ker) → _) :=
    contMDiff_id
  exact ContMDiff.clm_bundle_apply (F₁ := Z) (E₁ := fun x ↦ (L x).ker) (F₂ := S) (E₂ := V)
    (IB := I) (IM := I.prod 𝓘(ℝ, Z)) (b := TotalSpace.proj (F := Z) (E := fun x ↦ (L x).ker))
    (v := fun p : TotalSpace Z (fun x ↦ (L x).ker) ↦ p.2)
    (ϕ := fun p : TotalSpace Z (fun x ↦ (L x).ker) ↦ (L p.1).ker.subtypeL) (h.comp hπ) hv


section Restriction

variable {EB HB M S J : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [TopologicalSpace M] [ChartedSpace HB M] {IB : ModelWithCorners ℝ EB HB}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup J] [NormedSpace ℝ J]
  [FiniteDimensional ℝ J] {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [ContMDiffVectorBundle ∞ S V IB]
  (K : (x : M) → Submodule ℝ (V x))
  [TopologicalSpace (TotalSpace J (fun x => K x))] [FiberBundle J (fun x => K x)]
  [VectorBundle ℝ J (fun x => K x)] [ContMDiffVectorBundle ∞ J (fun x => K x) IB]
  (g : ContMDiffRiemannianMetric IB ∞ S V)

/-- Restriction to actual normed submodule fibers whenever the actual inclusion
is smooth for the given subbundle atlas. -/
def smoothSubmoduleRiemannianMetric
    (hsub : ContMDiff IB (IB.prod 𝓘(ℝ, J →L[ℝ] S)) ∞
      (fun x => TotalSpace.mk' (J →L[ℝ] S) x (K x).subtypeL)) :
    ContMDiffRiemannianMetric IB ∞ J (fun x => K x) := by
  let b := fun x => (g.inner x).bilinearComp (K x).subtypeL (K x).subtypeL
  refine {
    inner := b
    symm := fun x v w => g.symm x v w
    pos := fun x v hv => g.pos x v (fun h => hv (Subtype.ext h))
    isVonNBounded := ?_
    contMDiff := ?_ }
  · intro x
    obtain ⟨C,hC⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp (g.isVonNBounded x)
    exact (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨C, fun v hv => hC (v : V x) hv⟩
  · intro i
    apply contMDiffAt_bilinear_bundle_of_chart_evaluations (V := J) (F := fun x => K x) b i
    intro v w
    let e := trivializationAt J (fun x => K x) i
    have hi : i ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
    have hv := contMDiffAt_inverse_frame_vector (IB := IB) (k := ∞) e hi v
    have hw := contMDiffAt_inverse_frame_vector (IB := IB) (k := ∞) e hi w
    have huv := ContMDiffAt.clm_bundle_apply (F₁ := J) (hsub i) hv
    have huw := ContMDiffAt.clm_bundle_apply (F₁ := J) (hsub i) hw
    have hg : ContMDiffAt IB (IB.prod 𝓘(ℝ, ℝ)) ∞
        (fun x => TotalSpace.mk' ℝ (E := fun _ : M => ℝ) x
          (g.inner x (e.symmL ℝ x v : V x) (e.symmL ℝ x w : V x))) i :=
      ContMDiffAt.clm_bundle_apply₂ (F₁ := S) (F₂ := S) (g.contMDiff i) huv huw
    apply (contMDiffAt_totalSpace.mp hg).2.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hi] with x hx
    change g.inner x (e.symm x v : V x) (e.symm x w : V x) =
      g.inner x (e.symmL ℝ x v : V x) (e.symmL ℝ x w : V x)
    simp only [e.symmL_apply hx]

end Restriction

variable (g : ContMDiffRiemannianMetric I ∞ S V)

/-- The same input metric restricted to the actual constant-rank kernel
prebundle. No surjectivity onto the ambient target is required. -/
def constantRankBundleKernelRiemannianMetric :
    let p := 𝒜
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ContMDiffRiemannianMetric I ∞ Z (fun x => (L x).ker) := by
  let p := 𝒜
  letI := p.totalSpaceTopology
  letI := p.toFiberBundle
  letI := p.toVectorBundle
  letI : p.IsContMDiff I ∞ := constantRankBundleKernelPrebundle_isContMDiff I S W V T L r hL hr
  letI := p.contMDiffVectorBundle (n := ∞) I
  exact smoothSubmoduleRiemannianMetric (fun x => (L x).ker) g
    (constantRankBundleKernelSubtype_contMDiff I S W V T L r hL hr)

@[simp] theorem constantRankBundleKernelRiemannianMetric_inner (x : M) (q v : (L x).ker) :
    let p := 𝒜
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    (constantRankBundleKernelRiemannianMetric I S W V T L r hL hr g).inner x q v =
      g.inner x (q : V x) (v : V x) := rfl

end CriticalEmbedding.Phase1

