import CriticalEmbedding.Foundations.Phase1.ModelTransport
import CriticalEmbedding.Foundations.Phase1.KernelSubbundle
import CriticalEmbedding.Stress.KernelSurjectivity

/-!
# Iterating the actual row kernel

The kernel after restricting a second row to the first kernel and the kernel
of the jointly evaluated row have the same underlying vectors. The smooth
kernel atlas detects smoothness by inclusion into its source total space.
-/

noncomputable section
open Bundle Manifold Set Topology
open scoped ContDiff

namespace CriticalEmbedding.Phase1

section Fiber

variable {S W D : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  (H : S →L[ℝ] W) (C : S →L[ℝ] D)

/-- Forget the two successive kernel-membership proofs and retain the same
ambient vector with its joint kernel-membership proof. -/
def nestedKernelIsometry :
    (C.domRestrict H.ker).ker ≃ₗᵢ[ℝ] (H.prod C).ker where
  toFun v := ⟨v.1.1, Prod.ext v.1.property v.property⟩
  invFun v := ⟨⟨v.1, congrArg Prod.fst v.property⟩, congrArg Prod.snd v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Double restriction of any prescribed continuous bilinear form coincides
with its single restriction under the canonical identification. -/
theorem nestedKernelIsometry_metric (g : S →L[ℝ] S →L[ℝ] ℝ)
    (u v : (C.domRestrict H.ker).ker) :
    ((g.bilinearComp H.ker.subtypeL H.ker.subtypeL).bilinearComp
      (C.domRestrict H.ker).ker.subtypeL (C.domRestrict H.ker).ker.subtypeL) u v =
    (g.bilinearComp (H.prod C).ker.subtypeL (H.prod C).ker.subtypeL)
      (nestedKernelIsometry H C u) (nestedKernelIsometry H C v) := rfl

end Fiber

section Atlas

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
  {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [TopologicalSpace HY] [TopologicalSpace Y] [ChartedSpace HY Y]
  (J : ModelWithCorners ℝ EY HY)

local notation "Kₘ" => KernelAtlasModel S W
local notation "𝒜" => bundleKernelPrebundle S W I V T L hL honto

/-- For arbitrary parameter manifolds, the kernel atlas detects smoothness
exactly by viewing the very same vectors in the ambient bundle. -/
theorem bundleKernel_param_contMDiff_iff (f : Y → TotalSpace Kₘ (fun x ↦ (L x).ker)) :
    letI := (𝒜).totalSpaceTopology
    letI := (𝒜).toFiberBundle
    ContMDiff J (I.prod 𝓘(ℝ, Kₘ)) ∞ f ↔
      ContMDiff J (I.prod 𝓘(ℝ, S)) ∞ (fun y ↦ TotalSpace.mk' S (f y).1 ((f y).2 : V _)) := by
  letI := (𝒜).totalSpaceTopology
  letI := (𝒜).toFiberBundle
  constructor
  · intro hf
    exact (bundleKernelTotalInclusion_contMDiff I S W V T L hL honto).comp hf
  intro hf p
  apply contMDiffAt_totalSpace.mpr
  obtain ⟨hp, hv⟩ := contMDiffAt_totalSpace.mp (hf p)
  refine ⟨hp, ?_⟩
  let i := (f p).1
  let c := bundleKernelChart S W I V T L hL i (honto i)
  apply (c.coordinates.contDiff.comp_contMDiffAt hv).congr_of_eventuallyEq
  have hbase : ∀ᶠ y in 𝓝 p, (f y).1 ∈ c.domain :=
    hp.continuousAt (c.isOpen_domain.mem_nhds c.center_mem)
  filter_upwards [hbase] with y hy
  let v := (f y).2
  change (c.pretrivialization ⟨(f y).1, v⟩).2 =
    c.coordinates ((trivializationAt S V i ⟨(f y).1, (v : V _)⟩).2)
  exact (dif_pos hy).trans (c.coordinates_eq (f y).1 hy v).symm

/-- The same test for a kernel whose prebundle has been reexpressed in its
Euclidean model; the domain of a further row now has a genuine Hilbert model. -/
theorem euclideanKernel_param_contMDiff_iff
    (f : Y → TotalSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ S - Module.finrank ℝ W)))
      (fun x ↦ (L x).ker)) :
    letI := (euclideanModelPrebundle (𝒜)).totalSpaceTopology
    letI := (euclideanModelPrebundle (𝒜)).toFiberBundle
    ContMDiff J (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ S - Module.finrank ℝ W)))) ∞ f ↔
      ContMDiff J (I.prod 𝓘(ℝ, S)) ∞ (fun y ↦ TotalSpace.mk' S (f y).1 ((f y).2 : V _)) := by
  letI := (𝒜).totalSpaceTopology
  letI := (𝒜).toFiberBundle
  letI := bundleKernelPrebundle_isContMDiff S W I V T L hL honto
  letI := (euclideanModelPrebundle (𝒜)).totalSpaceTopology
  letI := (euclideanModelPrebundle (𝒜)).toFiberBundle
  let t := kernelModelEuclidean (Module.finrank ℝ S - Module.finrank ℝ W)
  let old (y : Y) : TotalSpace Kₘ (fun x ↦ (L x).ker) := ⟨(f y).1, (f y).2⟩
  refine Iff.trans ?_ (bundleKernel_param_contMDiff_iff I S W V T L hL honto J old)
  constructor
  · intro hf p
    apply contMDiffAt_totalSpace.mpr
    obtain ⟨hp, hv⟩ := contMDiffAt_totalSpace.mp (hf p)
    refine ⟨hp, ?_⟩
    apply (t.symm.toContinuousLinearMap.contDiff.comp_contMDiffAt hv).congr_of_eventuallyEq
    filter_upwards with y
    change (((𝒜).pretrivializationAt (f p).1) (old y)).2 =
      t.symm (t (((𝒜).pretrivializationAt (f p).1) (old y)).2)
    exact (t.symm_apply_apply _).symm
  · intro hf p
    apply contMDiffAt_totalSpace.mpr
    obtain ⟨hp, hv⟩ := contMDiffAt_totalSpace.mp (hf p)
    exact ⟨hp, t.toContinuousLinearMap.contDiff.comp_contMDiffAt hv⟩

end Atlas

namespace NestedRows

variable {M : Type*} {V T R : M → Type*}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, NormedAddCommGroup (T x)] [∀ x, NormedSpace ℝ (T x)]
  [∀ x, NormedAddCommGroup (R x)] [∀ x, NormedSpace ℝ (R x)]
  (H : ∀ x, V x →L[ℝ] T x) (C : ∀ x, V x →L[ℝ] R x)

abbrev kernelFiber (x : M) : Type _ := (H x).ker

abbrev residual (x : M) : (H x).ker →L[ℝ] R x := (C x).domRestrict (H x).ker

abbrev joint (x : M) : V x →L[ℝ] T x × R x := (H x).prod (C x)

abbrev target (T R : M → Type*) (x : M) := T x × R x

/-- The joint surjection supplied by the held and restricted row hypotheses. -/
theorem joint_surjective (hH : ∀ x, Function.Surjective (H x))
    (hR : ∀ x, Function.Surjective (residual H C x)) (x : M) :
    Function.Surjective (joint H C x) :=
  (CriticalEmbedding.Stress.surjective_prod_iff_held_kernel (H x).toLinearMap (C x).toLinearMap).mpr
    ⟨hH x, hR x⟩

end NestedRows

section Iteration

variable {EB HB M : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [TopologicalSpace M] [ChartedSpace HB M]
  (I : ModelWithCorners ℝ EB HB)
  (S W D : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  (V T R : M → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, NormedAddCommGroup (T x)] [∀ x, NormedSpace ℝ (T x)]
  [∀ x, NormedAddCommGroup (R x)] [∀ x, NormedSpace ℝ (R x)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace W T)] [FiberBundle W T] [VectorBundle ℝ W T]
  [TopologicalSpace (TotalSpace D R)] [FiberBundle D R] [VectorBundle ℝ D R]
  [ContMDiffVectorBundle ∞ S V I] [ContMDiffVectorBundle ∞ W T I] [ContMDiffVectorBundle ∞ D R I]
  (H : ∀ x, V x →L[ℝ] T x) (C : ∀ x, V x →L[ℝ] R x)
  (hH : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
    (fun x ↦ TotalSpace.mk' (S →L[ℝ] W) x (H x)))
  (hC : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] D)) ∞
    (fun x ↦ TotalSpace.mk' (S →L[ℝ] D) x (C x)))
  (hHonto : ∀ x, Function.Surjective (H x))

local notation "K₀" => KernelAtlasModel S W
local notation "E₀" => EuclideanSpace ℝ (Fin (Module.finrank ℝ S - Module.finrank ℝ W))
local notation "KH" => NestedRows.kernelFiber H
local notation "𝒜H" => bundleKernelPrebundle S W I V T H hH hHonto
local notation "𝒜E" => euclideanModelPrebundle (𝒜H)
local notation "res" => NestedRows.residual H C
local notation "stack" => NestedRows.joint H C

include hC in
/-- Restrict the original residual row to the constructed held kernel and
read it in a genuine Euclidean model for that kernel. -/
theorem euclideanKernel_domRestrict_contMDiff :
    letI := (𝒜E).totalSpaceTopology
    letI := (𝒜E).toFiberBundle
    letI := (𝒜E).toVectorBundle
    ContMDiff I (I.prod 𝓘(ℝ, E₀ →L[ℝ] D)) ∞
      (fun x ↦ TotalSpace.mk' (E₀ →L[ℝ] D) x (res x)) := by
  letI := (𝒜H).totalSpaceTopology
  letI := (𝒜H).toFiberBundle
  letI := (𝒜H).toVectorBundle
  letI := bundleKernelPrebundle_isContMDiff S W I V T H hH hHonto
  letI := (𝒜H).contMDiffVectorBundle (n := ∞) I
  letI := (𝒜E).totalSpaceTopology
  letI := (𝒜E).toFiberBundle
  letI := (𝒜E).toVectorBundle
  apply recoord_hom_source_contMDiff I (𝒜H) (kernelModelEuclidean _) res
  have hsub := bundleKernelSubtype_contMDiff I S W V T H hH hHonto
  intro i
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  have hc : ContMDiffAt I 𝓘(ℝ, S →L[ℝ] D) ∞
      (fun x ↦ ContinuousLinearMap.inCoordinates S V D R i x i x (C x)) i :=
    ((contMDiffAt_hom_bundle _).mp (hC i)).2
  have hs : ContMDiffAt I 𝓘(ℝ, K₀ →L[ℝ] S) ∞
      (fun x ↦ ContinuousLinearMap.inCoordinates K₀ KH S V i x i x (H x).ker.subtypeL) i :=
    ((contMDiffAt_hom_bundle _).mp (hsub i)).2
  apply (hc.clm_comp hs).congr_of_eventuallyEq
  filter_upwards [(trivializationAt K₀ KH i).open_baseSet.mem_nhds (mem_baseSet_trivializationAt K₀ KH i),
    (trivializationAt S V i).open_baseSet.mem_nhds (mem_baseSet_trivializationAt S V i),
    (trivializationAt D R i).open_baseSet.mem_nhds (mem_baseSet_trivializationAt D R i)] with x hk hv hr
  rw [ContinuousLinearMap.inCoordinates_eq hk hr, ContinuousLinearMap.inCoordinates_eq hv hr,
    ContinuousLinearMap.inCoordinates_eq hk hv]
  apply ContinuousLinearMap.ext
  intro v
  let q := ((trivializationAt K₀ KH i).continuousLinearEquivAt ℝ x hk).symm v
  let b := (trivializationAt S V i).continuousLinearEquivAt ℝ x hv
  let d := (trivializationAt D R i).continuousLinearEquivAt ℝ x hr
  change d (C x (q : V x)) = d (C x (b.symm (b (q : V x))))
  rw [b.symm_apply_apply]

variable (P : Type*) [NormedAddCommGroup P] [InnerProductSpace ℝ P]

local notation "TR" => NestedRows.target T R

variable [TopologicalSpace (TotalSpace P (NestedRows.target T R))]
  [FiberBundle P (NestedRows.target T R)] [VectorBundle ℝ P (NestedRows.target T R)]
  [ContMDiffVectorBundle ∞ P (NestedRows.target T R) I]
  (hstack : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] P)) ∞
    (fun x ↦ TotalSpace.mk' (S →L[ℝ] P) x (NestedRows.joint H C x)))
  (hronto : ∀ x, Function.Surjective (NestedRows.residual H C x))
  {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [TopologicalSpace HY] [TopologicalSpace Y] [ChartedSpace HY Y]
  (J : ModelWithCorners ℝ EY HY)

local notation "hres" => euclideanKernel_domRestrict_contMDiff I S W D V T R H C hH hC hHonto
local notation "𝒜R" => bundleKernelPrebundle E₀ D I KH R res hres hronto
local notation "hjoint" => NestedRows.joint_surjective H C hHonto hronto
local notation "𝒜F" => bundleKernelPrebundle S P I V TR stack hstack hjoint

/-- For the two independently constructed atlases, a parametrized nested
kernel vector is smooth exactly when its canonical joint-kernel vector is
smooth. The joint target can use any Hilbert model in which the joint row is
smooth. Its actual fibers are the product fibers, with their original norm. -/
theorem nestedKernel_param_contMDiff_iff
    (f : Y → TotalSpace (KernelAtlasModel E₀ D) (fun x ↦ (res x).ker)) :
    letI := (𝒜E).totalSpaceTopology
    letI := (𝒜E).toFiberBundle
    letI := (𝒜E).toVectorBundle
    letI := bundleKernelPrebundle_isContMDiff S W I V T H hH hHonto
    letI := euclideanModelPrebundle_isContMDiff I (𝒜H) (k := ∞)
    letI := (𝒜E).contMDiffVectorBundle (n := ∞) I
    letI := (𝒜R).totalSpaceTopology
    letI := (𝒜R).toFiberBundle
    letI := (𝒜F).totalSpaceTopology
    letI := (𝒜F).toFiberBundle
    ContMDiff J (I.prod 𝓘(ℝ, KernelAtlasModel E₀ D)) ∞ f ↔
      ContMDiff J (I.prod 𝓘(ℝ, KernelAtlasModel S P)) ∞
        (fun y ↦ TotalSpace.mk' (KernelAtlasModel S P) (E := fun x ↦ (stack x).ker) (f y).1
          (nestedKernelIsometry (H (f y).1) (C (f y).1) (f y).2)) := by
  letI := (𝒜E).totalSpaceTopology
  letI := (𝒜E).toFiberBundle
  letI := (𝒜E).toVectorBundle
  letI := bundleKernelPrebundle_isContMDiff S W I V T H hH hHonto
  letI := euclideanModelPrebundle_isContMDiff I (𝒜H) (k := ∞)
  letI := (𝒜E).contMDiffVectorBundle (n := ∞) I
  letI := (𝒜R).totalSpaceTopology
  letI := (𝒜R).toFiberBundle
  letI := (𝒜F).totalSpaceTopology
  letI := (𝒜F).toFiberBundle
  let held (y : Y) : TotalSpace E₀ KH := ⟨(f y).1, (f y).2.1⟩
  let joint (y : Y) : TotalSpace (KernelAtlasModel S P) (fun x ↦ (stack x).ker) :=
    ⟨(f y).1, nestedKernelIsometry (H (f y).1) (C (f y).1) (f y).2⟩
  exact (bundleKernel_param_contMDiff_iff I E₀ D KH R res hres hronto J f).trans
    ((euclideanKernel_param_contMDiff_iff I S W V T H hH hHonto J held).trans
      (bundleKernel_param_contMDiff_iff I S P V TR stack hstack hjoint J joint).symm)

end Iteration

end CriticalEmbedding.Phase1
