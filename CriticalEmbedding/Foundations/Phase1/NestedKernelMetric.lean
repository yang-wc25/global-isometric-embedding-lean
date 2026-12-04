import CriticalEmbedding.Foundations.Phase1.RecoordMetric
import CriticalEmbedding.Foundations.Phase1.NestedKernel

/-!
# The prescribed metric on the iterated row kernel

Both levels are smooth metric bundles for the constructed kernel atlases.
The metric on twice-restricted vectors is the original scalar pairing.
-/

noncomputable section
open Bundle Manifold Set Topology
open scoped ContDiff

namespace CriticalEmbedding.Phase1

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


variable (g : ContMDiffRiemannianMetric I ∞ S V)

/-- The metric restricted to the actual held kernel, in the Euclidean model
for the domain of the second row. -/
def euclideanHeldKernelMetric :
    letI := (𝒜E).totalSpaceTopology
    letI := (𝒜E).toFiberBundle
    letI := (𝒜E).toVectorBundle
    ContMDiffRiemannianMetric I ∞ E₀ KH := by
  letI := (𝒜H).totalSpaceTopology
  letI := (𝒜H).toFiberBundle
  letI := (𝒜H).toVectorBundle
  letI := bundleKernelPrebundle_isContMDiff S W I V T H hH hHonto
  letI := (𝒜E).totalSpaceTopology
  letI := (𝒜E).toFiberBundle
  letI := (𝒜E).toVectorBundle
  exact recoordRiemannianMetric I (𝒜H) (kernelModelEuclidean _)
    (bundleKernelRiemannianMetric I S W V T H hH hHonto g)

variable (hronto : ∀ x, Function.Surjective (NestedRows.residual H C x))

local notation "hres" => euclideanKernel_domRestrict_contMDiff I S W D V T R H C hH hC hHonto
local notation "𝒜R" => bundleKernelPrebundle E₀ D I KH R res hres hronto

/-- The induced smooth metric on the iterated actual kernel bundle. -/
def nestedKernelRiemannianMetric :
    letI := (𝒜E).totalSpaceTopology
    letI := (𝒜E).toFiberBundle
    letI := (𝒜E).toVectorBundle
    letI := bundleKernelPrebundle_isContMDiff S W I V T H hH hHonto
    letI := euclideanModelPrebundle_isContMDiff I (𝒜H) (k := ∞)
    letI := (𝒜E).contMDiffVectorBundle (n := ∞) I
    letI := (𝒜R).totalSpaceTopology
    letI := (𝒜R).toFiberBundle
    letI := (𝒜R).toVectorBundle
    ContMDiffRiemannianMetric I ∞ (KernelAtlasModel E₀ D) (fun x ↦ (res x).ker) := by
  letI := (𝒜E).totalSpaceTopology
  letI := (𝒜E).toFiberBundle
  letI := (𝒜E).toVectorBundle
  letI := bundleKernelPrebundle_isContMDiff S W I V T H hH hHonto
  letI := euclideanModelPrebundle_isContMDiff I (𝒜H) (k := ∞)
  letI := (𝒜E).contMDiffVectorBundle (n := ∞) I
  exact bundleKernelRiemannianMetric I E₀ D KH R res hres hronto
    (euclideanHeldKernelMetric I S W V T H hH hHonto g)

/-- The packaged smooth metric evaluates to the ambient pairing of the
original vectors, in every fiber. -/
@[simp] theorem nestedKernelRiemannianMetric_inner (x : M) (u v : (res x).ker) :
    letI := (𝒜E).totalSpaceTopology
    letI := (𝒜E).toFiberBundle
    letI := (𝒜E).toVectorBundle
    letI := bundleKernelPrebundle_isContMDiff S W I V T H hH hHonto
    letI := euclideanModelPrebundle_isContMDiff I (𝒜H) (k := ∞)
    letI := (𝒜E).contMDiffVectorBundle (n := ∞) I
    letI := (𝒜R).totalSpaceTopology
    letI := (𝒜R).toFiberBundle
    letI := (𝒜R).toVectorBundle
    (nestedKernelRiemannianMetric I S W D V T R H C hH hC hHonto g hronto).inner x u v =
      g.inner x (u.1 : V x) (v.1 : V x) := rfl

variable (P : Type*) [NormedAddCommGroup P] [InnerProductSpace ℝ P]

local notation "TR" => NestedRows.target T R

variable [TopologicalSpace (TotalSpace P (NestedRows.target T R))]
  [FiberBundle P (NestedRows.target T R)] [VectorBundle ℝ P (NestedRows.target T R)]
  [ContMDiffVectorBundle ∞ P (NestedRows.target T R) I]
  (hstack : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] P)) ∞
    (fun x ↦ TotalSpace.mk' (S →L[ℝ] P) x (NestedRows.joint H C x)))

local notation "hjoint" => NestedRows.joint_surjective H C hHonto hronto
local notation "𝒜F" => bundleKernelPrebundle S P I V TR stack hstack hjoint

/-- The canonical fiber isometry preserves the metrics constructed from the
prescribed source metric by successive restriction and joint restriction. -/
theorem nestedKernelRiemannianMetric_pair_joint (x : M) (u v : (res x).ker) :
    letI := (𝒜E).totalSpaceTopology
    letI := (𝒜E).toFiberBundle
    letI := (𝒜E).toVectorBundle
    letI := bundleKernelPrebundle_isContMDiff S W I V T H hH hHonto
    letI := euclideanModelPrebundle_isContMDiff I (𝒜H) (k := ∞)
    letI := (𝒜E).contMDiffVectorBundle (n := ∞) I
    letI := (𝒜R).totalSpaceTopology
    letI := (𝒜R).toFiberBundle
    letI := (𝒜R).toVectorBundle
    letI := (𝒜F).totalSpaceTopology
    letI := (𝒜F).toFiberBundle
    letI := (𝒜F).toVectorBundle
    (nestedKernelRiemannianMetric I S W D V T R H C hH hC hHonto g hronto).inner x u v =
      (bundleKernelRiemannianMetric I S P V TR stack hstack hjoint g).inner x
        (nestedKernelIsometry (H x) (C x) u) (nestedKernelIsometry (H x) (C x) v) := rfl

end CriticalEmbedding.Phase1
