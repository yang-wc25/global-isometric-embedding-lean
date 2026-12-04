import CriticalEmbedding.Foundations.Phase1.JointRowBundle
import CriticalEmbedding.Foundations.Phase1.NestedKernel
import Mathlib.Geometry.Manifold.Diffeomorph

/-! # Comparing the successive and joint kernel atlases on actual total spaces -/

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


variable (hronto : ∀ x, Function.Surjective (NestedRows.residual H C x))

local notation "P" => WithLp 2 (W × D)
local notation "TR" => NestedRows.target T R
local notation "𝒜P" => jointHilbertPrebundle W D T R
local notation "hstack" => jointHilbertRows_contMDiff I W D T R S V H C hH hC
local notation "hres" => euclideanKernel_domRestrict_contMDiff I S W D V T R H C hH hC hHonto
local notation "𝒜R" => bundleKernelPrebundle E₀ D I KH R res hres hronto
local notation "hjoint" => NestedRows.joint_surjective H C hHonto hronto
local notation "𝒜F" => bundleKernelPrebundle S P I V TR stack hstack hjoint


/-- In the canonical Hilbert product atlas the two original smoothness
and surjectivity inputs imply the comparison for all parameter maps. -/
theorem nestedKernelHilbert_param_contMDiff_iff
    {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HY] [TopologicalSpace Y] [ChartedSpace HY Y]
    (J : ModelWithCorners ℝ EY HY)
    (f : Y → TotalSpace (KernelAtlasModel E₀ D) (fun x ↦ (res x).ker)) :
    letI := (𝒜P).totalSpaceTopology
    letI := (𝒜P).toFiberBundle
    letI := (𝒜P).toVectorBundle
    letI := jointHilbertPrebundle_isContMDiff I W D T R (k := ∞)
    letI := (𝒜P).contMDiffVectorBundle (n := ∞) I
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
      ContMDiff J (I.prod 𝓘(ℝ, KernelAtlasModel S P)) ∞ (fun y ↦
        TotalSpace.mk' (KernelAtlasModel S P) (E := fun x ↦ (stack x).ker) (f y).1
          (nestedKernelIsometry (H (f y).1) (C (f y).1) (f y).2)) := by
  letI := (𝒜P).totalSpaceTopology
  letI := (𝒜P).toFiberBundle
  letI := (𝒜P).toVectorBundle
  letI := jointHilbertPrebundle_isContMDiff I W D T R (k := ∞)
  letI := (𝒜P).contMDiffVectorBundle (n := ∞) I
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
  exact nestedKernel_param_contMDiff_iff I S W D V T R H C hH hC hHonto P hstack hronto J f

/-- The actual iterated kernel and the actual joint kernel are diffeomorphic
over the identity. Both original rows are smooth. The held row is onto, and
the residual row is onto when restricted to the actual held kernel. -/
def nestedKernelTotalDiffeomorph :
    letI := (𝒜P).totalSpaceTopology
    letI := (𝒜P).toFiberBundle
    letI := (𝒜P).toVectorBundle
    letI := jointHilbertPrebundle_isContMDiff I W D T R (k := ∞)
    letI := (𝒜P).contMDiffVectorBundle (n := ∞) I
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
    Diffeomorph (I.prod 𝓘(ℝ, KernelAtlasModel E₀ D)) (I.prod 𝓘(ℝ, KernelAtlasModel S P))
      (TotalSpace (KernelAtlasModel E₀ D) (fun x ↦ (res x).ker))
      (TotalSpace (KernelAtlasModel S P) (fun x ↦ (stack x).ker)) ∞ := by
  letI := (𝒜P).totalSpaceTopology
  letI := (𝒜P).toFiberBundle
  letI := (𝒜P).toVectorBundle
  letI := jointHilbertPrebundle_isContMDiff I W D T R (k := ∞)
  letI := (𝒜P).contMDiffVectorBundle (n := ∞) I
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
  let e : TotalSpace (KernelAtlasModel E₀ D) (fun x ↦ (res x).ker) ≃
      TotalSpace (KernelAtlasModel S P) (fun x ↦ (stack x).ker) := {
    toFun := fun p ↦ ⟨p.1, nestedKernelIsometry (H p.1) (C p.1) p.2⟩
    invFun := fun p ↦ ⟨p.1, (nestedKernelIsometry (H p.1) (C p.1)).symm p.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  refine { toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · exact (nestedKernelHilbert_param_contMDiff_iff I S W D V T R H C hH hC hHonto hronto
      (I.prod 𝓘(ℝ, KernelAtlasModel E₀ D)) id).mp contMDiff_id
  · apply (nestedKernelHilbert_param_contMDiff_iff I S W D V T R H C hH hC hHonto hronto
      (I.prod 𝓘(ℝ, KernelAtlasModel S P)) e.symm).mpr
    exact contMDiff_id

end CriticalEmbedding.Phase1
