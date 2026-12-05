import CriticalEmbedding.NewBatch05.HeldRowPrefixes
import CriticalEmbedding.Foundations.Phase1.NestedKernelComparison

/-!
# Actual total-space comparisons for held prefixes

The kernel atlases and their smooth ambient-inclusion criteria are the
published Foundations constructions. Equal ambient kernels are compared
by Mathlib's existing identity linear isometry, including both smooth
directions on the actual total spaces.
-/

noncomputable section
open Bundle Manifold Set
open scoped ContDiff

namespace CriticalEmbedding.NewBatch05

set_option autoImplicit false

section EqualKernels

variable {G HB B : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ G HB} [TopologicalSpace B] [ChartedSpace HB B]
  (S W D : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  (V T R : B → Type*)
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, NormedAddCommGroup (T x)] [∀ x, NormedSpace ℝ (T x)]
  [∀ x, NormedAddCommGroup (R x)] [∀ x, NormedSpace ℝ (R x)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace W T)] [FiberBundle W T] [VectorBundle ℝ W T]
  [TopologicalSpace (TotalSpace D R)] [FiberBundle D R] [VectorBundle ℝ D R]
  [ContMDiffVectorBundle ∞ S V I] [ContMDiffVectorBundle ∞ W T I]
  [ContMDiffVectorBundle ∞ D R I]
  (L : (x : B) → V x →L[ℝ] T x) (C : (x : B) → V x →L[ℝ] R x)
  (hL : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
    (fun x => TotalSpace.mk' (S →L[ℝ] W) x (L x)))
  (hC : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] D)) ∞
    (fun x => TotalSpace.mk' (S →L[ℝ] D) x (C x)))
  (hoL : ∀ x, Function.Surjective (L x))
  (hoC : ∀ x, Function.Surjective (C x))
  (hker : ∀ x, (L x).ker = (C x).ker)

local notation "KL" => Phase1.KernelAtlasModel S W
local notation "KC" => Phase1.KernelAtlasModel S D
local notation "AL" => Phase1.bundleKernelPrebundle S W I V T L hL hoL
local notation "AC" => Phase1.bundleKernelPrebundle S D I V R C hC hoC

/-- Two existing actual kernel atlases on the same ambient vectors are
smoothly identified by the fiber identity, regardless of row presentation. -/
def kernelTotalDiffeomorphOfEq :
    letI := (AL).totalSpaceTopology
    letI := (AL).toFiberBundle
    letI := (AC).totalSpaceTopology
    letI := (AC).toFiberBundle
    Diffeomorph (I.prod 𝓘(ℝ, KL)) (I.prod 𝓘(ℝ, KC))
      (TotalSpace KL (fun x => (L x).ker))
      (TotalSpace KC (fun x => (C x).ker)) ∞ := by
  letI := (AL).totalSpaceTopology
  letI := (AL).toFiberBundle
  letI := (AC).totalSpaceTopology
  letI := (AC).toFiberBundle
  let e (x : B) := LinearIsometryEquiv.ofEq (L x).ker (C x).ker (hker x)
  let Ψ : TotalSpace KL (fun x => (L x).ker) ≃
      TotalSpace KC (fun x => (C x).ker) := {
    toFun := fun z => ⟨z.proj, e z.proj z.snd⟩
    invFun := fun z => ⟨z.proj, (e z.proj).symm z.snd⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  refine { toEquiv := Ψ, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · apply (Phase1.bundleKernel_param_contMDiff_iff I S D V R C hC hoC
      (I.prod 𝓘(ℝ, KL)) Ψ).mpr
    exact Phase1.bundleKernelTotalInclusion_contMDiff I S W V T L hL hoL
  · apply (Phase1.bundleKernel_param_contMDiff_iff I S W V T L hL hoL
      (I.prod 𝓘(ℝ, KC)) Ψ.symm).mpr
    exact Phase1.bundleKernelTotalInclusion_contMDiff I S D V R C hC hoC

@[simp] theorem kernelTotalDiffeomorphOfEq_apply
    (z : TotalSpace KL (fun x => (L x).ker)) :
    letI := (AL).totalSpaceTopology
    letI := (AL).toFiberBundle
    letI := (AC).totalSpaceTopology
    letI := (AC).toFiberBundle
    kernelTotalDiffeomorphOfEq S W D V T R L C hL hC hoL hoC hker z =
      TotalSpace.mk' KC z.proj
        (LinearIsometryEquiv.ofEq (L z.proj).ker (C z.proj).ker (hker z.proj) z.snd) := rfl

@[simp] theorem kernelTotalDiffeomorphOfEq_symm_apply
    (z : TotalSpace KC (fun x => (C x).ker)) :
    letI := (AL).totalSpaceTopology
    letI := (AL).toFiberBundle
    letI := (AC).totalSpaceTopology
    letI := (AC).toFiberBundle
    (kernelTotalDiffeomorphOfEq S W D V T R L C hL hC hoL hoC hker).symm z =
      TotalSpace.mk' KL z.proj
        ((LinearIsometryEquiv.ofEq (L z.proj).ker (C z.proj).ker (hker z.proj)).symm z.snd) := rfl

end EqualKernels

section FullKernel

variable {G HB B : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ G HB} [TopologicalSpace B] [ChartedSpace HB B]
  (S W : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (V T : B → Type*)
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, NormedAddCommGroup (T x)] [∀ x, NormedSpace ℝ (T x)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace W T)] [FiberBundle W T] [VectorBundle ℝ W T]
  [ContMDiffVectorBundle ∞ S V I] [ContMDiffVectorBundle ∞ W T I]
  (L : (x : B) → V x →L[ℝ] T x)
  (hL : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
    (fun x => TotalSpace.mk' (S →L[ℝ] W) x (L x)))
  (ho : ∀ x, Function.Surjective (L x))
  (hker : ∀ x, (L x).ker = ⊤)

local notation "K" => Phase1.KernelAtlasModel S W
local notation "A" => Phase1.bundleKernelPrebundle S W I V T L hL ho

/-- A row whose actual kernel is the whole fiber has its existing kernel
atlas smoothly identified with the original ambient bundle. -/
def kernelTotalDiffeomorphOfTop :
    letI := (A).totalSpaceTopology
    letI := (A).toFiberBundle
    Diffeomorph (I.prod 𝓘(ℝ, K)) (I.prod 𝓘(ℝ, S))
      (TotalSpace K (fun x => (L x).ker)) (TotalSpace S V) ∞ := by
  letI := (A).totalSpaceTopology
  letI := (A).toFiberBundle
  let e (x : B) := LinearIsometryEquiv.ofTop (V x) (L x).ker (hker x)
  let Ψ : TotalSpace K (fun x => (L x).ker) ≃ TotalSpace S V := {
    toFun := fun z => ⟨z.proj, e z.proj z.snd⟩
    invFun := fun z => ⟨z.proj, (e z.proj).symm z.snd⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  refine { toEquiv := Ψ, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · exact Phase1.bundleKernelTotalInclusion_contMDiff I S W V T L hL ho
  · apply (Phase1.bundleKernel_param_contMDiff_iff I S W V T L hL ho
      (I.prod 𝓘(ℝ, S)) Ψ.symm).mpr
    exact contMDiff_id

@[simp] theorem kernelTotalDiffeomorphOfTop_apply
    (z : TotalSpace K (fun x => (L x).ker)) :
    letI := (A).totalSpaceTopology
    letI := (A).toFiberBundle
    kernelTotalDiffeomorphOfTop S W V T L hL ho hker z =
      TotalSpace.mk' S z.proj (z.snd : V z.proj) := rfl

@[simp] theorem kernelTotalDiffeomorphOfTop_symm_apply_coe (z : TotalSpace S V) :
    letI := (A).totalSpaceTopology
    letI := (A).toFiberBundle
    (((kernelTotalDiffeomorphOfTop S W V T L hL ho hker).symm z).snd :
      V ((kernelTotalDiffeomorphOfTop S W V T L hL ho hker).symm z).proj) = z.snd := rfl

end FullKernel

section PrefixEndpoints

variable {G HB B F : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ G HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {q : ℕ} (H : (x : B) → V x →L[ℝ] EuclideanSpace ℝ (Fin q))
  (hH : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] EuclideanSpace ℝ (Fin q))) ∞
    (fun x => TotalSpace.mk' (F →L[ℝ] EuclideanSpace ℝ (Fin q)) x (H x)))
  (ho : ∀ x, Function.Surjective (H x))

local notation "E₀" => EuclideanSpace ℝ (Fin 0)
local notation "Eq" => EuclideanSpace ℝ (Fin q)
local notation "P₀" => fun x => heldPrefixRow (H x) (Nat.zero_le q)
local notation "Pq" => fun x => heldPrefixRow (H x) (Nat.le_refl q)
local notation "hP₀" => contMDiff_heldPrefixRow H hH (Nat.zero_le q)
local notation "hPq" => contMDiff_heldPrefixRow H hH (Nat.le_refl q)
local notation "ho₀" => fun x => heldPrefixRow_surjective (H x) (ho x) (Nat.zero_le q)
local notation "hoq" => fun x => heldPrefixRow_surjective (H x) (ho x) (Nat.le_refl q)
local notation "A₀" => Phase1.bundleKernelPrebundle F E₀ I V (Bundle.Trivial B E₀) P₀ hP₀ ho₀
local notation "Aq" => Phase1.bundleKernelPrebundle F Eq I V (Bundle.Trivial B Eq) Pq hPq hoq
local notation "AH" => Phase1.bundleKernelPrebundle F Eq I V (Bundle.Trivial B Eq) H hH ho
local notation "K₀" => Phase1.KernelAtlasModel F E₀
local notation "Kq" => Phase1.KernelAtlasModel F Eq

/-- The first actual prefix kernel is smoothly the original ambient
bundle, including a held table with zero rows. -/
def heldPrefixZeroDiffeomorph :
    letI := (A₀).totalSpaceTopology
    letI := (A₀).toFiberBundle
    Diffeomorph (I.prod 𝓘(ℝ, K₀)) (I.prod 𝓘(ℝ, F))
      (TotalSpace K₀ (fun x => (P₀ x).ker)) (TotalSpace F V) ∞ :=
  kernelTotalDiffeomorphOfTop F E₀ V (Bundle.Trivial B E₀) P₀ hP₀ ho₀
    (fun x => heldPrefixRow_zero_ker (H x))

/-- The last actual prefix kernel is the kernel of the same original
held table, with both original atlases explicitly retained. -/
def heldPrefixFullDiffeomorph :
    letI := (Aq).totalSpaceTopology
    letI := (Aq).toFiberBundle
    letI := (AH).totalSpaceTopology
    letI := (AH).toFiberBundle
    Diffeomorph (I.prod 𝓘(ℝ, Kq)) (I.prod 𝓘(ℝ, Kq))
      (TotalSpace Kq (fun x => (Pq x).ker)) (TotalSpace Kq (fun x => (H x).ker)) ∞ :=
  kernelTotalDiffeomorphOfEq F Eq Eq V (Bundle.Trivial B Eq) (Bundle.Trivial B Eq)
    Pq H hPq hH hoq ho (fun x => heldPrefixRow_full_ker (H x))

@[simp] theorem heldPrefixZeroDiffeomorph_apply
    (z : TotalSpace K₀ (fun x => (P₀ x).ker)) :
    letI := (A₀).totalSpaceTopology
    letI := (A₀).toFiberBundle
    heldPrefixZeroDiffeomorph H hH ho z = TotalSpace.mk' F z.proj (z.snd : V z.proj) := rfl

@[simp] theorem heldPrefixFullDiffeomorph_apply_coe
    (z : TotalSpace Kq (fun x => (Pq x).ker)) :
    letI := (Aq).totalSpaceTopology
    letI := (Aq).toFiberBundle
    letI := (AH).totalSpaceTopology
    letI := (AH).toFiberBundle
    ((heldPrefixFullDiffeomorph H hH ho z).snd : V (heldPrefixFullDiffeomorph H hH ho z).proj) =
      (z.snd : V z.proj) := rfl

end PrefixEndpoints

section PrefixSuccessor

variable {G HB B F : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ G HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {q j : ℕ} (H : (x : B) → V x →L[ℝ] EuclideanSpace ℝ (Fin q))
  (hH : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] EuclideanSpace ℝ (Fin q))) ∞
    (fun x => TotalSpace.mk' (F →L[ℝ] EuclideanSpace ℝ (Fin q)) x (H x)))
  (ho : ∀ x, Function.Surjective (H x)) (hj : j < q)

local notation "Ej" => EuclideanSpace ℝ (Fin j)
local notation "En" => EuclideanSpace ℝ (Fin (j + 1))
local notation "T" => Bundle.Trivial B Ej
local notation "R" => Bundle.Trivial B ℝ
local notation "P" => fun x => heldPrefixRow (H x) (Nat.le_of_lt hj)
local notation "N" => fun x => heldPrefixRow (H x) (Nat.succ_le_of_lt hj)
local notation "C" => fun x => heldNextRow (H x) hj
local notation "hP" => contMDiff_heldPrefixRow H hH (Nat.le_of_lt hj)
local notation "hN" => contMDiff_heldPrefixRow H hH (Nat.succ_le_of_lt hj)
local notation "hC" => contMDiff_heldNextRow H hH hj
local notation "hoP" => fun x => heldPrefixRow_surjective (H x) (ho x) (Nat.le_of_lt hj)
local notation "hoN" => fun x => heldPrefixRow_surjective (H x) (ho x) (Nat.succ_le_of_lt hj)
local notation "hor" => fun x => heldNextRow_on_prefix_surjective (H x) (ho x) hj
local notation "A" => Phase1.bundleKernelPrebundle F Ej I V T P hP hoP
local notation "AE" => Phase1.euclideanModelPrebundle A
local notation "EK" => EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ Ej))
local notation "KH" => Phase1.NestedRows.kernelFiber P
local notation "res" => Phase1.NestedRows.residual P C
local notation "stack" => Phase1.NestedRows.joint P C
local notation "JP" => WithLp 2 (Ej × ℝ)
local notation "TR" => Phase1.NestedRows.target T R
local notation "AP" => Phase1.jointHilbertPrebundle Ej ℝ T R
local notation "hstack" => Phase1.jointHilbertRows_contMDiff I Ej ℝ T R F V P C hP hC
local notation "hres" => Phase1.euclideanKernel_domRestrict_contMDiff I F Ej ℝ V T R P C hP hC hoP
local notation "AR" => Phase1.bundleKernelPrebundle EK ℝ I KH R res hres hor
local notation "hoStack" => Phase1.NestedRows.joint_surjective P C hoP hor
local notation "AS" => Phase1.bundleKernelPrebundle F JP I V TR stack hstack hoStack
local notation "AN" => Phase1.bundleKernelPrebundle F En I V (Bundle.Trivial B En) N hN hoN
local notation "KR" => Phase1.KernelAtlasModel EK ℝ
local notation "KN" => Phase1.KernelAtlasModel F En

/-- The iterated actual next-row kernel is smoothly the next prefix
kernel. This composes the original nested-kernel comparison with the
identity comparison of the same ambient submodules. -/
def heldPrefixSuccessorDiffeomorph :
    letI := (AP).totalSpaceTopology
    letI := (AP).toFiberBundle
    letI := (AP).toVectorBundle
    letI := Phase1.jointHilbertPrebundle_isContMDiff I Ej ℝ T R (k := ∞)
    letI := (AP).contMDiffVectorBundle (n := ∞) I
    letI := (AE).totalSpaceTopology
    letI := (AE).toFiberBundle
    letI := (AE).toVectorBundle
    letI := Phase1.bundleKernelPrebundle_isContMDiff F Ej I V T P hP hoP
    letI := Phase1.euclideanModelPrebundle_isContMDiff I A (k := ∞)
    letI := (AE).contMDiffVectorBundle (n := ∞) I
    letI := (AR).totalSpaceTopology
    letI := (AR).toFiberBundle
    letI := (AN).totalSpaceTopology
    letI := (AN).toFiberBundle
    Diffeomorph (I.prod 𝓘(ℝ, KR)) (I.prod 𝓘(ℝ, KN))
      (TotalSpace KR (fun x => (res x).ker))
      (TotalSpace KN (fun x => (N x).ker)) ∞ := by
  letI := (AP).totalSpaceTopology
  letI := (AP).toFiberBundle
  letI := (AP).toVectorBundle
  letI := Phase1.jointHilbertPrebundle_isContMDiff I Ej ℝ T R (k := ∞)
  letI := (AP).contMDiffVectorBundle (n := ∞) I
  letI := (AE).totalSpaceTopology
  letI := (AE).toFiberBundle
  letI := (AE).toVectorBundle
  letI := Phase1.bundleKernelPrebundle_isContMDiff F Ej I V T P hP hoP
  letI := Phase1.euclideanModelPrebundle_isContMDiff I A (k := ∞)
  letI := (AE).contMDiffVectorBundle (n := ∞) I
  letI := (AR).totalSpaceTopology
  letI := (AR).toFiberBundle
  letI := (AN).totalSpaceTopology
  letI := (AN).toFiberBundle
  letI := (AS).totalSpaceTopology
  letI := (AS).toFiberBundle
  have hker (x : B) : (stack x).ker = (N x).ker := by
    rw [ContinuousLinearMap.ker_prod]
    exact heldPrefixRow_succ_ker (H x) hj
  exact (Phase1.nestedKernelTotalDiffeomorph I F Ej ℝ V T R P C hP hC hoP hor).trans
    (kernelTotalDiffeomorphOfEq F JP En V TR (Bundle.Trivial B En)
      stack N hstack hN hoStack hoN hker)

end PrefixSuccessor

#print axioms kernelTotalDiffeomorphOfEq
#print axioms kernelTotalDiffeomorphOfEq_apply
#print axioms kernelTotalDiffeomorphOfEq_symm_apply
#print axioms kernelTotalDiffeomorphOfTop
#print axioms kernelTotalDiffeomorphOfTop_apply
#print axioms kernelTotalDiffeomorphOfTop_symm_apply_coe
#print axioms heldPrefixZeroDiffeomorph
#print axioms heldPrefixFullDiffeomorph
#print axioms heldPrefixZeroDiffeomorph_apply
#print axioms heldPrefixFullDiffeomorph_apply_coe
#print axioms heldPrefixSuccessorDiffeomorph

end CriticalEmbedding.NewBatch05
