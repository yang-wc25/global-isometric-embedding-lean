import CriticalEmbedding.SignedPencils.Checks.Pointwise
import CriticalEmbedding.SignedPencils.P02.TestPlaneGapCover
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.Module.NatInt

/-!
# The projective gap cover of the held stress pencil

At a fixed material mark the residual map is an onto map on the held
space of bilinear forms. Its kernel indexes the *rows* of the pencil,
while covectors index its columns. Choosing coordinates respects both
kernels. In particular the no-drop hypothesis used in the projective
cover argument may be stated entirely in terms of the actual right
kernel at every nonzero covector of the chosen test plane.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Module Set
open SignedPencilScratch (kernelForm pencilAt leftAt rightAt pencilTestDim)

variable {X E : Type*} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup E] [Module ℝ E]
variable (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)

/-- The parameter of the actual held pencil enters linearly. -/
def heldPencil : X →ₗ[ℝ] (X →ₗ[ℝ] Module.Dual ℝ C.ker) where
  toFun := pencilAt W C
  map_add' u v := by
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro q
    change kernelForm W C q (u + v) b = kernelForm W C q u b + kernelForm W C q v b
    simp
  map_smul' t u := by
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro q
    change kernelForm W C q (t • u) b = t • kernelForm W C q u b
    simp

theorem heldPencil_apply (u b : X) (q : C.ker) :
    heldPencil W C u b q = (q.val.val : LinearMap.BilinForm ℝ X) u b := rfl

/-- With the dual frame on the row side, the entries are evaluations
of the actual kernel forms without any metric on the stress space. -/
def heldMatrixPencil {n : ℕ} (bX : Basis (Fin n) ℝ X)
    (bK : Basis (Fin n) ℝ C.ker) : X →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (LinearMap.toMatrix bX bK.dualBasis).toLinearMap.comp (heldPencil W C)

theorem heldMatrixPencil_entry {n : ℕ} (bX : Basis (Fin n) ℝ X)
    (bK : Basis (Fin n) ℝ C.ker) (u : X) (i j : Fin n) :
    heldMatrixPencil W C bX bK u i j = kernelForm W C (bK i) u (bX j) := by
  change (LinearMap.toMatrix bX bK.dualBasis (heldPencil W C u)) i j = _
  rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr] <;> rfl

theorem mem_heldRight_iff {n : ℕ} (bK : Basis (Fin n) ℝ C.ker) (u b : X) :
    b ∈ rightAt W C u ↔ ∀ i, kernelForm W C (bK i) u b = 0 := by
  change pencilAt W C u b = 0 ↔ _
  constructor
  · intro h i
    exact DFunLike.congr_fun h (bK i)
  · intro h
    apply bK.ext
    exact h

theorem mem_heldLeft_iff {n : ℕ} (bX : Basis (Fin n) ℝ X) (u : X) (q : C.ker) :
    q ∈ leftAt W C u ↔ ∀ j, kernelForm W C q u (bX j) = 0 := by
  change kernelForm W C q u = 0 ↔ _
  constructor
  · intro h j
    exact DFunLike.congr_fun h (bX j)
  · intro h
    apply bX.ext
    exact h

theorem heldMatrixPencil_rank {n : ℕ} (bX : Basis (Fin n) ℝ X)
    (bK : Basis (Fin n) ℝ C.ker) (u : X) :
    (heldMatrixPencil W C bX bK u).rank = finrank ℝ (pencilAt W C u).range := by
  rw [Matrix.rank_eq_finrank_range_toLin _ bK.dualBasis bX]
  change finrank ℝ ((Matrix.toLin bX bK.dualBasis)
    ((LinearMap.toMatrix bX bK.dualBasis) (heldPencil W C u))).range = _
  rw [Matrix.toLin_toMatrix] <;> rfl

variable [FiniteDimensional ℝ X]

/-- Rank plus the dimension of the intrinsic right kernel is the size
of the square matrix, for any independently chosen frames. -/
theorem heldMatrixPencil_rank_add_right {n : ℕ} (hn : finrank ℝ X = n)
    (bX : Basis (Fin n) ℝ X) (bK : Basis (Fin n) ℝ C.ker) (u : X) :
    (heldMatrixPencil W C bX bK u).rank + finrank ℝ (rightAt W C u) = n := by
  rw [heldMatrixPencil_rank]
  exact (pencilAt W C u).finrank_range_add_finrank_ker.trans hn

/-- The square size on the stress side follows from the held dimension
and surjectivity of the actual residual measurement. -/
theorem heldKernel_finrank {n : ℕ} (hW : finrank ℝ W = 2 * n - 1)
    (hE : finrank ℝ E = n - 1) (hC : Function.Surjective C) :
    finrank ℝ C.ker = n := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  have h : finrank ℝ C.range + finrank ℝ C.ker = finrank ℝ W :=
    LinearMap.finrank_range_add_finrank_ker C
  rw [LinearMap.range_eq_top.mpr hC] at h
  simp only [finrank_top, hE, hW] at h
  omega

theorem heldMatrixPencil_drop_iff {n c : ℕ} (hn : finrank ℝ X = n)
    (bX : Basis (Fin n) ℝ X) (bK : Basis (Fin n) ℝ C.ker) (u : X) :
    (heldMatrixPencil W C bX bK u).rank + c ≤ n ↔
      c ≤ finrank ℝ (rightAt W C u) := by
  have h := heldMatrixPencil_rank_add_right W C hn bX bK u
  omega

/-- Transport of the no-drop condition includes every nonzero vector of
the test plane. Neither its inclusion nor its original stress pencil is
changed when passing to the Euclidean coordinate model. -/
theorem held_noDrop_iff {n c : ℕ} (hn : finrank ℝ X = n)
    (bX : Basis (Fin n) ℝ X) (bK : Basis (Fin n) ℝ C.ker) (D : Submodule ℝ X) :
    (¬ ∃ v : D, v ≠ 0 ∧ (heldMatrixPencil W C bX bK (v : X)).rank + c ≤ n) ↔
      ∀ v : D, v ≠ 0 → finrank ℝ (rightAt W C (v : X)) < c := by
  constructor
  · intro h v hv
    apply Nat.lt_of_not_ge
    intro hr
    exact h ⟨v, hv, (heldMatrixPencil_drop_iff W C hn bX bK v).mpr hr⟩
  · rintro h ⟨v, hv, hr⟩
    exact (Nat.not_le_of_gt (h v hv)) ((heldMatrixPencil_drop_iff W C hn bX bK v).mp hr)

/-- The compact projective gap cover associated to the original P01
fiber. The output records the two actual frames, the model of the given
test plane, and the subordinate spectral gaps of this very pencil. -/
theorem heldStressPencil_gapCover {n c : ℕ} (hn : finrank ℝ X = n)
    (hW : finrank ℝ W = 2 * n - 1) (hE : finrank ℝ E = n - 1)
    (hC : Function.Surjective C) (hcn : c ≤ n) (D : Submodule ℝ X)
    (hD : finrank ℝ D = pencilTestDim c n + 1)
    (hNo : ∀ v : D, v ≠ 0 → finrank ℝ (rightAt W C (v : X)) < c) :
    let m := pencilTestDim c n + 1
    ∃ (bX : Basis (Fin n) ℝ X) (bK : Basis (Fin n) ℝ C.ker)
      (e : PencilCoordinates m ≃ₗ[ℝ] D)
      (Y : Fin c → Set (ProjectiveTestPlane (PencilCoordinates m))),
      (⋃ j, Y j = univ) ∧ (∀ j, IsClosed (Y j) ∧ IsCompact (Y j)) ∧
        ∀ j, Y j ⊆ {x | singularGap n j (fun i =>
          projectiveSingularValue (coordinatePencil (heldMatrixPencil W C bX bK) D e) i x)} := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  letI : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ
  let bX := Module.finBasisOfFinrankEq ℝ X hn
  let bK := Module.finBasisOfFinrankEq ℝ C.ker (heldKernel_finrank W C hW hE hC)
  refine ⟨bX, bK, ?_⟩
  exact testPlaneGapCover hcn (heldMatrixPencil W C bX bK) D hD
    ((held_noDrop_iff W C hn bX bK D).mpr hNo)

#print axioms heldMatrixPencil_entry
#print axioms heldMatrixPencil_rank_add_right
#print axioms heldStressPencil_gapCover

end CriticalEmbedding.SignedPencils.P02
