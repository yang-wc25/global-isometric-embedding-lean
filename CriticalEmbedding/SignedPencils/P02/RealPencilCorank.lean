import CriticalEmbedding.SignedPencils.P02.AbsolutePencilDimension
import CriticalEmbedding.SignedPencils.P02.HardyDivisibility
import CriticalEmbedding.SignedPencils.P02.PencilCorankContradiction
import CriticalEmbedding.SignedPencils.P02.StressPencilGapCover

/-!
# The real high-corank pencil theorem and its intrinsic held-stress output

The projective gap calculation produces a positive annihilator which is
smaller than the divisor forced by the actual Hardy index. Their contradiction
proves the manuscript's original claim on every prescribed real test plane.
The last theorems apply it to the actual held residual map and return its
intrinsic left and right kernels; no global frame on a manifold is used.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Module
open SignedPencilScratch (pencilTestDim kernelForm pencilAt leftAt rightAt)

universe u

/-- The fixed manuscript statement, with no K-theory, homotopy, divisor
or pencil rank-drop assumption remaining in the theorem's parameters. -/
theorem realPencilHighCorank : SignedPencilScratch.RealPencilHighCorankClaim.{u} := by
  intro n c hc hcn V _ _ A D hD
  by_contra hNo
  obtain ⟨hm,_,_,hnot,hann⟩ := noDrop_oddSphere_obstruction hc hcn A D hD hNo
  exact hnot (oddSphere_line_divisibility hm hann)

theorem exists_highCorank_on_testPlane {V : Type u} [AddCommGroup V] [Module ℝ V]
    {n c : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n)
    (A : V →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (D : Submodule ℝ V)
    (hD : finrank ℝ D = pencilTestDim c n + 1) :
    ∃ v : D, v ≠ 0 ∧ (A (v : V)).rank + c ≤ n :=
  realPencilHighCorank n c hc hcn V A D hD

/-- A larger finite real parameter space contains a test plane of the
required dimension; its inclusion is explicitly used in the pencil. -/
theorem exists_highCorank_of_parameter_dimension {V : Type u}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n c : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n)
    (A : V →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hdim : pencilTestDim c n + 1 ≤ finrank ℝ V) :
    ∃ v : V, v ≠ 0 ∧ (A v).rank + c ≤ n := by
  let d := pencilTestDim c n + 1
  have hdim' : finrank ℝ (Fin d → ℝ) ≤ finrank ℝ V := by simpa [d] using hdim
  obtain ⟨e,he⟩ := finrank_le_iff_exists_linearMap.mp hdim'
  obtain ⟨v,hv,hr⟩ := exists_highCorank_on_testPlane hc hcn (A.comp e)
    (⊤ : Submodule ℝ (Fin d → ℝ)) (by simp [d])
  refine ⟨e v, ?_, hr⟩
  intro hz
  apply hv
  apply Subtype.ext
  exact he (hz.trans e.map_zero.symm)

section HeldStress

variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)

/-- The two intrinsic kernels of the actual square held pencil have
the same dimension, by transposition in independently chosen finite bases. -/
theorem held_left_right_finrank_eq {n : ℕ} (hn : finrank ℝ X = n)
    (hK : finrank ℝ C.ker = n) (u : X) :
    finrank ℝ (leftAt W C u) = finrank ℝ (rightAt W C u) := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  letI : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ
  let bX := Module.finBasisOfFinrankEq ℝ X hn
  let bK := Module.finBasisOfFinrankEq ℝ C.ker hK
  let L : C.ker →ₗ[ℝ] Module.Dual ℝ X := (kernelForm W C).flip u
  let M := heldMatrixPencil W C bX bK u
  have ht : LinearMap.toMatrix bK bX.dualBasis L = M.transpose := by
    ext i j
    change LinearMap.toMatrix bK bX.dualBasis L i j =
      heldMatrixPencil W C bX bK u j i
    rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr, heldMatrixPencil_entry]
    rfl
  have hr : M.transpose.rank = finrank ℝ L.range := by
    rw [← ht, Matrix.rank_eq_finrank_range_toLin _ bX.dualBasis bK,
      Matrix.toLin_toMatrix]
  have hleft := L.finrank_range_add_finrank_ker
  have hright := heldMatrixPencil_rank_add_right W C hn bX bK u
  rw [← hr, Matrix.rank_transpose, hK] at hleft
  change M.rank + finrank ℝ (leftAt W C u) = n at hleft
  change M.rank + finrank ℝ (rightAt W C u) = n at hright
  omega

/-- The P01 held-stress hypotheses pay the square-pencils hypotheses.
Both returned kernels belong to this same nonzero material covector. -/
theorem heldStressPencil_highCorank {n c : ℕ} (hn : finrank ℝ X = n)
    (hW : finrank ℝ W = 2*n-1) (hE : finrank ℝ E = n-1)
    (hC : Function.Surjective C) (hc : 1 ≤ c) (hcn : c ≤ n)
    (D : Submodule ℝ X) (hD : pencilTestDim c n + 1 ≤ finrank ℝ D) :
    ∃ u : D, u ≠ 0 ∧ c ≤ finrank ℝ (rightAt W C (u : X)) ∧
      c ≤ finrank ℝ (leftAt W C (u : X)) := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  letI : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ
  have hK := heldKernel_finrank W C hW hE hC
  let bX := Module.finBasisOfFinrankEq ℝ X hn
  let bK := Module.finBasisOfFinrankEq ℝ C.ker hK
  obtain ⟨u,hu,hr⟩ := exists_highCorank_of_parameter_dimension hc hcn
    ((heldMatrixPencil W C bX bK).comp D.subtype) hD
  have hright : c ≤ finrank ℝ (rightAt W C (u : X)) :=
    (heldMatrixPencil_drop_iff W C hn bX bK u).mp hr
  exact ⟨u,hu,hright,by rw [held_left_right_finrank_eq W C hn hK]; exact hright⟩

/-- The fixed corank used downstream is obtained without choosing a
material or stress trivialization beyond this individual fiber. -/
theorem heldStressPencil_corank96 {n : ℕ} (hn : finrank ℝ X = n)
    (hW : finrank ℝ W = 2*n-1) (hE : finrank ℝ E = n-1)
    (hC : Function.Surjective C) (hn96 : 96 ≤ n)
    (D : Submodule ℝ X) (hD : pencilTestDim 96 n + 1 ≤ finrank ℝ D) :
    ∃ u : D, u ≠ 0 ∧ 96 ≤ finrank ℝ (rightAt W C (u : X)) ∧
      96 ≤ finrank ℝ (leftAt W C (u : X)) :=
  heldStressPencil_highCorank W C hn hW hE hC (by omega) hn96 D hD

end HeldStress
end CriticalEmbedding.SignedPencils.P02

namespace CriticalEmbedding.SignedPencils

open Module

universe u

/-- Fix the threshold before any vector space, matrix pencil or test plane.
The prescribed ninth-dimensional subspace can already have been chosen
for the sign of a stress. -/
theorem absolute_realPencil_corank96 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
        ∀ A : V →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
          ∀ D : Submodule ℝ V, finrank ℝ D = n / 9 →
            ∃ v : D, v ≠ 0 ∧ (A (v : V)).rank + 96 ≤ n := by
  obtain ⟨N,hN⟩ := P02.absolutePencilDimension96
  refine ⟨N,?_⟩
  intro n hn V _ _ _ A D hD
  obtain ⟨hc,hd⟩ := hN n hn
  exact P02.exists_highCorank_of_parameter_dimension (by norm_num) hc
    (A.comp D.subtype) (by simpa only [hD] using hd)

end CriticalEmbedding.SignedPencils
