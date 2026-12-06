module

public import CriticalEmbedding.ThirdBatch01.MovingRegisterRestriction
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.Projection

/-!
# Product coordinates for the symmetric register restriction

The free coordinate at a fixed pivot is the kernel of the original register
pullback. The other coordinate is the restriction to its selected columns.
This describes the full preimage of each rank test in manuscript lines 1322–1335.
-/

@[expose] public section

namespace CriticalEmbedding.ThirdBatch01

open Matrix

private theorem mem_symmetric_space {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (Q : Matrix I I K) :
    Q ∈ selfAdjointMatricesSubmodule (1 : Matrix I I K) ↔ Q.IsSymm := by
  simp only [mem_selfAdjointMatricesSubmodule, Matrix.IsSelfAdjoint, Matrix.IsAdjointPair,
    Matrix.mul_one, Matrix.one_mul, Matrix.IsSymm]

private def symmetric_pullback {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (U : Matrix I J K) :
    selfAdjointMatricesSubmodule (1 : Matrix I I K) →ₗ[K]
      selfAdjointMatricesSubmodule (1 : Matrix J J K) :=
  ((registerFormPullback U).domRestrict _).codRestrict _ fun Q => by
    apply (mem_symmetric_space _).mpr
    have hQ := (mem_symmetric_space _).mp Q.property
    change (U.transpose * Q.val * U).transpose = U.transpose * Q.val * U
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQ.eq, Matrix.mul_assoc]

variable {K M N : Type*} [Field K] [Fintype M] [Fintype N] [DecidableEq M]

/-- A pivot on the actual register gives product coordinates on symmetric forms.
The first coordinate belongs to the kernel of the original pullback. The second
tests the same rank at every threshold. -/
theorem registerSymmetricKernelCoordinates (A : Matrix M N K) {r : ℕ}
    (i : Fin r ↪ M) (j : Fin r ↪ N) (h : RegisterRestrictionAt A i j) :
    let S := selfAdjointMatricesSubmodule (1 : Matrix M M K)
    let T := selfAdjointMatricesSubmodule (1 : Matrix (Fin r) (Fin r) K)
    let Z := LinearMap.ker ((registerFormPullback A).domRestrict S)
    let C := A.submatrix id j
    ∃ (L : Matrix (Fin r) M K) (e : S ≃ₗ[K] Z × T),
      L * C = 1 ∧
      (∀ Q : S, ((e Q).2 : Matrix (Fin r) (Fin r) K) =
        registerFormPullback C (Q : Matrix M M K)) ∧
      (∀ (z : Z) (D : T), (e.symm (z,D) : Matrix M M K) =
        (z.1 : Matrix M M K) + registerFormPullback L (D : Matrix (Fin r) (Fin r) K)) ∧
      (∀ k : ℕ, e '' {Q : S | (registerFormPullback A (Q : Matrix M M K)).rank ≤ k} =
        (Set.univ : Set Z) ×ˢ {D : T | (D : Matrix (Fin r) (Fin r) K).rank ≤ k}) := by
  let S := selfAdjointMatricesSubmodule (1 : Matrix M M K)
  let T := selfAdjointMatricesSubmodule (1 : Matrix (Fin r) (Fin r) K)
  let Z := LinearMap.ker ((registerFormPullback A).domRestrict S)
  let C := A.submatrix id j
  let B := (A.submatrix i j)⁻¹ * A.submatrix i id
  obtain ⟨L, _, hA, hLC, _, htest, hsection, _, _⟩ := h
  change A = C * B at hA
  let p : S →ₗ[K] T := symmetric_pullback C
  let s : T →ₗ[K] S := symmetric_pullback L
  have hps (D : T) : p (s D) = D := Subtype.ext (hsection D.val)
  have hker : LinearMap.ker p = Z := by
    ext Q
    change p Q = 0 ↔ registerFormPullback A Q.val = 0
    constructor
    · intro hz
      have hsmall : registerFormPullback C Q.val = 0 :=
        congrArg (fun d : T => d.val) hz
      calc
        registerFormPullback A Q.val = registerFormPullback (C * B) Q.val :=
          congrArg (fun U : Matrix M N K => registerFormPullback U Q.val) hA
        _ = B.transpose * registerFormPullback C Q.val * B := by
          change (C * B).transpose * Q.val * (C * B) =
            B.transpose * (C.transpose * Q.val * C) * B
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hsmall, Matrix.mul_zero, Matrix.zero_mul]
    · intro hz
      apply Subtype.ext
      change registerFormPullback C Q.val = 0
      calc
        registerFormPullback C Q.val = (registerFormPullback A Q.val).submatrix j j :=
          (htest Q.val).1
        _ = (0 : Matrix N N K).submatrix j j :=
          congrArg (fun H : Matrix N N K => H.submatrix j j) hz
        _ = 0 := rfl
  have hpz (z : Z) : p z.val = 0 := by
    change z.val ∈ LinearMap.ker p
    rw [hker]
    exact z.property
  let g : S →ₗ[K] Z := (LinearMap.id - s.comp p).codRestrict Z fun Q => by
    rw [← hker]
    change p (Q - s (p Q)) = 0
    rw [map_sub, hps, sub_self]
  have hgz (z : Z) : g z.val = z := by
    apply Subtype.ext
    change z.val - s (p z.val) = z.val
    rw [hpz, map_zero, sub_zero]
  have hcompl : IsCompl (LinearMap.ker g) (LinearMap.ker p) := by
    rw [hker]
    exact (LinearMap.isCompl_of_proj hgz).symm
  let e : S ≃ₗ[K] Z × T := LinearMap.equivProdOfSurjectiveOfIsCompl g p
    (LinearMap.range_eq_of_proj hgz) (LinearMap.range_eq_top.mpr (fun d => ⟨s d, hps d⟩)) hcompl
  have hinv (z : Z) (D : T) : e.symm (z,D) = z.val + s D := by
    apply e.symm_apply_eq.mpr
    have hsum : p (z.val + s D) = D := by rw [map_add, hpz, hps, zero_add]
    change (z,D) = (g (z.val + s D), p (z.val + s D))
    apply Prod.ext
    · apply Subtype.ext
      change z.val = z.val + s D - s (p (z.val + s D))
      simp [hsum]
    · exact hsum.symm
  refine ⟨L, e, hLC, fun _ => rfl,
    fun z D => congrArg (fun Q : S => Q.val) (hinv z D), ?_⟩
  intro k
  rw [e.image_eq_preimage_symm]
  ext w
  have hread : registerFormPullback C (e.symm w).val = w.2.val :=
    congrArg (fun a : Z × T => a.2.val) (e.apply_symm_apply w)
  change (registerFormPullback A (e.symm w).val).rank ≤ k ↔
    w.1 ∈ (Set.univ : Set Z) ∧ w.2.val.rank ≤ k
  rw [(htest (e.symm w).val).2, hread]
  exact ⟨fun hle => ⟨Set.mem_univ _, hle⟩, fun hw => hw.2⟩

end CriticalEmbedding.ThirdBatch01
