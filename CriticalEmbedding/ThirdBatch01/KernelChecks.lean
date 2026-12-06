import CriticalEmbedding.ThirdBatch01.MovingRegisterKernelDimension
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finite

open CriticalEmbedding.ThirdBatch01 Matrix
open scoped Matrix

-- At an empty pivot, the product identity still transports the rank-zero test.
example :
    let A := (0 : Matrix (Fin 2) (Fin 3) (ZMod 2))
    let S := selfAdjointMatricesSubmodule (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))
    let Z := LinearMap.ker ((registerFormPullback A).domRestrict S)
    let T := selfAdjointMatricesSubmodule (1 : Matrix (Fin 0) (Fin 0) (ZMod 2))
    ∃ e : S ≃ₗ[ZMod 2] Z × T,
      e '' {Q : S | (registerFormPullback A (Q : Matrix (Fin 2) (Fin 2) (ZMod 2))).rank ≤ 0} =
        (Set.univ : Set Z) ×ˢ {D : T | (D : Matrix (Fin 0) (Fin 0) (ZMod 2)).rank ≤ 0} := by
  let A := (0 : Matrix (Fin 2) (Fin 3) (ZMod 2))
  let i : Fin 0 ↪ Fin 2 := Function.Embedding.ofIsEmpty
  let j : Fin 0 ↪ Fin 3 := Function.Embedding.ofIsEmpty
  have hminor : (A.submatrix i j).det ≠ 0 := by
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have hr : A.rank ≤ 0 := (show A.rank = 0 from Matrix.rank_zero).le
  obtain ⟨_, e, _, _, _, htransport⟩ :=
    registerSymmetricKernelCoordinates A i j (registerRestrictionAtPivot A i j hminor hr)
  exact ⟨e, htransport 0⟩

-- The dimension formula gives the zero submodule for every invertible register.
example {K M : Type*} [Field K] [Fintype M] [DecidableEq M]
    (A : Matrix M M K) (hA : IsUnit A) :
    LinearMap.ker ((registerFormPullback A).domRestrict
      (selfAdjointMatricesSubmodule (1 : Matrix M M K))) = ⊥ := by
  have h := registerSymmetricKernelFinrank A
  rw [Matrix.rank_of_isUnit A hA] at h
  apply Submodule.finrank_eq_zero.mp
  exact Nat.add_right_cancel (h.trans (Nat.zero_add _).symm)

set_option pp.universes true in
set_option pp.explicit true in
#check @registerSymmetricKernelCoordinates

set_option pp.universes true in
set_option pp.explicit true in
#check @registerSymmetricKernelFinrank

#print axioms registerSymmetricKernelCoordinates
#print axioms registerSymmetricKernelFinrank
