import CriticalEmbedding.ThirdBatch01.MovingRegisterKernel
import CriticalEmbedding.ThirdBatch04.GramRegularity.Dimension
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Dimension of the kernel of the actual symmetric register restriction -/

namespace CriticalEmbedding.ThirdBatch01

open Matrix

/-- Transport the dimension formula on `Fin` along simultaneous reindexing of
the two matrix indices. -/
private theorem indexedSymmetricFinrank (K M : Type*)
    [Field K] [Fintype M] [DecidableEq M] :
    Module.finrank K (selfAdjointMatricesSubmodule (1 : Matrix M M K)) =
      Fintype.card M * (Fintype.card M + 1) / 2 := by
  let e := Fintype.equivFin M
  let T := selfAdjointMatricesSubmodule
    (1 : Matrix (Fin (Fintype.card M)) (Fin (Fintype.card M)) K)
  let S := selfAdjointMatricesSubmodule (1 : Matrix M M K)
  let reindex := Matrix.reindexLinearEquiv K K e e
  have hmap : S.map reindex.toLinearMap = T := by
    ext B
    rw [Submodule.mem_map_equiv]
    simp only [S, T, mem_selfAdjointMatricesSubmodule, Matrix.IsSelfAdjoint,
      Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul]
    change (Matrix.reindex e.symm e.symm B).IsSymm ↔ B.IsSymm
    exact Matrix.isSymm_reindex_iff e.symm
  exact (reindex.ofSubmodules S T hmap).finrank_eq.trans
    (ThirdBatch04.GramRegularity.symmetricMatrix_finrank (K := K) (a := Fintype.card M))

variable {K M N : Type*} [Field K] [Fintype M] [Fintype N] [DecidableEq M]

/-- On symmetric forms the kernel dimension and the symmetric dimension of
the actual register image add to the ambient symmetric dimension. -/
theorem registerSymmetricKernelFinrank (A : Matrix M N K) :
    Module.finrank K (LinearMap.ker ((registerFormPullback A).domRestrict
      (selfAdjointMatricesSubmodule (1 : Matrix M M K)))) +
        A.rank * (A.rank + 1) / 2 =
      Fintype.card M * (Fintype.card M + 1) / 2 := by
  obtain ⟨i, j, _, h⟩ := existsRegisterRestriction A
  obtain ⟨_, e, _⟩ := registerSymmetricKernelCoordinates A i j h
  let S := selfAdjointMatricesSubmodule (1 : Matrix M M K)
  let T := selfAdjointMatricesSubmodule (1 : Matrix (Fin A.rank) (Fin A.rank) K)
  let Z : Submodule K S := LinearMap.ker ((registerFormPullback A).domRestrict S)
  letI : Module.Free K Z := Module.Free.of_divisionRing K Z
  letI : Module.Free K T := Module.Free.of_divisionRing K T
  letI : FiniteDimensional K S := FiniteDimensional.finiteDimensional_submodule S
  letI : FiniteDimensional K Z := FiniteDimensional.finiteDimensional_submodule Z
  letI : FiniteDimensional K T := FiniteDimensional.finiteDimensional_submodule T
  have hp : Module.finrank K (Z × T) = Module.finrank K Z + Module.finrank K T :=
    Module.finrank_prod (R := K) (M := Z) (M' := T)
  have ht : Module.finrank K T = A.rank * (A.rank + 1) / 2 :=
    ThirdBatch04.GramRegularity.symmetricMatrix_finrank (K := K) (a := A.rank)
  have dim := e.finrank_eq
  change Module.finrank K S = Module.finrank K (Z × T) at dim
  rw [hp, ht] at dim
  exact dim.symm.trans (indexedSymmetricFinrank K M)

end CriticalEmbedding.ThirdBatch01
