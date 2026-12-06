module

import CriticalEmbedding.ThirdBatch01.MovingRegisterRestriction
import Mathlib.Algebra.Field.ZMod

open CriticalEmbedding.ThirdBatch01 Matrix

-- Rank zero and characteristic two are genuine cases of the same producer.
example :
    ∃ (i : Fin 0 ↪ Fin 2) (j : Fin 0 ↪ Fin 3),
      ((0 : Matrix (Fin 2) (Fin 3) (ZMod 2)).submatrix i j).det ≠ 0 ∧
        RegisterRestrictionAt (0 : Matrix (Fin 2) (Fin 3) (ZMod 2)) i j := by
  let A : Matrix (Fin 2) (Fin 3) (ZMod 2) := 0
  let T (r : ℕ) : Prop := ∃ (i : Fin r ↪ Fin 2) (j : Fin r ↪ Fin 3),
    (A.submatrix i j).det ≠ 0 ∧ RegisterRestrictionAt A i j
  have h : T A.rank := existsRegisterRestriction A
  have hzero : A.rank = 0 := Matrix.rank_zero
  exact Eq.mp (congrArg T hzero) h

set_option pp.universes true in
set_option pp.explicit true in
#check @registerFormPullback
set_option pp.universes true in
set_option pp.explicit true in
#check @RegisterRestrictionAt
set_option pp.universes true in
set_option pp.explicit true in
#check @registerRestrictionAtPivot
set_option pp.universes true in
set_option pp.explicit true in
#check @existsRegisterRestriction

#print axioms registerFormPullback
#print axioms RegisterRestrictionAt
#print axioms registerRestrictionAtPivot
#print axioms existsRegisterRestriction
