module

import CriticalEmbedding.ThirdBatch01.MovingRegisterAnalyticPivot
import Mathlib.Analysis.Matrix.Normed

open CriticalEmbedding.ThirdBatch01 Matrix Set
open scoped Matrix.Norms.Frobenius

local notation "Mat₁" => Matrix (Fin 1) (Fin 1) ℂ
local notation "Sym₁" => selfAdjointMatricesSubmodule (1 : Mat₁)

-- The empty pivot chart is everywhere defined. Its rank test still selects rank-zero A.
example :
    let i : Fin 0 ↪ Fin 1 := Function.Embedding.ofIsEmpty
    let E := (1 : Mat₁).submatrix (Equiv.refl (Fin 1)) i
    let Z := LinearMap.ker ((registerFormPullback E).domRestrict Sym₁)
    let T := selfAdjointMatricesSubmodule (1 : Matrix (Fin 0) (Fin 0) ℂ)
    ∃ e : OpenPartialHomeomorph (Mat₁ × Sym₁) (Mat₁ × Z × T),
      e.source = univ ∧ e.target = univ ∧
      e '' {x : Mat₁ × Sym₁ | x.1.rank = 0 ∧ (registerFormPullback x.1 x.2.val).rank ≤ 0} =
        {w : Mat₁ × Z × T | w.1.rank = 0 ∧ w.2.2.val.rank ≤ 0} := by
  let i : Fin 0 ↪ Fin 1 := Function.Embedding.ofIsEmpty
  obtain ⟨e, hs, ht, _, _, _, _, hbad⟩ := registerRestrictionAnalyticPivotChart (𝕜 := ℂ) i i
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [hs]
    ext x
    simp [Matrix.det_isEmpty]
  · rw [ht]
    ext w
    simp [Matrix.det_isEmpty]
  · simpa only [Set.mem_ofPred_eq, Matrix.det_isEmpty,
      and_iff_right (one_ne_zero : (1 : ℂ) ≠ 0)] using hbad 0

-- For the one-by-one matrix [I], ordinary transpose gives -Q, while conjugating I
-- would give +Q. Read the sign from the same chart whose forward map is globally analytic.
example :
    let i := Function.Embedding.refl (Fin 1)
    let E := (1 : Mat₁).submatrix (Equiv.refl (Fin 1)) i
    let Z := LinearMap.ker ((registerFormPullback E).domRestrict Sym₁)
    let A : Mat₁ := fun _ _ => Complex.I
    ∃ e : OpenPartialHomeomorph (Mat₁ × Sym₁) (Mat₁ × Z × Sym₁),
      AnalyticOnNhd ℂ e univ ∧
      ∀ Q : Sym₁, (e (A,Q)).2.2.val 0 0 = -(Q.val 0 0) := by
  let i := Function.Embedding.refl (Fin 1)
  let A : Mat₁ := fun _ _ => Complex.I
  obtain ⟨e, _, _, hglobal, _, hforward, _, _⟩ :=
    registerRestrictionAnalyticPivotChart (𝕜 := ℂ) i i
  refine ⟨e, hglobal, ?_⟩
  intro Q
  have hread := congrArg (fun H : Mat₁ => H 0 0) (hforward (A,Q)).2.2
  calc
    (e (A,Q)).2.2.val 0 0 = registerFormPullback (A.submatrix id i) Q.val 0 0 := hread
    _ = (Complex.I * Q.val 0 0) * Complex.I := by
      change ((A.submatrix id i).transpose * Q.val * (A.submatrix id i)) 0 0 = _
      simp only [Matrix.mul_apply, Fin.sum_univ_one]
      rfl
    _ = (Complex.I * Complex.I) * Q.val 0 0 := mul_right_comm _ _ _
    _ = -(Q.val 0 0) := by rw [Complex.I_mul_I, neg_one_mul]

set_option pp.universes true in
set_option pp.explicit true in
#check @registerRestrictionAnalyticPivotChart

#print axioms registerRestrictionAnalyticPivotChart
