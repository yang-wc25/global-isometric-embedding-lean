import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Sym.Card

/-! The dimension of the existing bilinear self-adjoint matrix submodule
for the identity form. Ordinary transpose is used over every field. -/

namespace CriticalEmbedding.ThirdBatch04.GramRegularity

private theorem mem_identitySelfAdjoint_iff {K : Type*} [Field K] {a : ℕ}
    (A : Matrix (Fin a) (Fin a) K) :
    A ∈ selfAdjointMatricesSubmodule (1 : Matrix (Fin a) (Fin a) K) ↔
      A.transpose = A := by
  simp only [mem_selfAdjointMatricesSubmodule, Matrix.IsSelfAdjoint,
    Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul]

private noncomputable def symmetricMatrixEquivSym2 {K : Type*} [Field K] {a : ℕ} :
    (selfAdjointMatricesSubmodule (1 : Matrix (Fin a) (Fin a) K)) ≃ₗ[K]
      (Sym2 (Fin a) → K) where
  toFun A := Sym2.lift ⟨A.val, fun i j => by
    have h := (mem_identitySelfAdjoint_iff A.val).mp A.property
    exact (congrArg (fun M : Matrix (Fin a) (Fin a) K => M i j) h).symm⟩
  invFun f := ⟨fun i j => f s(i, j), by
    apply (mem_identitySelfAdjoint_iff _).mpr
    ext i j
    exact congrArg f Sym2.eq_swap⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    rfl
  right_inv f := by
    funext q
    induction q using Sym2.ind with
    | _ i j => rfl
  map_add' A B := by
    funext q
    induction q using Sym2.ind with
    | _ i j => rfl
  map_smul' c A := by
    funext q
    induction q using Sym2.ind with
    | _ i j => rfl

/-- Symmetric matrices have the exact number of independent affine Gram
equations, including the empty matrix. No characteristic-zero assumption
is needed for this dimension statement. -/
theorem symmetricMatrix_finrank {K : Type*} [Field K] {a : ℕ} :
    Module.finrank K (selfAdjointMatricesSubmodule
      (1 : Matrix (Fin a) (Fin a) K)) = a * (a + 1) / 2 := by
  rw [symmetricMatrixEquivSym2.finrank_eq, Module.finrank_pi, Sym2.card,
    Fintype.card_fin, Nat.choose_two_right]
  simp [Nat.mul_comm]

end CriticalEmbedding.ThirdBatch04.GramRegularity
