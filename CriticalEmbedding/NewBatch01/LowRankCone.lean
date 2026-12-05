module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# Coordinate planes in the Schur rank cone

At one fixed material mark the Schur coordinates consist of an actual real
matrix and unrestricted free coordinates. The product basis below tests the
cone at the high node in the quadratic argument of the prescribed-metric paper.
-/

@[expose] public noncomputable section

namespace CriticalEmbedding.NewBatch01

/-- The cone on which the first nonzero Taylor term is tested. -/
def schurCone (r d : ℕ) : Set (Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)) :=
  {x | x.1.rank ≤ r - 2}

/-- The entry basis of the Schur block together with the free coordinate basis. -/
def schurBasis (r d : ℕ) :
    Module.Basis ((Fin r × Fin r) ⊕ Fin d) ℝ (Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)) :=
  (Matrix.stdBasis ℝ (Fin r) (Fin r)).prod (Pi.basisFun ℝ (Fin d))

theorem zero_mem_schurCone (r d : ℕ) :
    (0 : Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)) ∈ schurCone r d := by
  change (0 : Matrix (Fin r) (Fin r) ℝ).rank ≤ r - 2
  simp

/-- Scaling a Schur direction stays in the cone, including at parameter zero. -/
theorem smul_mem_schurCone {r d : ℕ} {x : Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)}
    (hx : x ∈ schurCone r d) (t : ℝ) : t • x ∈ schurCone r d := by
  by_cases ht : t = 0
  · simpa [ht] using zero_mem_schurCone r d
  · change (t • x.1).rank ≤ r - 2
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ht)]
    exact hx

/-- A matrix supported in two specified positions has at most two nonzero rows.
The two indices and the two coefficients may coincide or be zero. -/
theorem rank_add_single_le_two {r : ℕ} (i j : Fin r × Fin r) (a t : ℝ) :
    (Matrix.single i.1 i.2 a + Matrix.single j.1 j.2 t).rank ≤ 2 := by
  apply le_trans (Matrix.rank_le_card_of_support_subset _ {i.1, j.1} ?_) Finset.card_le_two
  rw [Function.support_subset_iff']
  intro k hk
  have hi : i.1 ≠ k := fun h => hk (by simp [h])
  have hj : j.1 ≠ k := fun h => hk (by simp [h])
  funext l
  simp [Matrix.row, Matrix.single_apply_of_row_ne hi, Matrix.single_apply_of_row_ne hj]

/-- The whole free-coordinate space is allowed over every two-position matrix. -/
theorem single_pair_mem_schurCone {r d : ℕ} (hr : 4 ≤ r)
    (i j : Fin r × Fin r) (a t : ℝ) (y : Fin d → ℝ) :
    (Matrix.single i.1 i.2 a + Matrix.single j.1 j.2 t, y) ∈ schurCone r d := by
  exact (rank_add_single_le_two i j a t).trans (by omega)

/-- Each coordinate two-plane in the full Schur product is contained in the cone.
The statement also tests mixed matrix/free planes, free/free planes and axes. -/
theorem schurBasis_pair_mem_schurCone {r d : ℕ} (hr : 4 ≤ r)
    (i j : (Fin r × Fin r) ⊕ Fin d) (a t : ℝ) :
    a • schurBasis r d i + t • schurBasis r d j ∈ schurCone r d := by
  change (a • (schurBasis r d i).1 + t • (schurBasis r d j).1).rank ≤ r - 2
  have h : 2 ≤ r - 2 := by omega
  have entry (p : Fin r × Fin r) :
      Matrix.stdBasis ℝ (Fin r) (Fin r) p = Matrix.single p.1 p.2 1 :=
    Matrix.stdBasis_eq_single ℝ p.1 p.2
  rcases i with i | i <;> rcases j with j | j
  · simpa [schurBasis, Module.Basis.prod_apply_inl_fst, entry,
      Matrix.smul_single] using (rank_add_single_le_two i j a t).trans h
  · simpa [schurBasis, Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inr_fst,
      entry, Matrix.smul_single] using (rank_add_single_le_two i i a 0).trans h
  · simpa [schurBasis, Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inr_fst,
      entry, Matrix.smul_single] using (rank_add_single_le_two j j 0 t).trans h
  · simp [schurBasis]

end CriticalEmbedding.NewBatch01
