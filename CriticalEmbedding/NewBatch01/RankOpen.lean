module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix

/-!
# Rank on rectangular Schur factors

Mathlib's rank-openness theorem for continuous linear maps pulls back along the
matrix action. At a full-rank factor pair the product has exactly the intervening
dimension, and this equality persists on an open neighborhood of the same pair.
-/

@[expose] public noncomputable section

namespace CriticalEmbedding.NewBatch01

open scoped Topology

/-- The lower bound on the rank of an actual real rectangular matrix is open
in its entry coordinates. -/
theorem isOpen_matrix_rank_ge (m n k : ℕ) :
    IsOpen {A : Matrix (Fin m) (Fin n) ℝ | k ≤ A.rank} := by
  let op (A : Matrix (Fin m) (Fin n) ℝ) :
      (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) := A.mulVecLin.toContinuousLinearMap
  have hop : Continuous op := by
    apply continuous_clm_apply.mpr
    intro v
    exact continuous_id.matrix_mulVec continuous_const
  have lopen := isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := Fin n → ℝ) (F := Fin m → ℝ) k
  convert lopen.preimage hop using 1
  ext A
  change k ≤ Module.finrank ℝ A.mulVecLin.range ↔ (k : Cardinal) ≤ Module.rank ℝ A.mulVecLin.range
  rw [← Module.finrank_eq_rank]
  norm_cast

/-- An injection from the middle space followed after a surjection onto it
gives product rank equal to its full dimension. -/
theorem rank_mul_eq_middle {m n k : ℕ} (U : Matrix (Fin m) (Fin k) ℝ)
    (V : Matrix (Fin k) (Fin n) ℝ) (hU : U.rank = k) (hV : V.rank = k) :
    (U * V).rank = k := by
  have lower := Matrix.rank_mul_ge U V
  rw [hU, hV, Fintype.card_fin] at lower
  have upper := (Matrix.rank_mul_le_left U V).trans U.rank_le_width
  omega

/-- The set of pairs producing exact middle rank is open. Any full-rank pair
belongs to it, even when the outer dimensions differ. -/
theorem isOpen_factor_product_rank_eq (m n k : ℕ) :
    IsOpen {p : Matrix (Fin m) (Fin k) ℝ × Matrix (Fin k) (Fin n) ℝ |
      (p.1 * p.2).rank = k} := by
  have hc : Continuous (fun p : Matrix (Fin m) (Fin k) ℝ × Matrix (Fin k) (Fin n) ℝ =>
    p.1 * p.2) := continuous_fst.matrix_mul continuous_snd
  convert (isOpen_matrix_rank_ge m n k).preimage hc using 1
  ext p
  change (p.1 * p.2).rank = k ↔ k ≤ (p.1 * p.2).rank
  exact ⟨fun h => h.ge, fun h => le_antisymm ((Matrix.rank_mul_le_left _ _).trans p.1.rank_le_width) h⟩

end CriticalEmbedding.NewBatch01
