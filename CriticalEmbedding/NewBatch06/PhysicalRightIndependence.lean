import CriticalEmbedding.NewBatch06.ConjugateInertia
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Ring

/-! A nonzero real physical Gram part rules out a degenerate real right pair.
This is a consequence of the existing table rank input, with no new election. -/

noncomputable section
open Matrix
open scoped Matrix

namespace CriticalEmbedding.NewBatch06

variable {ι κ : Type*} [Fintype ι]

private theorem proportional_columns_realGram_zero
    (A B : Matrix ι κ ℝ) (c d : ℝ) :
    (phaseRowGram (columnsOfRealImag (c • A) (d • A))
      (columnsOfRealImag (c • B) (d • B))).map Complex.re = 0 := by
  have hmul (U V : Matrix ι κ ℝ) (i j : κ) :
      (((columnsOfRealImag (c • U) (d • U))ᴴ *
        columnsOfRealImag (c • V) (d • V)) i j).im = 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.im_sum]
    apply Finset.sum_eq_zero
    intro k _
    change (c * U k i) * (d * V k j) + (-(d * U k i)) * (c * V k j) = 0
    ring
  ext i j
  simp [phaseRowGram, smul_eq_mul, hmul]

/-- Positive rank of the real part of the actual table pairing already
implies independence of the given two real right vectors. -/
theorem physical_right_pair_linearIndependent_of_rank_pos
    [Fintype κ] [DecidableEq κ]
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (X F : W →ₗ[ℝ] Matrix ι κ ℝ) (b₁ b₂ : W)
    (hrank : 0 < ((phaseRowGram (columnsOfRealImag (X b₁) (X b₂))
      (columnsOfRealImag (F b₁) (F b₂))).map Complex.re).rank) :
    LinearIndependent ℝ ![b₁,b₂] := by
  have hnot : (phaseRowGram (columnsOfRealImag (X b₁) (X b₂))
      (columnsOfRealImag (F b₁) (F b₂))).map Complex.re ≠ 0 := by
    intro hz
    rw [hz, Matrix.rank_zero] at hrank
    exact (Nat.lt_irrefl 0) hrank
  apply linearIndependent_fin2.mpr
  change b₂ ≠ 0 ∧ ∀ a : ℝ, a • b₂ ≠ b₁
  constructor
  · intro hb
    apply hnot
    simpa only [hb, map_zero, one_smul, zero_smul] using
      proportional_columns_realGram_zero (X b₁) (F b₁) 1 0
  · intro a ha
    apply hnot
    simpa only [← ha, map_smul, one_smul] using
      proportional_columns_realGram_zero (X b₂) (F b₂) a 1

end CriticalEmbedding.NewBatch06
