module

public import CriticalEmbedding.Coefficients.Continuation.MovingRatioNonopen
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Fin.Embedding

/-! An explicit high-ambient-rank version of the compact-mark obstruction.
Dimension 400 gives the manuscript's register width 20 and ambient rank
threshold 388. This matrix family tests these rank conditions only. It does
not realize the manuscript's elected stress bundle or its coupling. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation.MovingImage

open Matrix Set Topology

abbrev PaddedIndex := Fin 20 ⊕ Fin 380

noncomputable def paddedImage (s : ℝ) : Matrix PaddedIndex (Fin 20) ℝ :=
  Matrix.fromRows (imageMatrix s) 0

noncomputable def paddedForm (u : ℝ) : Matrix PaddedIndex PaddedIndex ℝ :=
  Matrix.fromBlocks (formMatrix u) 0 0 (1 : Matrix (Fin 380) (Fin 380) ℝ)

/-- The image parametrization in 400 coordinates has precisely its old rank. -/
theorem paddedImageRank (s : ℝ) : (paddedImage s).rank = Module.finrank ℝ (currentImage s) := by
  change (paddedImage s).rank = (imageMatrix s).rank
  let B : Matrix PaddedIndex (Fin 20) ℝ := Matrix.fromRows 1 0
  have h : paddedImage s = B * imageMatrix s := by simp [B, paddedImage, Matrix.fromRows_mul]
  apply le_antisymm
  · rw [h]
    exact Matrix.rank_mul_le_right _ _
  · exact (paddedImage s).rank_submatrix_le Sum.inl id

/-- Eighteen old coordinates and 380 extra ones support unit diagonal
entries for every parameter, even when both remaining old entries vanish. -/
theorem paddedAmbientRank (u : ℝ) : 398 ≤ (paddedForm u).rank := by
  classical
  let a := Sum.elim (formWeights u) (fun _ : Fin 380 => (1 : ℝ))
  have hform : paddedForm u = diagonal a := by
    rw [paddedForm, formMatrix, ← Matrix.diagonal_one, Matrix.fromBlocks_diagonal]
  rw [hform, Matrix.rank_diagonal]
  let e : Fin 18 ⊕ Fin 380 ↪ PaddedIndex :=
    (Fin.castLEEmb (show 18 ≤ 20 by decide)).sumMap (Function.Embedding.refl _)
  have hunit (j : Fin 18 ⊕ Fin 380) : a (e j) = 1 := by
    cases j with
    | inl i =>
      change formWeights u (Fin.castLE (by decide) i) = 1
      simp [formWeights, i.isLt]
    | inr i => rfl
  let f (j : Fin 18 ⊕ Fin 380) : {j : PaddedIndex // a j ≠ 0} :=
    ⟨e j, (hunit j).trans_ne one_ne_zero⟩
  have hf : Function.Injective f := fun _ _ h => e.injective (congrArg Subtype.val h)
  simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- The actual rectangular, double-sided pullback has the same twenty
coordinate matrix as the original example. -/
theorem paddedCompression (s u : ℝ) :
    (paddedImage s).transpose * paddedForm u * paddedImage s = formMatrix u := by
  simpa only [paddedImage, paddedForm, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero] using mixedBilinearPullback s u

theorem paddedFamilyContinuous :
    Continuous (fun z : ℝ × ℝ => (paddedImage z.2, paddedForm (z.2 - z.1))) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    cases i with
    | inl i => exact (continuous_apply j).comp ((continuous_apply i).comp (matrixFamilyContinuous.1.comp continuous_snd))
    | inr i => exact continuous_const
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact (continuous_apply j).comp ((continuous_apply i).comp (matrixFamilyContinuous.2.comp (continuous_snd.sub continuous_fst)))
      | inr j => exact continuous_const
    | inr i =>
      cases j <;> exact continuous_const

/-- The ambient rank stays at least 97 percent throughout the family.
The strict moving-image ratio holds at the base and fails somewhere on the
compact interval for a perturbation in each neighborhood of zero. -/
theorem paddedHighRankRatioFailure :
    (∀ t s : ℝ, 388 ≤ (paddedForm (s - t)).rank) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, 9 * (paddedImage s).rank <
      10 * ((paddedImage s).transpose * paddedForm s * paddedImage s).rank) ∧
    ∀ U ∈ 𝓝 (0 : ℝ), ∃ t ∈ U, 0 < t ∧ ∃ s ∈ Icc (0 : ℝ) 1,
      ¬ 9 * (paddedImage s).rank <
        10 * ((paddedImage s).transpose * paddedForm (s - t) * paddedImage s).rank := by
  refine ⟨fun t s => (show 388 ≤ 398 by decide).trans (paddedAmbientRank _), ?_, ?_⟩
  · intro s hs
    simpa only [paddedImageRank, paddedCompression, actualBilinearPullback] using
      varyingCompressionCounterexample.1 s hs
  · intro U hU
    simpa only [paddedImageRank, paddedCompression, mixedBilinearPullback] using
      ratioFailureInEveryNeighborhood U hU

#print axioms paddedImageRank
#print axioms paddedAmbientRank
#print axioms paddedCompression
#print axioms paddedFamilyContinuous
#print axioms paddedHighRankRatioFailure

end CriticalEmbedding.Coefficients.Continuation.MovingImage
