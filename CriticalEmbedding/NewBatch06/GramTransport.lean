import CriticalEmbedding.NewBatch06.GramEigenvaluePair
import Mathlib.Analysis.Matrix.Order

/-! Square-root weighting and change of coordinates for the two-column
operator at TeX 1956–1957. In the Gaussian application the weight is the
imaginary part of the Hessian. -/

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace CriticalEmbedding.NewBatch06

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Columns weighted by the positive square root of the ambient form. -/
noncomputable def sqrtWeightedColumns (B : Matrix ι ι ℂ) (X : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 2) ℂ := CFC.sqrt B * X

theorem sqrtWeightedColumns_gram (B : Matrix ι ι ℂ) (hB : B.PosSemidef)
    (X : Matrix ι (Fin 2) ℂ) :
    twoColumnGram (sqrtWeightedColumns B X) = Xᴴ * B * X := by
  have hH : (CFC.sqrt B).IsHermitian := (CFC.sqrt_nonneg B).posSemidef.isHermitian
  have hs : CFC.sqrt B * CFC.sqrt B = B := by
    simpa only [pow_two] using CFC.sq_sqrt B hB.nonneg
  simp only [twoColumnGram, sqrtWeightedColumns, conjTranspose_mul, hH.eq]
  calc
    _ = Xᴴ * (CFC.sqrt B * CFC.sqrt B) * X := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hs]

/-- A strictly positive weight on an independent pair gives the strictly
positive physical Gram determinant appearing in the signed-root formulas. -/
theorem sqrtWeightedColumns_gramDet_pos (B : Matrix ι ι ℂ) (hB : B.PosDef)
    (X : Matrix ι (Fin 2) ℂ) (hX : Function.Injective X.mulVec) :
    0 < gramDet (sqrtWeightedColumns B X) := by
  apply gramDet_pos_of_posDef
  rw [sqrtWeightedColumns_gram B hB.posSemidef]
  exact hB.conjTranspose_mul_mul_same hX

/-- Pull the ambient weight back by L and push the two columns forward by L.
The Gram identity even holds for rectangular L. -/
theorem sqrtWeightedColumns_gram_pullback (B : Matrix ι ι ℂ) (hB : B.PosSemidef)
    (L : Matrix ι κ ℂ) (X : Matrix κ (Fin 2) ℂ) :
    twoColumnGram (sqrtWeightedColumns B (L * X)) =
      twoColumnGram (sqrtWeightedColumns (Lᴴ * B * L) X) := by
  rw [sqrtWeightedColumns_gram B hB,
    sqrtWeightedColumns_gram _ (hB.conjTranspose_mul_mul_same L)]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem sqrtWeightedColumns_spectrum_pullback (B : Matrix ι ι ℂ) (hB : B.PosSemidef)
    (L : Matrix ι κ ℂ) (X : Matrix κ (Fin 2) ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (twoColumnOperator (sqrtWeightedColumns B (L * X))) ↔
      z ∈ spectrum ℂ (twoColumnOperator (sqrtWeightedColumns (Lᴴ * B * L) X)) := by
  simp only [mem_spectrum_twoColumnOperator_iff _ hz, gramCross, gramDet,
    sqrtWeightedColumns_gram_pullback B hB L X]

/-- The positive-to-negative magnitude ratio is invariant under coordinate
change, with both pairs taken from their respective physical spectra. -/
theorem sqrtWeightedColumns_signed_ratio_pullback (B : Matrix ι ι ℂ) (hB : B.PosSemidef)
    (L : Matrix ι κ ℂ) (X : Matrix κ (Fin 2) ℂ)
    (hpair : ((L * X)ᴴ * B * (L * X)).PosDef)
    {p m p' m' : ℝ} (hp : 0 < p) (hm : m < 0) (hp' : 0 < p') (hm' : m' < 0)
    (hpK : (p : ℂ) ∈ spectrum ℂ (twoColumnOperator (sqrtWeightedColumns B (L * X))))
    (hmK : (m : ℂ) ∈ spectrum ℂ (twoColumnOperator (sqrtWeightedColumns B (L * X))))
    (hpK' : (p' : ℂ) ∈ spectrum ℂ (twoColumnOperator (sqrtWeightedColumns (Lᴴ * B * L) X)))
    (hmK' : (m' : ℂ) ∈ spectrum ℂ (twoColumnOperator (sqrtWeightedColumns (Lᴴ * B * L) X))) :
    p = p' ∧ m = m' ∧ p / |m| = p' / |m'| := by
  have hgram : (twoColumnGram (sqrtWeightedColumns B (L * X))).PosDef := by
    rwa [sqrtWeightedColumns_gram B hB]
  have hpK₀ := (sqrtWeightedColumns_spectrum_pullback B hB L X
    (Complex.ofReal_ne_zero.mpr hp'.ne')).2 hpK'
  have hmK₀ := (sqrtWeightedColumns_spectrum_pullback B hB L X
    (Complex.ofReal_ne_zero.mpr hm'.ne)).2 hmK'
  obtain ⟨hp₁, hm₁⟩ := signed_gram_roots_eq _ hgram hp hm hpK hmK
  obtain ⟨hp₂, hm₂⟩ := signed_gram_roots_eq _ hgram hp' hm' hpK₀ hmK₀
  rw [hp₁, hm₁, hp₂, hm₂]
  exact ⟨rfl, rfl, rfl⟩

end CriticalEmbedding.NewBatch06
