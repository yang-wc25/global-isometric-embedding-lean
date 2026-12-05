import CriticalEmbedding.NewBatch06.ConjugateInertia
import CriticalEmbedding.NewBatch06.TransversePlane

/-! Restrict the two actual physical tables to an ordered pair of real left
vectors, keeping the Hermitian contractions and the physical Gram on that pair. -/

open Matrix
open scoped Matrix ComplexConjugate ComplexOrder

namespace CriticalEmbedding.NewBatch06

variable {ι κ η : Type*} [Fintype ι] [Fintype κ]

/-- The Hermitian phase contraction commutes with simultaneous complex column
combinations in the position and covector tables. -/
theorem phaseRowGram_mul (X F : Matrix ι κ ℂ) (P : Matrix κ η ℂ) :
    phaseRowGram (X * P) (F * P) = Pᴴ * phaseRowGram X F * P := by
  simp only [phaseRowGram, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- The two columns are the specified real vectors with their order preserved. -/
noncomputable def realPairColumns (a c : κ → ℝ) : Matrix κ (Fin 2) ℂ :=
  fun i j => ((![a, c] j i : ℝ) : ℂ)

variable [DecidableEq κ]

/-- The imaginary readings of the same Hermitian physical table as
`physicalRealForm`. -/
noncomputable def physicalImagForm (X F : Matrix ι κ ℂ) : LinearMap.BilinForm ℝ (κ → ℝ) :=
  ((phaseRowGram X F).map Complex.im).toBilin'

/-- Both entries of the two-by-two Hermitian block come from the actual
contracted columns, with no independent block or pairing equality input. -/
theorem phaseRowGram_realPair_eq_block (X F : Matrix ι κ ℂ) (a c : κ → ℝ) :
    phaseRowGram (X * realPairColumns a c) (F * realPairColumns a c) =
      restrictedHermitianBlock (physicalRealForm X F) (physicalImagForm X F) a c := by
  rw [phaseRowGram_mul, Matrix.mul_assoc]
  ext i j : 1
  apply Complex.ext <;>
    simp [realPairColumns, restrictedHermitianBlock, physicalRealForm, physicalImagForm,
      Matrix.toBilin'_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum,
      Complex.mul_re, Complex.mul_im, mul_assoc]

theorem physicalImagForm_isAlt (X F : Matrix ι κ ℂ) : (physicalImagForm X F).IsAlt := by
  intro a
  have h := (phaseRowGram_isHermitian (X * realPairColumns a a) (F * realPairColumns a a)).apply 0 0
  rw [phaseRowGram_realPair_eq_block] at h
  exact Complex.conj_eq_iff_im.mp h

/-- The square-root-weighted Gram of the two chosen columns is exactly the
restricted physical block. The interpolation equation is needed only on
these two columns. -/
theorem twoColumnGram_sqrtWeighted_realPair_eq_block [DecidableEq ι]
    (H : Matrix ι ι ℂ) (X F : Matrix ι κ ℂ) (a c : κ → ℝ) (hH : H.transpose = H)
    (hF : H * (X * realPairColumns a c) = F * realPairColumns a c)
    (hB : (phaseImaginaryWeight H).PosSemidef) :
    twoColumnGram (sqrtWeightedColumns (phaseImaginaryWeight H) (X * realPairColumns a c)) =
      restrictedHermitianBlock (physicalRealForm X F) (physicalImagForm X F) a c := by
  rw [sqrtWeightedColumns_gram_eq_phaseRowGram H _ _ hH hF hB,
    phaseRowGram_realPair_eq_block]

end CriticalEmbedding.NewBatch06
