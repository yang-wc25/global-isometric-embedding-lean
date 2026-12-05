import CriticalEmbedding.NewBatch06.GramTransport

/-! The Hermitian Gram matrix of the actual position and covector columns in
the phase equations of manuscript lines 1944–1957. -/

open Matrix
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder

namespace CriticalEmbedding.NewBatch06

variable {ι κ : Type*}

/-- The entrywise imaginary part acts on complex columns by real scalar extension. -/
noncomputable def phaseImaginaryWeight (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => ((H i j).im : ℂ)

/-- Hermitian contraction of a family of physical position and covector columns. -/
noncomputable def phaseRowGram [Fintype ι] (X F : Matrix ι κ ℂ) :
    Matrix κ κ ℂ := (2 * Complex.I)⁻¹ • (Xᴴ * F - Fᴴ * X)

theorem phaseImaginaryWeight_eq_skew (H : Matrix ι ι ℂ) (hH : H.transpose = H) :
    phaseImaginaryWeight H = (2 * Complex.I)⁻¹ • (H - Hᴴ) := by
  ext i j
  have hsym : H j i = H i j := congrFun (congrFun hH i) j
  change ((H i j).im : ℂ) = (2 * Complex.I)⁻¹ * (H i j - star (H j i))
  rw [hsym, Complex.im_eq_sub_conj, div_eq_mul_inv]
  exact mul_comm _ _

variable [Fintype ι]

theorem isotropic_of_symmetric_phase (H : Matrix ι ι ℂ)
    (X F : Matrix ι κ ℂ) (hH : H.transpose = H) (hF : H * X = F) :
    X.transpose * F - F.transpose * X = 0 := by
  rw [← hF, Matrix.transpose_mul, hH, Matrix.mul_assoc, sub_self]

theorem phaseRowGram_eq_weighted (H : Matrix ι ι ℂ)
    (X F : Matrix ι κ ℂ) (hH : H.transpose = H) (hF : H * X = F) :
    phaseRowGram X F = Xᴴ * phaseImaginaryWeight H * X := by
  rw [phaseRowGram, ← hF, Matrix.conjTranspose_mul, phaseImaginaryWeight_eq_skew H hH]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- Real strict positivity, in the form provided by the phase graph theorem,
implies positive definiteness of the complexified imaginary weight. -/
theorem phaseImaginaryWeight_posDef_of_real_test [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.transpose = H)
    (hp : ∀ x : ι → ℝ, x ≠ 0 →
      0 < x ⬝ᵥ ((fun i j => (H i j).im : Matrix ι ι ℝ) *ᵥ x)) :
    (phaseImaginaryWeight H).PosDef := by
  let A : Matrix ι ι ℝ := fun i j => (H i j).im
  have hA : A.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · apply Matrix.isHermitian_iff_isSymm.mpr
      ext i j
      exact congrArg Complex.im (congrFun (congrFun hH i) j)
    · intro x hx
      simpa only [star_trivial] using hp x hx
  let S := CFC.sqrt A
  have hS : S.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hs : S * S = A := by simpa only [pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg
  have hSc : (S.map Complex.ofRealHom)ᴴ = S.map Complex.ofRealHom := by
    ext i j
    have hsym : S j i = S i j := congrFun (congrFun hS.isSymm i) j
    simp [Matrix.conjTranspose_apply, hsym]
  have hf : phaseImaginaryWeight H = (S.map Complex.ofRealHom)ᴴ * S.map Complex.ofRealHom := by
    rw [hSc, ← Matrix.map_mul, hs]
    rfl
  have hsem : (phaseImaginaryWeight H).PosSemidef := by
    rw [hf]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  apply hsem.posDef_iff_det_ne_zero.mpr
  change (Complex.ofRealHom.mapMatrix A).det ≠ 0
  rw [← RingHom.map_det]
  exact Complex.ofReal_ne_zero.mpr hA.det_pos.ne'

/-- The spectral input equals the Hermitian contractions of the actual
covector columns solving the phase equations. -/
theorem sqrtWeightedColumns_gram_eq_phaseRowGram [DecidableEq ι] (H : Matrix ι ι ℂ)
    (X F : Matrix ι (Fin 2) ℂ) (hH : H.transpose = H) (hF : H * X = F)
    (hB : (phaseImaginaryWeight H).PosSemidef) :
    twoColumnGram (sqrtWeightedColumns (phaseImaginaryWeight H) X) = phaseRowGram X F := by
  rw [sqrtWeightedColumns_gram _ hB, phaseRowGram_eq_weighted H X F hH hF]

end CriticalEmbedding.NewBatch06
