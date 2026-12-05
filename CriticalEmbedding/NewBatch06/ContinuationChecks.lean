import CriticalEmbedding.NewBatch06.PhysicalPairRestriction
import CriticalEmbedding.NewBatch06.QuadraticRatioBracket
import CriticalEmbedding.NewBatch06.SelectedFrame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CriticalEmbedding.NewBatch06.ContinuationChecks

open Matrix Complex
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate

/-- The graph of multiplication by i has positive phase value on the unit position.
Conjugating both actual columns reverses the sign. -/
theorem oneColumn_phase_orientation :
    let X : Matrix (Fin 1) (Fin 1) ℂ := !![1]
    let F : Matrix (Fin 1) (Fin 1) ℂ := !![Complex.I]
    phaseRowGram X F 0 0 = 1 ∧ phaseRowGram (X.map conj) (F.map conj) 0 0 = -1 := by
  dsimp only
  constructor <;>
    apply Complex.ext <;>
    norm_num [phaseRowGram, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.inv_re, Complex.inv_im, Complex.normSq_apply]

/-- A symmetric Hessian, two specified position columns, and their image under that
Hessian give the same non-real Gram entry in both constructions. -/
theorem imaginary_hessian_two_columns :
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, Complex.I]
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 1]
    let F := H * X
    let U := sqrtWeightedColumns (phaseImaginaryWeight H) X
    twoColumnGram U = phaseRowGram X F ∧ phaseRowGram X F = !![1, Complex.I; -Complex.I, 2] := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, Complex.I]
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 1]
  change twoColumnGram (sqrtWeightedColumns (phaseImaginaryWeight H) X) = phaseRowGram X (H * X) ∧ _
  have hH : H.transpose = H := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hw : phaseImaginaryWeight H = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [H, phaseImaginaryWeight, Matrix.one_apply]
  constructor
  · apply sqrtWeightedColumns_gram_eq_phaseRowGram H X (H * X) hH rfl
    rw [hw]
    exact Matrix.PosSemidef.one
  · change phaseRowGram X (H * X) = _
    rw [phaseRowGram_eq_weighted H X (H * X) hH rfl, hw, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.I_mul_I]

#check oneColumn_phase_orientation
#check imaginary_hessian_two_columns
#print axioms oneColumn_phase_orientation
#print axioms imaginary_hessian_two_columns

end CriticalEmbedding.NewBatch06.ContinuationChecks

namespace CriticalEmbedding.NewBatch06

#check phaseImaginaryWeight
#check phaseRowGram
#check phaseImaginaryWeight_eq_skew
#check isotropic_of_symmetric_phase
#check phaseRowGram_eq_weighted
#check phaseImaginaryWeight_posDef_of_real_test
#check sqrtWeightedColumns_gram_eq_phaseRowGram

#print axioms phaseImaginaryWeight
#print axioms phaseRowGram
#print axioms phaseImaginaryWeight_eq_skew
#print axioms isotropic_of_symmetric_phase
#print axioms phaseRowGram_eq_weighted
#print axioms phaseImaginaryWeight_posDef_of_real_test
#print axioms sqrtWeightedColumns_gram_eq_phaseRowGram

#check phaseRowGram_isHermitian
#check phaseRowGram_conjugate
#check physicalRealForm
#check physicalRealForm_isSymm
#check physicalRealForm_conjugate
#check physicalRealForm_rank
#check exists_positive_physical_columns
#check columnsOfRealImag
#check columnsOfRealImag_neg_im
#check exists_positive_physical_columns_of_real_imag
#check exists_positive_physical_right_pair

#print axioms phaseRowGram_isHermitian
#print axioms phaseRowGram_conjugate
#print axioms physicalRealForm
#print axioms physicalRealForm_isSymm
#print axioms physicalRealForm_conjugate
#print axioms physicalRealForm_rank
#print axioms exists_positive_physical_columns
#print axioms columnsOfRealImag
#print axioms columnsOfRealImag_neg_im
#print axioms exists_positive_physical_columns_of_real_imag
#print axioms exists_positive_physical_right_pair

#check phaseRowGram_mul
#check realPairColumns
#check physicalImagForm
#check phaseRowGram_realPair_eq_block
#check physicalImagForm_isAlt
#check twoColumnGram_sqrtWeighted_realPair_eq_block

#print axioms phaseRowGram_mul
#print axioms realPairColumns
#print axioms physicalImagForm
#print axioms phaseRowGram_realPair_eq_block
#print axioms physicalImagForm_isAlt
#print axioms twoColumnGram_sqrtWeighted_realPair_eq_block

#check quadraticSurd
#check quadraticSurd_irrational
#check quadraticSurd_integral_equation
#check exists_quadraticSurd_between
#check exists_deriv_positive_quadratic_bracket
#check spectralRatio_affine_crossing_floor
#check spectralRatio_affine_quadratic_bracket
#check planeSpectralRatio_quadratic_bracket

#print axioms quadraticSurd
#print axioms quadraticSurd_irrational
#print axioms quadraticSurd_integral_equation
#print axioms exists_quadraticSurd_between
#print axioms exists_deriv_positive_quadratic_bracket
#print axioms spectralRatio_affine_crossing_floor
#print axioms spectralRatio_affine_quadratic_bracket
#print axioms planeSpectralRatio_quadratic_bracket

#check exists_selected_spectral_window

#print axioms exists_selected_spectral_window

end CriticalEmbedding.NewBatch06
