import CriticalEmbedding.NewBatch06.GramTransport
import CriticalEmbedding.NewBatch06.Inertia
import CriticalEmbedding.NewBatch06.TransversePlaneRestriction
import CriticalEmbedding.NewBatch06.TransverseSpectralCurve
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CriticalEmbedding.NewBatch06.Checks

open Matrix Complex
open scoped Matrix ComplexConjugate

/-- A rectangular pair with a non-real off-diagonal Gram entry and an ambient zero mode. -/
noncomputable def markedPair : Matrix (Fin 3) (Fin 2) ℂ :=
  !![1, Complex.I; 0, 1; 0, 0]

/-- Check the convention that the first argument of the inner product is conjugated. -/
theorem markedPair_gram :
    markedPairᴴ * markedPair = !![1, Complex.I; -Complex.I, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [markedPair, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, Complex.I_mul_I]

/-- In dimension three, the physical operator has trace four and a third zero column. -/
theorem markedPair_operator :
    twoColumnOperator markedPair =
      !![4, 2 * Complex.I, 0; -(2 * Complex.I), 0, 0; 0, 0, 0] := by
  rw [twoColumnOperator, ← Matrix.mul_assoc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [markedPair, twoColumnCoupling, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, Complex.I_mul_I]
  ring_nf
  norm_num [Complex.I_sq]

/-- With dependent columns the determinant is zero even though the physical operator is nonzero. -/
theorem degeneratePair :
    let U : Matrix (Fin 1) (Fin 2) ℂ := !![1, Complex.I]
    (Uᴴ * U).det = 0 ∧ twoColumnOperator U 0 0 = 4 := by
  dsimp only
  constructor
  · norm_num [Matrix.det_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, Complex.I_mul_I]
  · rw [twoColumnOperator, ← Matrix.mul_assoc]
    norm_num [twoColumnCoupling, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, Complex.I_mul_I]
    ring_nf
    norm_num [Complex.I_sq]

/-- The same rectangular operator realizes a polynomial with nonzero linear term. -/
theorem markedPair_nonzero_spectrum {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (twoColumnOperator markedPair) ↔ z ^ 2 - 4 * z - 4 = 0 := by
  rw [mem_spectrum_twoColumnOperator_iff markedPair hz]
  norm_num [gramCross, gramDet, twoColumnGram, markedPair_gram, Matrix.det_fin_two,
    Complex.I_mul_I]

/-- Both Gram readings vary in this actual family of columns. -/
noncomputable def varyingPair (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, (t : ℂ) * Complex.I; 0, (1 + t : ℝ)]

theorem varyingPair_cross (t : ℝ) : gramCross (varyingPair t) = t := by
  simp [gramCross, twoColumnGram, varyingPair, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply]

theorem varyingPair_det (t : ℝ) : gramDet (varyingPair t) = (1 + t) ^ 2 := by
  rw [gramDet, twoColumnGram, Matrix.det_mul, Matrix.det_conjTranspose]
  simp [varyingPair, Matrix.det_fin_two, Complex.mul_re]
  ring

/-- The determinant of this family has derivative two. It cancels from the
spectral ratio derivative at the zero crossing. -/
theorem varyingPair_ratio_crossing :
    HasDerivAt (fun t : ℝ => spectralRatio (gramCross (varyingPair t))
      (gramDet (varyingPair t))) 2 0 := by
  simp only [varyingPair_cross, varyingPair_det]
  have hd : HasDerivAt (fun t : ℝ => (1 + t) ^ 2) 2 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2) using 1 <;> first | rfl | norm_num
  simpa using (hasDerivAt_spectralRatio_at_zero_cross (hasDerivAt_id (0 : ℝ)) hd
    rfl (by norm_num))

#check markedPair
#check markedPair_gram
#check markedPair_operator
#check degeneratePair
#check markedPair_nonzero_spectrum
#check varyingPair
#check varyingPair_cross
#check varyingPair_det
#check varyingPair_ratio_crossing

#print axioms markedPair_gram
#print axioms markedPair_operator
#print axioms degeneratePair
#print axioms markedPair_nonzero_spectrum
#print axioms varyingPair_cross
#print axioms varyingPair_det
#print axioms varyingPair_ratio_crossing

end CriticalEmbedding.NewBatch06.Checks

namespace CriticalEmbedding.NewBatch06

#check twoColumnGram
#check twoColumnCoupling
#check twoColumnOperator
#check gramCross
#check gramDet
#check twoColumnOperator_apply
#check twoColumnOperator_isHermitian
#check gramDet_pos_of_posDef
#check gramDet_coe
#check gramDet_pos_iff_posDef
#check gramTransfer_trace
#check gramTransfer_det
#check mem_spectrum_twoColumnOperator_iff
#check twoColumnOperator_charpoly

#print axioms twoColumnOperator_apply
#print axioms twoColumnOperator_isHermitian
#print axioms gramDet_pos_of_posDef
#print axioms gramDet_coe
#print axioms gramDet_pos_iff_posDef
#print axioms gramTransfer_trace
#print axioms gramTransfer_det
#print axioms mem_spectrum_twoColumnOperator_iff
#print axioms twoColumnOperator_charpoly

#check mem_spectrum_iff_signed_gram_roots
#check signed_gram_eigenvalues
#check signed_gram_roots_eq
#check signed_gram_ratio_identity
#check hasDerivAt_signed_gram_ratio

#print axioms mem_spectrum_iff_signed_gram_roots
#print axioms signed_gram_eigenvalues
#print axioms signed_gram_roots_eq
#print axioms signed_gram_ratio_identity
#print axioms hasDerivAt_signed_gram_ratio

#check sqrtWeightedColumns
#check sqrtWeightedColumns_gram
#check sqrtWeightedColumns_gramDet_pos
#check sqrtWeightedColumns_gram_pullback
#check sqrtWeightedColumns_spectrum_pullback
#check sqrtWeightedColumns_signed_ratio_pullback

#print axioms sqrtWeightedColumns_gram
#print axioms sqrtWeightedColumns_gramDet_pos
#print axioms sqrtWeightedColumns_gram_pullback
#print axioms sqrtWeightedColumns_spectrum_pullback
#print axioms sqrtWeightedColumns_signed_ratio_pullback

#check signature_sum_eq_form_rank
#check exists_signed_positive_subspace
#check exists_five_dimensional_signed_positive_subspace

#print axioms signature_sum_eq_form_rank
#print axioms exists_signed_positive_subspace
#print axioms exists_five_dimensional_signed_positive_subspace

#check spectralPlus
#check spectralMinus
#check spectralRatio
#check spectral_gap
#check spectralPlus_pos
#check spectralMinus_neg
#check spectral_sum
#check spectral_product
#check spectral_polynomial_factor
#check spectral_roots_iff
#check spectralRatio_pos
#check spectralRatio_eq_square
#check sqrt_spectralRatio
#check inv_sqrt_spectralRatio
#check spectralRatio_identity
#check spectralRatio_zero
#check hasDerivAt_spectralRatio_at_zero_cross
#check spectralRatio_deriv_ne_zero

#print axioms spectral_gap
#print axioms spectralPlus_pos
#print axioms spectralMinus_neg
#print axioms spectral_sum
#print axioms spectral_product
#print axioms spectral_polynomial_factor
#print axioms spectral_roots_iff
#print axioms spectralRatio_pos
#print axioms spectralRatio_eq_square
#print axioms sqrt_spectralRatio
#print axioms inv_sqrt_spectralRatio
#print axioms spectralRatio_identity
#print axioms spectralRatio_zero
#print axioms hasDerivAt_spectralRatio_at_zero_cross
#print axioms spectralRatio_deriv_ne_zero

#check contDiffAt_spectralRatio
#check contDiffOn_spectralRatio
#check eventually_deriv_spectralRatio_pos
#check spectralRatio_affine_crossing_window

#print axioms contDiffAt_spectralRatio
#print axioms contDiffOn_spectralRatio
#print axioms eventually_deriv_spectralRatio_pos
#print axioms spectralRatio_affine_crossing_window

#check planeDiscriminant
#check contDiff_planeDiscriminant_line
#check continuous_planeDiscriminant_line
#check planeDiscriminant_window_of_readings
#check restrictedHermitianBlock
#check restrictedHermitianBlock_posDef
#check restrictedHermitianBlock_det
#check positive_hermitian_window_of_readings

#print axioms contDiff_planeDiscriminant_line
#print axioms continuous_planeDiscriminant_line
#print axioms planeDiscriminant_window_of_readings
#print axioms restrictedHermitianBlock_posDef
#print axioms restrictedHermitianBlock_det
#print axioms positive_hermitian_window_of_readings

#check orderedPairPlane
#check alternating_restrict_orderedPairPlane
#check independent_transverse_line
#check compatible_plane_restrictions_of_readings

#print axioms alternating_restrict_orderedPairPlane
#print axioms independent_transverse_line
#print axioms compatible_plane_restrictions_of_readings

#check planeSpectralRatio
#check planeSpectralRatio_eq
#check transverse_spectral_window_of_readings
#check exists_small_regular_transverse_parameter

#print axioms planeSpectralRatio_eq
#print axioms transverse_spectral_window_of_readings
#print axioms exists_small_regular_transverse_parameter

end CriticalEmbedding.NewBatch06
