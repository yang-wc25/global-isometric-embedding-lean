import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two nonzero spectral values in the Gaussian construction, TeX 1956–1957. -/

open Matrix Polynomial
open scoped Matrix ComplexConjugate ComplexOrder

namespace CriticalEmbedding.NewBatch06

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Gram matrix of the two actual complex columns. -/
def twoColumnGram (U : Matrix ι (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Uᴴ * U

/-- The Hermitian matrix representing the alternating two-column expression. -/
def twoColumnCoupling : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 2 * Complex.I; -(2 * Complex.I), 0]

def twoColumnOperator (U : Matrix ι (Fin 2) ℂ) : Matrix ι ι ℂ :=
  U * (twoColumnCoupling * Uᴴ)

def gramCross (U : Matrix ι (Fin 2) ℂ) : ℝ := ((twoColumnGram U) 0 1).im

def gramDet (U : Matrix ι (Fin 2) ℂ) : ℝ := (twoColumnGram U).det.re

omit [Fintype ι] in
theorem twoColumnOperator_apply (U : Matrix ι (Fin 2) ℂ) (i j : ι) :
    twoColumnOperator U i j =
      2 * Complex.I * (U i 0 * conj (U j 1) - U i 1 * conj (U j 0)) := by
  simp only [twoColumnOperator, Matrix.mul_apply, Fin.sum_univ_two]
  simp [twoColumnCoupling, Matrix.conjTranspose_apply]
  ring

omit [Fintype ι] in
theorem twoColumnOperator_isHermitian (U : Matrix ι (Fin 2) ℂ) :
    (twoColumnOperator U).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  rw [twoColumnOperator_apply, twoColumnOperator_apply]
  simp
  ring

/-- Positivity of the physical Hermitian Gram form gives the strict real
determinant bound used to separate the two roots. -/
theorem gramDet_pos_of_posDef (U : Matrix ι (Fin 2) ℂ)
    (hU : (twoColumnGram U).PosDef) : 0 < gramDet U :=
  (Complex.pos_iff.mp hU.det_pos).1

theorem gramDet_coe (U : Matrix ι (Fin 2) ℂ) :
    (gramDet U : ℂ) = (twoColumnGram U).det := by
  apply Complex.conj_eq_iff_re.mp
  change star (twoColumnGram U).det = (twoColumnGram U).det
  rw [← Matrix.det_conjTranspose, twoColumnGram, (Matrix.isHermitian_conjTranspose_mul_self U).eq]

/-- For an actual Gram matrix, a strictly positive determinant is exactly
positive definiteness, including for rectangular column matrices. -/
theorem gramDet_pos_iff_posDef (U : Matrix ι (Fin 2) ℂ) :
    0 < gramDet U ↔ (twoColumnGram U).PosDef := by
  refine ⟨fun hd => ?_, gramDet_pos_of_posDef U⟩
  have hsem : (twoColumnGram U).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self U
  apply hsem.posDef_iff_det_ne_zero.mpr
  rw [← gramDet_coe]
  exact Complex.ofReal_ne_zero.mpr hd.ne'

theorem gramTransfer_trace (U : Matrix ι (Fin 2) ℂ) :
    (twoColumnCoupling * twoColumnGram U).trace = 4 * (gramCross U : ℂ) := by
  have h : star (twoColumnGram U 0 1) = twoColumnGram U 1 0 :=
    (Matrix.isHermitian_conjTranspose_mul_self U).apply 1 0
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  simp [twoColumnCoupling, gramCross, ← h]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  ring

theorem gramTransfer_det (U : Matrix ι (Fin 2) ℂ) :
    (twoColumnCoupling * twoColumnGram U).det = -4 * (gramDet U : ℂ) := by
  rw [Matrix.det_mul, gramDet_coe]
  congr 1
  simp [twoColumnCoupling, Matrix.det_fin_two]
  calc
    _ = 4 * Complex.I ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq]; norm_num

/-- Sylvester's rectangular characteristic-polynomial identity transports every
nonzero spectral value, including when the columns are dependent. -/
theorem mem_spectrum_twoColumnOperator_iff [DecidableEq ι]
    (U : Matrix ι (Fin 2) ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (twoColumnOperator U) ↔
      z ^ 2 - 4 * (gramCross U : ℂ) * z - 4 * (gramDet U : ℂ) = 0 := by
  have hp := Matrix.charpoly_mul_comm' U (twoColumnCoupling * Uᴴ)
  rw [Matrix.mul_assoc twoColumnCoupling, ← twoColumnGram] at hp
  change X ^ Fintype.card (Fin 2) * (twoColumnOperator U).charpoly =
    X ^ Fintype.card ι * (twoColumnCoupling * twoColumnGram U).charpoly at hp
  have he := congrArg (Polynomial.eval z) hp
  simp only [eval_mul, eval_pow, eval_X, Fintype.card_fin, Matrix.charpoly_fin_two,
    eval_add, eval_sub, eval_C, gramTransfer_trace, gramTransfer_det] at he
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot]
  constructor
  · intro h
    rw [h, mul_zero, zero_eq_mul] at he
    rcases he with h0 | h0
    · exact (pow_ne_zero _ hz h0).elim
    · linear_combination h0
  · intro h
    have h0 : z ^ 2 - 4 * (gramCross U : ℂ) * z + -4 * (gramDet U : ℂ) = 0 := by
      linear_combination h
    rw [h0, mul_zero, mul_eq_zero] at he
    exact he.resolve_left (pow_ne_zero _ hz)

/-- In an ambient space of dimension at least two, the same reduction retains
algebraic multiplicities, including the remaining zero roots. -/
theorem twoColumnOperator_charpoly [DecidableEq ι]
    (U : Matrix ι (Fin 2) ℂ) (hι : 2 ≤ Fintype.card ι) :
    (twoColumnOperator U).charpoly = X ^ (Fintype.card ι - 2) *
      (X ^ 2 - C (4 * (gramCross U : ℂ)) * X + C (-4 * (gramDet U : ℂ))) := by
  have hdim : Fintype.card (Fin 2) ≤ Fintype.card ι := by simpa
  have h := Matrix.charpoly_mul_comm_of_le U (twoColumnCoupling * Uᴴ) hdim
  rw [Matrix.mul_assoc twoColumnCoupling, ← twoColumnGram, Matrix.charpoly_fin_two,
    gramTransfer_trace, gramTransfer_det, Fintype.card_fin] at h
  exact h

end

end CriticalEmbedding.NewBatch06
