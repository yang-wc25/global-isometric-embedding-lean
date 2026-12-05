import CriticalEmbedding.NewBatch06.ConjugateInertia
import CriticalEmbedding.SignedPencils.P04.BinaryCompatibility

/-! # The compatibility chart on a given physical right pair

Both real contraction tables use the same two right vectors. Their chart is
the symplectic entry of the actual position and covector columns, and their
Hermitian entry is the off-diagonal entry of the same physical Gram matrix.
-/

noncomputable section
open Matrix Complex
open scoped ComplexConjugate Matrix

namespace CriticalEmbedding.NewBatch06

open CriticalEmbedding.SignedPencils.P04

variable {ι W : Type*}

/-- The right chart sends each physical column at b to its value at b+s conj(b). -/
def rightChartColumns (M : Matrix ι (Fin 2) ℂ) (s : ℂ) : Matrix ι (Fin 2) ℂ :=
  M + s • M.map conj

/-- The symplectic entry of the two actual chart columns. -/
def physicalCompatibilityCurve [Fintype ι] (X F : Matrix ι (Fin 2) ℂ) (s : ℂ) : ℂ :=
  let U := rightChartColumns X s
  let V := rightChartColumns F s
  (U.transpose * V - V.transpose * U) 0 1

variable [AddCommGroup W] [Module ℝ W]

/-- Physical columns evaluated at the real and imaginary members of the same right pair. -/
def physicalRightColumns (M : W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → W) :
    Matrix ι (Fin 2) ℂ := columnsOfRealImag (M (b 0)) (M (b 1))

/-- Entry (v,w) pairs covector j at right input v with position i at right input w. -/
def rightPhysicalTable [Fintype ι] (X F : W →ₗ[ℝ] Matrix ι (Fin 2) ℝ)
    (b : Fin 2 → W) (i j : Fin 2) : Fin 2 → Fin 2 → ℝ :=
  fun v w => ∑ k, F (b v) k j * X (b w) k i

private def rightCombination (M : W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → W)
    (z : ℂ × ℂ) : Matrix ι (Fin 2) ℂ :=
  fun k i => z.1 * (M (b 0) k i : ℂ) + z.2 * (M (b 1) k i : ℂ)

private theorem physicalRightColumns_apply (M : W →ₗ[ℝ] Matrix ι (Fin 2) ℝ)
    (b : Fin 2 → W) (k : ι) (i : Fin 2) :
    physicalRightColumns M b k i = (M (b 0) k i : ℂ) + (M (b 1) k i : ℂ) * I :=
  (Complex.re_add_im _).symm

private theorem rightCombination_chart (M : W →ₗ[ℝ] Matrix ι (Fin 2) ℝ)
    (b : Fin 2 → W) (s : ℂ) :
    rightCombination M b (1 + s, I - s * I) = rightChartColumns (physicalRightColumns M b) s := by
  ext k i : 1
  simp only [rightCombination, rightChartColumns, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, physicalRightColumns_apply, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem rightCombination_center (M : W →ₗ[ℝ] Matrix ι (Fin 2) ℝ)
    (b : Fin 2 → W) : rightCombination M b (1, I) = physicalRightColumns M b := by
  simpa [rightChartColumns] using rightCombination_chart M b 0

private theorem rightCombination_bar (M : W →ₗ[ℝ] Matrix ι (Fin 2) ℝ)
    (b : Fin 2 → W) : rightCombination M b (1, -I) = (physicalRightColumns M b).map conj := by
  ext k i : 1
  simp [rightCombination, physicalRightColumns_apply, mul_comm]

variable [Fintype ι]

private theorem rightContraction_physical_table (X F : W →ₗ[ℝ] Matrix ι (Fin 2) ℝ)
    (b : Fin 2 → W) (i j : Fin 2) (v w : ℂ × ℂ) :
    rightContraction (rightPhysicalTable X F b i j) v w =
      ((rightCombination X b w).transpose * rightCombination F b v) i j := by
  simp only [rightContraction, rightPhysicalTable, rightCombination, Matrix.mul_apply,
    Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The abstract binary chart equals the physical symplectic entry for every
complex chart displacement, with its sign and its column order fixed. -/
theorem compatibilityChart_eq_physicalCurve (X F : W →ₗ[ℝ] Matrix ι (Fin 2) ℝ)
    (b : Fin 2 → W) (s : ℂ) :
    compatibilityChart (rightPhysicalTable X F b 0 1) (rightPhysicalTable X F b 1 0) s =
      physicalCompatibilityCurve (physicalRightColumns X b) (physicalRightColumns F b) s := by
  change rightContraction _ (1 + s, I - s * I) (1 + s, I - s * I) -
    rightContraction _ (1 + s, I - s * I) (1 + s, I - s * I) = _
  simp only [rightContraction_physical_table, rightCombination_chart, physicalCompatibilityCurve,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The Hermitian entry in the binary formula is the same physical Gram entry. -/
theorem hermitianOffDiagonal_eq_phaseRowGram (X F : W →ₗ[ℝ] Matrix ι (Fin 2) ℝ)
    (b : Fin 2 → W) :
    hermitianOffDiagonal (rightPhysicalTable X F b 0 1) (rightPhysicalTable X F b 1 0) =
      phaseRowGram (physicalRightColumns X b) (physicalRightColumns F b) 0 1 := by
  change (rightContraction _ (1, I) (1, -I) - conj (rightContraction _ (1, I) (1, -I))) /
    (2 * I) = _
  simp only [rightContraction_physical_table, rightCombination_center, rightCombination_bar,
    phaseRowGram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_sum, map_mul,
    Complex.conj_conj, Complex.star_def, div_eq_mul_inv]
  simp only [mul_comm]

/-- The simple-root criterion is applied to the actual physical chart. Both
hypotheses are entries of the given position and covector matrices at the mark. -/
theorem physicalCompatibility_simple_root (X F : W →ₗ[ℝ] Matrix ι (Fin 2) ℝ)
    (b : Fin 2 → W)
    (hroot : ((physicalRightColumns X b).transpose * physicalRightColumns F b -
      (physicalRightColumns F b).transpose * physicalRightColumns X b) 0 1 = 0)
    (him : (phaseRowGram (physicalRightColumns X b) (physicalRightColumns F b) 0 1).im ≠ 0) :
    let U := physicalRightColumns X b
    let V := physicalRightColumns F b
    let d : ℂ := ((-4 * (phaseRowGram U V 0 1).im : ℝ) : ℂ)
    HasDerivAt (physicalCompatibilityCurve U V) d 0 ∧ d ≠ 0 ∧
      ∀ s : ℂ, physicalCompatibilityCurve U V s = 0 ↔ s = 0 := by
  have hchart := funext (compatibilityChart_eq_physicalCurve X F b)
  have he := hermitianOffDiagonal_eq_phaseRowGram X F b
  have hz : compatibilityChart (rightPhysicalTable X F b 0 1) (rightPhysicalTable X F b 1 0) 0 =
      0 := by
    rw [hchart]
    simpa [physicalCompatibilityCurve, rightChartColumns] using hroot
  have hh := compatibility_simple_root (rightPhysicalTable X F b 0 1)
    (rightPhysicalTable X F b 1 0) hz (he ▸ him)
  simpa only [hchart, he] using hh

end CriticalEmbedding.NewBatch06
