import CriticalEmbedding.NewBatch06.PhysicalLeftRestriction
import CriticalEmbedding.NewBatch06.PhysicalPlaneElection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Check every public declaration of the compatibility chart, its three physical
readings and the elected physical interval. -/

namespace CriticalEmbedding.NewBatch06.PhysicalElectionChecks

open Matrix Complex
open scoped Matrix ComplexConjugate

/-- For the graph of iI on these two columns, the entire right affine chart
is the linear polynomial −4z. -/
theorem imaginary_hessian_compatibility_chart (z : ℂ) :
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, Complex.I]
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 1]
    physicalCompatibilityCurve X (H * X) z = -4 * z := by
  dsimp only
  apply Complex.ext <;>
    norm_num [physicalCompatibilityCurve, rightChartColumns, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
      Complex.I_mul_I] <;> ring

#check imaginary_hessian_compatibility_chart
#print axioms imaginary_hessian_compatibility_chart

end CriticalEmbedding.NewBatch06.PhysicalElectionChecks

namespace CriticalEmbedding.NewBatch06

#check rightChartColumns
#check physicalCompatibilityCurve
#check physicalRightColumns
#check rightPhysicalTable
#check compatibilityChart_eq_physicalCurve
#check hermitianOffDiagonal_eq_phaseRowGram
#check physicalCompatibility_simple_root

#print axioms rightChartColumns
#print axioms physicalCompatibilityCurve
#print axioms physicalRightColumns
#print axioms rightPhysicalTable
#print axioms compatibilityChart_eq_physicalCurve
#print axioms hermitianOffDiagonal_eq_phaseRowGram
#print axioms physicalCompatibility_simple_root

#check phaseCompatibilityMatrix
#check physicalCompatibilityRealForm
#check physicalCompatibilityImagForm
#check physicalReadingForms
#check phaseCompatibilityMatrix_realPair_apply
#check physicalReadingForms_isAlt
#check phaseCompatibilityMatrix_realPair_eq_zero_iff
#check physicalCompatibilityForms_conjugate
#check physicalReadingForms_conjugate_independent_iff

#print axioms phaseCompatibilityMatrix
#print axioms physicalCompatibilityRealForm
#print axioms physicalCompatibilityImagForm
#print axioms physicalReadingForms
#print axioms phaseCompatibilityMatrix_realPair_apply
#print axioms physicalReadingForms_isAlt
#print axioms phaseCompatibilityMatrix_realPair_eq_zero_iff
#print axioms physicalCompatibilityForms_conjugate
#print axioms physicalReadingForms_conjugate_independent_iff

#check exists_physical_plane_election

#print axioms exists_physical_plane_election

#check restrictPhysicalLeftPair
#check physicalRightColumns_restrictPhysicalLeftPair

#print axioms restrictPhysicalLeftPair
#print axioms physicalRightColumns_restrictPhysicalLeftPair

end CriticalEmbedding.NewBatch06
