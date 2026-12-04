import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import GlobalEmbedding.Targets.FiniteParameterAvoidance
import GlobalEmbedding.Paper.ManifoldFiniteOperatorSmoothness

/-!
# Phase-one checks of existing declarations

This module checks reusable signatures and their axiom closures. It introduces
no coefficient theorem and does not certify the manuscript's generic choices.
-/

#check Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
#check Matrix.fromBlocks_eq_of_invertible₁₁
#check Matrix.rank_of_det_ne_zero
#check Matrix.rank_submatrix_le
#check QuadraticForm.sigPos_add_sigNeg_add_radical
#check MvPolynomial.schwartz_zippel_totalDegree
#check GlobalEmbedding.Paper.finite_parameter_avoidance
#check GlobalEmbedding.Paper.manifold_finite_operator_smooth_iff

#print axioms Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
#print axioms Matrix.fromBlocks_eq_of_invertible₁₁
#print axioms Matrix.rank_of_det_ne_zero
#print axioms QuadraticForm.sigPos_add_sigNeg_add_radical
#print axioms MvPolynomial.schwartz_zippel_totalDegree
#print axioms GlobalEmbedding.Paper.finite_parameter_avoidance
#print axioms GlobalEmbedding.Paper.manifold_finite_operator_smooth_iff
