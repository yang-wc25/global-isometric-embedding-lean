module

public import CriticalEmbedding.NewBatch01.AffineQuadratic
public import CriticalEmbedding.NewBatch01.AnalyticRankCone
public import CriticalEmbedding.NewBatch01.AnalyticSubmersion
public import CriticalEmbedding.NewBatch01.CoordinateDetection
public import CriticalEmbedding.NewBatch01.CoordinateGerm
public import CriticalEmbedding.NewBatch01.LowRankCone
public import CriticalEmbedding.NewBatch01.OrdinaryHost
public import CriticalEmbedding.NewBatch01.OrdinaryQuadratic
public import CriticalEmbedding.NewBatch01.PolynomialDetection
public import CriticalEmbedding.NewBatch01.ProjectiveQuadratic
public import CriticalEmbedding.NewBatch01.QuadraticDetection
public import CriticalEmbedding.NewBatch01.RankClosure
public import CriticalEmbedding.NewBatch01.RankFactorization
public import CriticalEmbedding.NewBatch01.RankOpen
public import CriticalEmbedding.NewBatch01.SchurCoordinateGerm
public import CriticalEmbedding.NewBatch01.SubmersiveOrdinary
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Independent threshold and signature checks for the Schur cone detector. -/

public section

namespace CriticalEmbedding.NewBatch01

/-- A concrete quadratic vanishes on the entire rank-at-most-one cone of three-by-three
matrices but has value one at the identity. The formula also identifies its degree. -/
theorem rankOneCone_misses_quadratic {𝕜 : Type*} [Field 𝕜] :
    ∃ q : Matrix (Fin 3) (Fin 3) 𝕜 → 𝕜,
      (∀ A, q A = A 0 0 * A 1 1 - A 0 1 * A 1 0) ∧
      (∀ A, A.rank ≤ 1 → q A = 0) ∧ q 1 = 1 := by
  let q (A : Matrix (Fin 3) (Fin 3) 𝕜) := (A.submatrix Fin.castSucc Fin.castSucc).det
  refine ⟨q, ?_, ?_, ?_⟩
  · intro A
    exact Matrix.det_fin_two _
  · intro A hA
    by_contra h
    have hfull := Matrix.rank_of_det_ne_zero h
    have hsmall := (A.rank_submatrix_le (Fin.castSucc : Fin 2 → Fin 3) Fin.castSucc).trans hA
    rw [hfull, Fintype.card_fin] at hsmall
    exact (by decide : ¬ (2 : ℕ) ≤ 1) hsmall
  · simp [q, Matrix.det_fin_two, Matrix.submatrix]

-- Coverage of all exported declarations from the proof files and this boundary test.
#check @affine_parts_eq_zero_of_vanish_on
#print axioms affine_parts_eq_zero_of_vanish_on
#check @affine_parts_eq_zero_on_schurCone
#print axioms affine_parts_eq_zero_on_schurCone
#check @exists_nonzero_affine_on_schurCone
#print axioms exists_nonzero_affine_on_schurCone
#check @SchurPoint
#print axioms SchurPoint
#check @SchurFactors
#print axioms SchurFactors
#check @schurBall
#print axioms schurBall
#check @schurFactorMap
#print axioms schurFactorMap
#check @isOpen_schurBall
#print axioms isOpen_schurBall
#check @analyticAt_schurFactorMap
#print axioms analyticAt_schurFactorMap
#check @starConvex_schurFactorMap_preimage
#print axioms starConvex_schurFactorMap_preimage
#check @analytic_zero_on_schurCone_of_ordinary_patch
#print axioms analytic_zero_on_schurCone_of_ordinary_patch
#check @exists_linear_coordinate_completion
#print axioms exists_linear_coordinate_completion
#check @exists_analytic_submersion_chart
#print axioms exists_analytic_submersion_chart
#check @quadratic_eq_zero_of_equiv_basis_tests
#print axioms quadratic_eq_zero_of_equiv_basis_tests
#check @continuous_quadratic_of_finiteDimensional
#print axioms continuous_quadratic_of_finiteDimensional
#check @tendsto_coordinate_ray
#print axioms tendsto_coordinate_ray
#check @affine_parts_eq_zero_of_coordinate_rays
#print axioms affine_parts_eq_zero_of_coordinate_rays
#check @schurCone
#print axioms schurCone
#check @schurBasis
#print axioms schurBasis
#check @zero_mem_schurCone
#print axioms zero_mem_schurCone
#check @smul_mem_schurCone
#print axioms smul_mem_schurCone
#check @rank_add_single_le_two
#print axioms rank_add_single_le_two
#check @single_pair_mem_schurCone
#print axioms single_pair_mem_schurCone
#check @schurBasis_pair_mem_schurCone
#print axioms schurBasis_pair_mem_schurCone
#check @zero_mem_closure_ordinary_of_analytic_submersion
#print axioms zero_mem_closure_ordinary_of_analytic_submersion
#check @ordinary_host_germ_of_open_patch_detection
#print axioms ordinary_host_germ_of_open_patch_detection
#check @exists_ordinary_host_germ_neighborhood_of_analytic_submersion
#print axioms exists_ordinary_host_germ_neighborhood_of_analytic_submersion
#check @analyticAt_quadratic_of_finiteDimensional
#print axioms analyticAt_quadratic_of_finiteDimensional
#check @homogeneous_quadratic_eq_zero_of_ordinary_patch
#print axioms homogeneous_quadratic_eq_zero_of_ordinary_patch
#check @exists_nonzero_quadratic_on_ordinary_patch
#print axioms exists_nonzero_quadratic_on_ordinary_patch
#check @polynomial_eq_zero_of_sparse_evaluations
#print axioms polynomial_eq_zero_of_sparse_evaluations
#check @polynomial_eq_zero_on_schurCone
#print axioms polynomial_eq_zero_on_schurCone
#check @projectiveLinearPart
#print axioms projectiveLinearPart
#check @projectiveQuadraticPart
#print axioms projectiveQuadraticPart
#check @projectiveQuadratic_expand
#print axioms projectiveQuadratic_expand
#check @quadratic_eq_zero_of_projective_parts
#print axioms quadratic_eq_zero_of_projective_parts
#check @homogeneous_quadratic_eq_zero_on_schur_coordinate_germ
#print axioms homogeneous_quadratic_eq_zero_on_schur_coordinate_germ
#check @quadratic_eq_zero_of_basis_tests
#print axioms quadratic_eq_zero_of_basis_tests
#check @exists_nonzero_basis_test
#print axioms exists_nonzero_basis_test
#check @exists_continuous_rank_path
#print axioms exists_continuous_rank_path
#check @mem_closure_rankStratum_fixed_free
#print axioms mem_closure_rankStratum_fixed_free
#check @schurCone_mem_closure_ordinary
#print axioms schurCone_mem_closure_ordinary
#check @exists_rank_factorization
#print axioms exists_rank_factorization
#check @isOpen_matrix_rank_ge
#print axioms isOpen_matrix_rank_ge
#check @rank_mul_eq_middle
#print axioms rank_mul_eq_middle
#check @isOpen_factor_product_rank_eq
#print axioms isOpen_factor_product_rank_eq
#check @affine_parts_eq_zero_on_schur_coordinate_germ
#print axioms affine_parts_eq_zero_on_schur_coordinate_germ
#check @schurBall_same_eq_metricBall
#print axioms schurBall_same_eq_metricBall
#check @exists_ordinary_test_neighborhood_of_analytic_submersion
#print axioms exists_ordinary_test_neighborhood_of_analytic_submersion
#check @rankOneCone_misses_quadratic
#print axioms rankOneCone_misses_quadratic

end CriticalEmbedding.NewBatch01
