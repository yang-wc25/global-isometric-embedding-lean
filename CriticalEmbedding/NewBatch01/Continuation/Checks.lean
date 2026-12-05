import CriticalEmbedding.NewBatch01.Continuation.All

/-! Exact signatures and axiom closures of the continuation exports. -/

namespace CriticalEmbedding.NewBatch01

-- CriticalEmbedding/NewBatch01/FiniteJet.lean
#check @compact_linear_analytic_directional_floor
#print axioms compact_linear_analytic_directional_floor
#check @compact_host_quadratic_directional_floor
#print axioms compact_host_quadratic_directional_floor
#check @quadraticCoefficientFunctional
#print axioms quadraticCoefficientFunctional
#check @quadraticCoefficientFunctional_apply_outer
#print axioms quadraticCoefficientFunctional_apply_outer
#check @quadraticCoefficientFunctional_injective
#print axioms quadraticCoefficientFunctional_injective
#check @continuous_quadraticCoefficientFunctional
#print axioms continuous_quadraticCoefficientFunctional
#check @compact_homogeneous_quadratic_jet_floor
#print axioms compact_homogeneous_quadratic_jet_floor

-- CriticalEmbedding/NewBatch01/QuadraticUnitSphere.lean
#check @quadraticCoefficientLinearMap
#print axioms quadraticCoefficientLinearMap
#check @quadraticCoefficientSphere
#print axioms quadraticCoefficientSphere
#check @isCompact_quadraticCoefficientSphere
#print axioms isCompact_quadraticCoefficientSphere
#check @all_unit_quadratics_directional_jet_floor
#print axioms all_unit_quadratics_directional_jet_floor

-- CriticalEmbedding/NewBatch01/HostJetFloor.lean
#check @homogeneousCoordinateEquiv
#print axioms homogeneousCoordinateEquiv
#check @homogeneousCoefficientNorm
#print axioms homogeneousCoefficientNorm
#check @all_unit_affine_host_jet_floor
#print axioms all_unit_affine_host_jet_floor
#check @exists_ordinary_host_jet_floor_neighborhood
#print axioms exists_ordinary_host_jet_floor_neighborhood

-- CriticalEmbedding/NewBatch01/Continuation/CompactHostJetGuard.lean
#check @exists_compact_affine_host_jet_guard
#print axioms exists_compact_affine_host_jet_guard

-- CriticalEmbedding/NewBatch01/Continuation/LocalPredicateChart.lean
#check @localPredicateChart
#print axioms localPredicateChart
#check @localPredicateChart_source
#print axioms localPredicateChart_source
#check @localPredicateChart_target
#print axioms localPredicateChart_target
#check @localPredicateChart_apply_val
#print axioms localPredicateChart_apply_val
#check @localPredicateChart_symm_apply_val
#print axioms localPredicateChart_symm_apply_val
#check @localPredicateChart_comp_val_eventuallyEq
#print axioms localPredicateChart_comp_val_eventuallyEq

-- CriticalEmbedding/NewBatch01/Continuation/OrdinaryHostDimension.lean
#check @ordinary_host_dimension_add_four
#print axioms ordinary_host_dimension_add_four
#check @ordinary_host_dimension_add_five
#print axioms ordinary_host_dimension_add_five

-- CriticalEmbedding/NewBatch01/Continuation/OrdinaryHostJetProduction.lean
#check @exists_produced_ordinary_host_jet_floor
#print axioms exists_produced_ordinary_host_jet_floor

-- CriticalEmbedding/NewBatch01/Continuation/OrdinaryHostProduction.lean
#check @exists_analytic_ordinary_hosts
#print axioms exists_analytic_ordinary_hosts

-- CriticalEmbedding/NewBatch01/Continuation/PencilHostProduction.lean
#check @original_corank_two_iff_schur_rank
#print axioms original_corank_two_iff_schur_rank
#check @exists_square_pencil_ordinary_hosts
#print axioms exists_square_pencil_ordinary_hosts
#check @exists_square_pencil_host_jet_floor
#print axioms exists_square_pencil_host_jet_floor

-- CriticalEmbedding/NewBatch01/Continuation/PencilSchurBlock.lean
#check @analyticAt_rankQSchur
#print axioms analyticAt_rankQSchur
#check @schurOperatorCoordinates
#print axioms schurOperatorCoordinates
#check @rank_schurOperatorCoordinates
#print axioms rank_schurOperatorCoordinates
#check @actual_pencil_rank_eq_add_schur_matrix_rank
#print axioms actual_pencil_rank_eq_add_schur_matrix_rank
#check @actual_pencil_schur_data
#print axioms actual_pencil_schur_data
#check @ordinary_test_of_transverse_operator_pencil
#print axioms ordinary_test_of_transverse_operator_pencil
#check @ordinary_test_of_square_pencil
#print axioms ordinary_test_of_square_pencil

-- CriticalEmbedding/NewBatch01/Continuation/PhysicalPencil.lean
#check @mixedStressAngularPencil
#print axioms mixedStressAngularPencil
#check @mixedStressAngularPencil_apply
#print axioms mixedStressAngularPencil_apply
#check @mixedStressRieszPencil
#print axioms mixedStressRieszPencil
#check @mixedStressRieszPencil_ker
#print axioms mixedStressRieszPencil_ker
#check @ordinary_test_of_physical_mixed_stress_pencil
#print axioms ordinary_test_of_physical_mixed_stress_pencil

-- CriticalEmbedding/NewBatch01/Continuation/ProjectivePencil.lean
#check @surjective_affine_tangent_of_radial_zero
#print axioms surjective_affine_tangent_of_radial_zero
#check @ordinary_test_of_homogeneous_square_pencil
#print axioms ordinary_test_of_homogeneous_square_pencil

-- CriticalEmbedding/NewBatch01/Continuation/RankStratumChart.lean
#check @PivotAmbient
#print axioms PivotAmbient
#check @PivotRankStratum
#print axioms PivotRankStratum
#check @pivotRead
#print axioms pivotRead
#check @pivotGraph
#print axioms pivotGraph
#check @rank_pivotGraph
#print axioms rank_pivotGraph
#check @analyticAt_pivotGraph
#print axioms analyticAt_pivotGraph
#check @pivotLift
#print axioms pivotLift
#check @pivotLift_val
#print axioms pivotLift_val
#check @open_pivotSource
#print axioms open_pivotSource
#check @rankStratumPivotChart
#print axioms rankStratumPivotChart
#check @analyticAt_rankStratumPivotChart
#print axioms analyticAt_rankStratumPivotChart
#check @ordinaryPivotReindex
#print axioms ordinaryPivotReindex
#check @ordinaryWithFreeHomeomorph
#print axioms ordinaryWithFreeHomeomorph
#check @ordinaryPivotChart
#print axioms ordinaryPivotChart
#check @mem_ordinaryPivotChart_source
#print axioms mem_ordinaryPivotChart_source
#check @mem_ordinaryPivotChart_target
#print axioms mem_ordinaryPivotChart_target
#check @analyticAt_ordinaryPivotChart
#print axioms analyticAt_ordinaryPivotChart
#check @ordinaryPivotRead
#print axioms ordinaryPivotRead
#check @ordinaryPivotChart_symm_eq
#print axioms ordinaryPivotChart_symm_eq
#check @exists_ordinaryPivotChart
#print axioms exists_ordinaryPivotChart

-- CriticalEmbedding/NewBatch01/Continuation/SubmersionRankChart.lean
#check @exists_analytic_submersion_openChart
#print axioms exists_analytic_submersion_openChart
#check @predicateInverse
#print axioms predicateInverse
#check @predicateInverse_val
#print axioms predicateInverse_val
#check @submersionPredicateChart
#print axioms submersionPredicateChart
#check @submersionPredicateChart_apply
#print axioms submersionPredicateChart_apply
#check @submersionPredicateChart_symm_apply
#print axioms submersionPredicateChart_symm_apply
#check @analyticAt_submersionPredicate_host
#print axioms analyticAt_submersionPredicate_host

end CriticalEmbedding.NewBatch01
