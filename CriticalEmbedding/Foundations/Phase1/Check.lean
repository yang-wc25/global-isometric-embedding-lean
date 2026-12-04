import CriticalEmbedding.Foundations.Phase1.Interfaces
import CriticalEmbedding.Foundations.Phase1.TensorInterfaces

/-! Phase 1: exact signatures and axioms of the proved foundational leaves.
The target remains a proposition; no global existence theorem is checked here. -/

set_option pp.universes true

#check CriticalEmbedding.Phase1.common_dimension_tail
#print axioms CriticalEmbedding.Phase1.common_dimension_tail

#check CriticalEmbedding.Phase1.dimension_split
#print axioms CriticalEmbedding.Phase1.dimension_split

#check CriticalEmbedding.Phase1.vertical_height_room
#print axioms CriticalEmbedding.Phase1.vertical_height_room

#check CriticalEmbedding.Phase1.stress_kernel_finrank
#print axioms CriticalEmbedding.Phase1.stress_kernel_finrank

#check CriticalEmbedding.Phase1.finite_components
#print axioms CriticalEmbedding.Phase1.finite_components

#check CriticalEmbedding.Phase1.second_countable_source
#print axioms CriticalEmbedding.Phase1.second_countable_source

#check CriticalEmbedding.Phase1.inducedMetric_eq_inner_mvfderiv
#print axioms CriticalEmbedding.Phase1.inducedMetric_eq_inner_mvfderiv

#check CriticalEmbedding.Phase1.inducedMetric_add_apply
#print axioms CriticalEmbedding.Phase1.inducedMetric_add_apply

#check CriticalEmbedding.Phase1.prescribed_metric_of_derivative_limit
#print axioms CriticalEmbedding.Phase1.prescribed_metric_of_derivative_limit

#check CriticalEmbedding.Phase1.mfderiv_injective_of_prescribed_metric
#print axioms CriticalEmbedding.Phase1.mfderiv_injective_of_prescribed_metric

#check CriticalEmbedding.Phase1.embedding_and_injective_mfderiv_of_prescribed_metric
#print axioms CriticalEmbedding.Phase1.embedding_and_injective_mfderiv_of_prescribed_metric

#check CriticalEmbedding.Phase1.empty_witness
#print axioms CriticalEmbedding.Phase1.empty_witness

#check CriticalEmbedding.Phase1.symmetric_congr
#print axioms CriticalEmbedding.Phase1.symmetric_congr

#check CriticalEmbedding.Phase1.contraction_after_transport
#print axioms CriticalEmbedding.Phase1.contraction_after_transport

#check CriticalEmbedding.Phase1.endomorphism_after_transport
#print axioms CriticalEmbedding.Phase1.endomorphism_after_transport

#check CriticalEmbedding.Phase1.symmetricSquareLinearMap_product
#print axioms CriticalEmbedding.Phase1.symmetricSquareLinearMap_product

#check CriticalEmbedding.Phase1.symmetric_contraction_natural
#print axioms CriticalEmbedding.Phase1.symmetric_contraction_natural

#check CriticalEmbedding.Phase1.givenMetric_isSmoothSymmetricTensor
#print axioms CriticalEmbedding.Phase1.givenMetric_isSmoothSymmetricTensor

#check CriticalEmbedding.Phase1.metric_fiber_isSymm
#print axioms CriticalEmbedding.Phase1.metric_fiber_isSymm

#check CriticalEmbedding.Phase1.metric_pairing_contMDiff
#print axioms CriticalEmbedding.Phase1.metric_pairing_contMDiff

#check GlobalEmbedding.Paper.inducedMetric
#check GlobalEmbedding.Paper.inducedMetric_apply
#print axioms GlobalEmbedding.Paper.inducedMetric_apply
#check GlobalEmbedding.Paper.symmetricSquare_finrank
#print axioms GlobalEmbedding.Paper.symmetricSquare_finrank
