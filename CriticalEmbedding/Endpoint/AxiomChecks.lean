import CriticalEmbedding.Endpoint.DimensionChecks
import CriticalEmbedding.Endpoint.InterfaceChecks
import CriticalEmbedding.Endpoint.LogarithmicChecks

/-!
# Audit of the phase-one endpoint deductions

The declarations below are proved auxiliary results. The unconditional global
prescribed-metric theorem has not been declared; auditing its target definition
would not replace auditing a proof of it.
-/

#print axioms CriticalEmbedding.Endpoint.fourPointCharge
#print axioms CriticalEmbedding.Endpoint.simultaneousCubicCharge
#print axioms CriticalEmbedding.Endpoint.restrictedSchurCharge_of_budget
#print axioms CriticalEmbedding.Endpoint.fullSchurCharge_of_budget
#print axioms CriticalEmbedding.Endpoint.dyadicPencilBudget
#print axioms CriticalEmbedding.Endpoint.pencilDimensionBound_fits
#print axioms CriticalEmbedding.Endpoint.pencilDimensionBound_small
#print axioms CriticalEmbedding.Endpoint.jointSchurBudget
#print axioms CriticalEmbedding.Endpoint.onTail_forall_mem
#print axioms CriticalEmbedding.Endpoint.injective_mfderiv_of_prescribedMetric
#print axioms CriticalEmbedding.Endpoint.sameMap_conclusion
#print axioms CriticalEmbedding.Endpoint.exists_witness_of_isEmpty
#print axioms CriticalEmbedding.Endpoint.pencilTestDimension_le_dyadic
#print axioms CriticalEmbedding.Endpoint.pencilTestDimension_fits
#print axioms CriticalEmbedding.Endpoint.pencilTestDimension_small
#print axioms CriticalEmbedding.Endpoint.sqrtLossBudget
#print axioms CriticalEmbedding.Endpoint.schurBudget_of_corankBound
