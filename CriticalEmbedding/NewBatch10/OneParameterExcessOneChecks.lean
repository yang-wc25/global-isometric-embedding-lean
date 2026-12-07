import CriticalEmbedding.NewBatch10.OneParameterExcessOne

section
set_option pp.all true
set_option pp.universes true
set_option pp.deepTerms true
set_option pp.maxSteps 2000000
set_option maxRecDepth 10000

#check @CriticalEmbedding.NewBatch10.plane_scalar_critical_endpoint
#check @CriticalEmbedding.NewBatch10.ae_surjective_slice_fderiv_at_zero_one_parameter_excess_one
end

section
set_option pp.all false
set_option pp.universes false

#print axioms CriticalEmbedding.NewBatch10.plane_scalar_critical_endpoint
#print axioms CriticalEmbedding.NewBatch10.ae_surjective_slice_fderiv_at_zero_one_parameter_excess_one
end
