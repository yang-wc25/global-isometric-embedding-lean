import CriticalEmbedding.NewBatch10.MvPolynomialSchwartz

section
set_option pp.all true
set_option pp.universes true
set_option pp.deepTerms true
set_option pp.maxSteps 2000000
set_option maxRecDepth 10000

#check @CriticalEmbedding.NewBatch10.exists_schwartz_mvPolynomial_eval_mul_hasFDerivAt
end

section
set_option pp.all false
set_option pp.universes false

#print axioms CriticalEmbedding.NewBatch10.exists_schwartz_mvPolynomial_eval_mul_hasFDerivAt
end
