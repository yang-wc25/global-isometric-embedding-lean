import CriticalEmbedding.Foundations.Phase1.NestedKernelComparison

/-! Full signatures for the two nested-atlas interfaces whose ordinary
pretty-printing reached the depth limit in MaterialGeometryChecks. -/

set_option pp.maxSteps 100000
set_option pp.deepTerms true

#check @CriticalEmbedding.Phase1.nestedKernelHilbert_param_contMDiff_iff
#check @CriticalEmbedding.Phase1.nestedKernelTotalDiffeomorph
