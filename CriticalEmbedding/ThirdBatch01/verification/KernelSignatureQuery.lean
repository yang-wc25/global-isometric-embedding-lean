import CriticalEmbedding.ThirdBatch01.MovingRegisterKernelDimension

set_option pp.universes true
set_option pp.explicit false
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CriticalEmbedding.ThirdBatch01.registerSymmetricKernelCoordinates
#check @CriticalEmbedding.ThirdBatch01.registerSymmetricKernelFinrank

set_option pp.universes false in
#print axioms CriticalEmbedding.ThirdBatch01.registerSymmetricKernelCoordinates
set_option pp.universes false in
#print axioms CriticalEmbedding.ThirdBatch01.registerSymmetricKernelFinrank
