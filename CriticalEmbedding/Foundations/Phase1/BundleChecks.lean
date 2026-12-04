import CriticalEmbedding.Foundations.Phase1.StressBundleCore

/-! Checks of the constructed symmetric-square core and its three proved
properties. The three data definitions are printed to audit the construction;
they are not counted as proofs of the global embedding theorem. -/

#check CriticalEmbedding.Phase1.symmetricSquareCore
#print axioms CriticalEmbedding.Phase1.symmetricSquareCore

#check CriticalEmbedding.Phase1.symmetricSquareCore_isContMDiff
#print axioms CriticalEmbedding.Phase1.symmetricSquareCore_isContMDiff

#check CriticalEmbedding.Phase1.stressBundleCore
#print axioms CriticalEmbedding.Phase1.stressBundleCore

#check CriticalEmbedding.Phase1.stressBundleCore_isContMDiff
#print axioms CriticalEmbedding.Phase1.stressBundleCore_isContMDiff

#check CriticalEmbedding.Phase1.stressFiberEquiv
#print axioms CriticalEmbedding.Phase1.stressFiberEquiv

#check CriticalEmbedding.Phase1.stressBundleCore_localTriv_product
#print axioms CriticalEmbedding.Phase1.stressBundleCore_localTriv_product
