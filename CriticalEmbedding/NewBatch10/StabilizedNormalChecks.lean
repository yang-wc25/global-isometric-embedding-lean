import CriticalEmbedding.NewBatch10.StabilizedNormalSections

/-! # Kernel checks for the stabilized normal fibers and their sections -/

open CriticalEmbedding.NewBatch10

#print axioms stabilizedNormalFiberMap
#print axioms stabilizedNormalFiberMap_apply
#print axioms mem_normalSpace_graphLeft_iff
#print axioms stabilizedNormalFiberMap_injective
#print axioms stabilizedNormalFiberMap_range
#print axioms contMDiff_stabilizedNormalFiberMap_eval
#print axioms continuous_stabilizedNormalColumns
#print axioms contMDiff_stabilizedNormalSection

#check @contMDiff_stabilizedNormalFiberMap_eval
#check @continuous_stabilizedNormalColumns
#check @contMDiff_stabilizedNormalSection
