import CriticalEmbedding.Coefficients.Checks.FiveMoments
import CriticalEmbedding.Coefficients.Checks.GramDifferential
import CriticalEmbedding.Coefficients.Checks.PrincipalPivot
import CriticalEmbedding.Coefficients.Checks.SparseSupport
import CriticalEmbedding.Coefficients.Checks.CompactKernelGap
import CriticalEmbedding.Coefficients.Checks.Reuse

/-! Independent public checks of the proved phase-one coefficient leaves.
This file is deliberately not imported by the project's theorem entry point. -/

namespace CriticalEmbedding.Coefficients.Phase1Check

#print axioms fiveMoments
#print axioms gramDifferential
#print axioms existsPrincipalPivot
#print axioms eqOfPivotRows
#print axioms sparseFinrankBound
#print axioms existsPivotCoveringColumns
#print axioms nonzeroColumnCardBound
#print axioms compactKernelGap

end CriticalEmbedding.Coefficients.Phase1Check
