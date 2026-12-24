import CriticalEmbedding.Feedback.Neon2MainRadialHaarSpec
import CriticalEmbedding.Feedback.Neon2MainSubBallQuadratureAggregate
import CriticalEmbedding.Feedback.Neon2MainCbkCokernelAggregate
import CriticalEmbedding.Feedback.Neon2MainCbkSlowJetsAggregate
import CriticalEmbedding.Feedback.Neon2MainCbkGroundStressAggregate
import CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
import CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
import CriticalEmbedding.Feedback.Neon2MainSlotConditioning
import CriticalEmbedding.Feedback.Neon2MainDrivenStages

/-!
# Finite `cbk` Half-Radius Tube Aggregations (`Neon2MainCbkAggregate`)

Pure re-export barrel combining the 5 decoupled aggregation slices:
1. `Neon2MainRadialHaarSpec`
2. `Neon2MainSubBallQuadratureAggregate`
3. `Neon2MainCbkCokernelAggregate` (`cbk_halfRadius_cokernel_and_box_bounds`)
4. `Neon2MainCbkSlowJetsAggregate` (`cbk_halfRadius_pullback_slow_jets`)
5. `Neon2MainCbkGroundStressAggregate` (`cbk_halfRadius_groundStress_lip_and_jets`)
-/

namespace CriticalEmbedding.Feedback.Neon2MainCbkAggregate

#print axioms prob_integral_sub_norm_le
#print axioms radialMomentBody_and_haar_spec
#print axioms nativeRadialHaar_sheet_spec
#print axioms radialMomentCoordEquiv_angularVector
#print axioms cbk_halfRadius_cokernel_and_box_bounds
#print axioms cbk_halfRadius_pullback_slow_jets
#print axioms cbk_halfRadius_groundStress_lip_and_jets
#print axioms exists_uniform_subBall_quadrature_and_angNorm_prices

end CriticalEmbedding.Feedback.Neon2MainCbkAggregate
