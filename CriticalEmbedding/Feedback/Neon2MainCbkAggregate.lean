import CriticalEmbedding.Feedback.Neon2MainRadialHaarSpec
import CriticalEmbedding.Feedback.Neon2MainSubBallQuadratureAggregate
import CriticalEmbedding.Feedback.Neon2MainCbkCokernelAggregate
import CriticalEmbedding.Feedback.Neon2MainCbkSlowJetsAggregate
import CriticalEmbedding.Feedback.Neon2MainCbkGroundStressAggregate

/-!
# Finite `cbk` Half-Radius Tube Aggregations (`Neon2MainCbkAggregate`)

Pure re-export barrel combining the 5 decoupled aggregation slices:
1. `Neon2MainRadialHaarSpec`
2. `Neon2MainSubBallQuadratureAggregate`
3. `Neon2MainCbkCokernelAggregate` (`cbk_halfRadius_cokernel_and_box_bounds`)
4. `Neon2MainCbkSlowJetsAggregate` (`cbk_halfRadius_pullback_slow_jets`)
5. `Neon2MainCbkGroundStressAggregate` (`cbk_halfRadius_groundStress_lip_and_jets`)
-/
