import CriticalEmbedding.Feedback.Neon2Band1Geometry
import CriticalEmbedding.Feedback.Neon2HighOrderFirstArray
import CriticalEmbedding.Feedback.Neon2HighOrderInitialArray
import CriticalEmbedding.Feedback.Neon2RoomTemplateJets

/-!
# Arbitrary-Order `J₂` Room Geometry, Affine Row/Frame Jets & Template Jets (`Neon2HighOrderRoomJets`)

Thin top-level aggregator re-exporting all 15 public declarations of
`CriticalEmbedding.Feedback.Neon2HighOrderRoomJets` from its four independently verified slices:
- `Neon2Band1Geometry` (`exists_wide_band1_cap`, `exists_coarse_band1_partition`,
  `admitsBand_coarse_band1`, `continuousOn_nominalPacketShape_on_unitChartCore`,
  `continuousOn_nominalPacketDerivative_on_unitChartCore`)
- `Neon2HighOrderFirstArray` (+ `Neon2FirstArrayBudget`: `FirstArrayOrderAt`,
  `FirstArrayOrderAt.shape_budget`, `stage0_firstArrayOrderAt_of_positiveRows`,
  `later_firstArrayOrderAt_of_cap`, `later_highOrder_affine_row_frame_on_band`)
- `Neon2HighOrderInitialArray` (`stage0_highOrder_affine_row_frame_on_band`)
- `Neon2RoomTemplateJets` (`twoBandSlowFee`, `twoBandJointFee`, `twoBandSlowFee_ge_one`,
  `highOrder_room_template_and_gaussian_jets`)
-/
