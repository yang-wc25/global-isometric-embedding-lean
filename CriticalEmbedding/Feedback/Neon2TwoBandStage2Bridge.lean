import CriticalEmbedding.Feedback.Neon2TwoBandRegisterTransport
import CriticalEmbedding.Feedback.Neon2TwoBandRoomTransport
import CriticalEmbedding.Feedback.Neon2RadialTraceShrink
import CriticalEmbedding.Feedback.Neon2ChargedPhaseTransport
import CriticalEmbedding.Feedback.Neon2Stage2UniformReserve
import CriticalEmbedding.Feedback.Neon2Band1DensityFloor
import CriticalEmbedding.Feedback.Neon2Band1RoomClosureCore
import CriticalEmbedding.Feedback.Neon2TwoBandRoomGeometry

/-!
# Single-Step Two-Band Stage-2 Bridge (`Neon2TwoBandStage2Bridge`)

Thin top-level aggregator re-exporting all 27 public declarations of
`CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge` from its eight independently verified slices:
- `Neon2TwoBandRegisterTransport` (`originalSiteLatticeWeight_imagSmooth`,
  `sampledPrimaryRightLabel`, `relabelPrimaryToRight`, `materialIntegerPhase_congr_left`,
  `materialIntegerPhase_single_inr_eq_swap`, `materialGridMeanData_relabel_to_right`,
  `observedVelocityWindow_relabel_to_right`, `mixedPrimaryCover_relabel_to_right`,
  `materialGridMeanData_phase_wave_congr_left`, `observedVelocityWindow_phase_wave_congr_left`,
  `mixedPrimaryCover_phase_wave_congr`)
- `Neon2TwoBandRoomTransport` (`originalSpatialSiteRoom_shrinkRadius`,
  `materialHaarRoom_withForcing`, `originalSpatialSiteRoom_withDemand`,
  `originalSpatialSiteRoom_withDemand_radius`, `originalSpatialSiteRoom_withDemand_cut`,
  `originalSpatialSiteRoom_withDemand_window_subset`, `reachedGaussianPartition_withDemand`,
  `reachedGaussianPartition_withDemand_bumps`)
- `Neon2RadialTraceShrink` (`originalRadialRoomTrace_shrinkRadius`)
- `Neon2ChargedPhaseTransport` (`chargedGridCard_withDemand_eq`,
  `chargedGridPhaseData_withDemand_eq`)
- `Neon2Stage2UniformReserve` (`stage2UniformReserve`, `stage2UniformReserve_pos`,
  `stage2_zero_intensity_floor`)
- `Neon2Band1DensityFloor` (`stage2_band1_density_floor_and_jets`)
- `Neon2Band1RoomClosureCore` (`stage2MeanSourceCoeff`, `stage2_band1_primary_and_mean_on_room`)
- `Neon2TwoBandRoomGeometry` (`stage2_band1_primary_and_mean_of_radial_rooms`)
-/
