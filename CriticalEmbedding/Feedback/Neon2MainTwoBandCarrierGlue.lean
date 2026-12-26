import CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlueCore
import CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlueRimCarriers

/-!
# Two-Band Transport Palette, Occupancy & `rim.affine` Carrier Glue (`Neon2MainTwoBandCarrierGlue`)

Thin re-export barrel combining the independently verified slices:
- `Neon2MainRimAffineRegisters` (Section 2: `idxClamp`, `rimAffineOfMat*`)
- `Neon2MainTwoBandCarrierGlueOcc` (Section 1A: `transportOccCountCoeff`, `transport_idx_filter_card_of_halo_ratio`, `transport_pointwise_occ_bound`)
- `Neon2MainTwoBandCarrierGlueCore` (Section 1B: `transport_band0/1_cluster_image_card_le`, `transport_stage0/1/2_roomPaletteBound`, `transport_nativeGridPalette_band0/1_card_le`)
- `Neon2MainTwoBandCarrierGlueRimCarriers` (Sections 3-4: `materialGridCarrierSource_restrict_domain`, `transport_twoBand_carriers_on_rim_affine`, `keySlotConditioningWitness_congr_key`, `totalize_*_keySlotConditioning`)
-/
