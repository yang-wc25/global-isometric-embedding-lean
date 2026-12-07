import CriticalEmbedding.ThirdBatch10.IntegerCarrierJets
import CriticalEmbedding.ThirdBatch10.IntegerCarrierChecks
import CriticalEmbedding.ThirdBatch10.IntegerCarrierTreeCheck
import CriticalEmbedding.ThirdBatch10.IntegerCarrierSegmentCheck
import CriticalEmbedding.ThirdBatch10.IntegerCarrierQuadraticCheck

/-! Core entry point for the existing integer-carrier identities and jet estimates.
The occurrence-tree estimate uses the net labels after genuine cancellations;
the original phase functions and fastest surviving wavelength are unchanged. -/

namespace CriticalEmbedding.Correction.IntegerCarriers

export CriticalEmbedding.ThirdBatch10
  (normalized_carrier_fderiv_and_jet_bound
   integer_carrier_product_eq_exp
   normalized_integer_carrier_product_jet_bound
   normalized_integer_carrier_tree_jet_bound
   normalized_integer_carrier_segment_bound
   quadratic_real_carrier_formula_and_lipschitz)

end CriticalEmbedding.Correction.IntegerCarriers
