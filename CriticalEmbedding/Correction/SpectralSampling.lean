import CriticalEmbedding.ThirdBatch10.BufferedSubmersion
import CriticalEmbedding.ThirdBatch10.Checks
import CriticalEmbedding.ThirdBatch10.SpectralRatioMeasureCheck
import CriticalEmbedding.ThirdBatch10.SpectralRatioColumnJetCheck
import CriticalEmbedding.ThirdBatch10.SpectralRatioLawCheck

/-! Core entry point for the existing spectral sampling estimates used by Q02.
The callers supply the same actual ratio, source measure and physical column data.
The source theorems retain all their original hypotheses. -/

namespace CriticalEmbedding.Correction.SpectralSampling

export CriticalEmbedding.ThirdBatch10
  (map_restrict_prod_Icc_le_of_abs_deriv_ge
   map_restrict_prod_Icc_le_of_abs_deriv_ge_on_buffer
   map_affine_restrict_prod_withDensity_le
   map_spectralRatio_restrict_prod_Icc_le
   hasDerivAt_physical_spectralRatio_of_column_jets
   map_physical_spectralRatio_restrict_prod_Icc_le)

end CriticalEmbedding.Correction.SpectralSampling
