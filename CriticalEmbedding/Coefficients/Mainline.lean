import CriticalEmbedding.Incidence.Mainline
import CriticalEmbedding.Coefficients.RewrittenMasterRows
import CriticalEmbedding.Coefficients.DenseRewrittenFunding
import CriticalEmbedding.Coefficients.FixedPlaneSparseElection
import CriticalEmbedding.Coefficients.FundedDirectionWindow
import CriticalEmbedding.Coefficients.RewrittenFundedSections
import CriticalEmbedding.Coefficients.RewrittenAffineMetric
import CriticalEmbedding.Coefficients.FundedScoreElection
import CriticalEmbedding.Coefficients.FundedRawScoreInput
import CriticalEmbedding.Coefficients.BundleMaskedSpan
import CriticalEmbedding.Coefficients.OptionalMaskBudget
import CriticalEmbedding.Coefficients.NativeMainlineElection
import CriticalEmbedding.Coefficients.NativeKernelJetWindows
import CriticalEmbedding.Coefficients.KernelJetTransport
import CriticalEmbedding.Coefficients.MovedAngularVariation
import CriticalEmbedding.Coefficients.InstalledMixedAngularRank
import CriticalEmbedding.Coefficients.OriginalPrimitiveColumns
import CriticalEmbedding.Coefficients.InstalledReferenceFourier
import CriticalEmbedding.Coefficients.OriginalPrimitiveFrames
import CriticalEmbedding.Coefficients.NativeProbeRetraction
import CriticalEmbedding.Coefficients.NativeEnlargedEndpoint
import CriticalEmbedding.Coefficients.NativePolynomialEndpoint
import CriticalEmbedding.Coefficients.NativeTerminalElection
import CriticalEmbedding.Coefficients.FixedSlowCompression
import CriticalEmbedding.Coefficients.MovedTwoMarkRank
import CriticalEmbedding.Coefficients.OriginalSlowCompression
import CriticalEmbedding.Coefficients.ExceptionalParameterDerivatives

/-!
# Incidence and coefficient mainline

The canonical G01–G05 and C01–C05 export retains the existing theorem
names and the original finite plane, funded matrices, scalar family
and material parameter.

* Incidence.Mainline supplies the finite inventory, protected copies,
  flag-star rewrite, original detecting code and funded support bounds.
* DenseRewrittenFunding, FixedPlaneSparseElection and
  FundedDirectionWindow supply the absolute real and complex rank
  estimates. NativeMainlineElection retains the same affine election,
  integer characters, receiver code and actual paid stress window.
* RewrittenMasterRows, RewrittenFundedSections and RewrittenAffineMetric
  identify the intrinsic measurement tensors with the physical
  coefficient matrices and retain the full metric exclusion.
* FundedScoreElection and FundedRawScoreInput give the actual masked
  score synthesis and kernel bounds. BundleMaskedSpan,
  OptionalMaskBudget and NativeKernelJetWindows carry those rows to
  the original moving kernel, compact jet windows and derivative prices.
  KernelJetTransport gives the differential identity for that kernel.

The later Gaussian, signed-pencil, installation and correction
constructions have their own canonical modules. Their callers import
the particular construction they use. This entry records the incidence
and coefficient interface and does not assert PrescribedMetricTarget.

Native validation of this entry and validation of every downstream
module are separate build obligations. The final project gate remains
the whole lake build and the unconditional prescribed-metric theorem.
-/

