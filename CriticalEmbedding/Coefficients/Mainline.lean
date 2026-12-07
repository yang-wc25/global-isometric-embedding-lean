import CriticalEmbedding.Incidence.Mainline
import CriticalEmbedding.Coefficients.CanonicalPrimeUniformBounds
import CriticalEmbedding.Coefficients.ComplexSliceRank
import CriticalEmbedding.Coefficients.BundleMaskedSpan
import CriticalEmbedding.Coefficients.HeldInertia
import CriticalEmbedding.Coefficients.JointFirstRank
import CriticalEmbedding.Coefficients.MaskedSpan
import CriticalEmbedding.Coefficients.MaterialRawScores
import CriticalEmbedding.Coefficients.OptionalMaskBudget
import CriticalEmbedding.Coefficients.PencilStallStrata
import CriticalEmbedding.Coefficients.PhysicalCoefficientWindow
import CriticalEmbedding.Coefficients.PrefixKernelFrame
import CriticalEmbedding.Coefficients.ProjectiveScoreCharts
import CriticalEmbedding.Coefficients.PurePointSites
import CriticalEmbedding.Coefficients.QuadraticIncidence
import CriticalEmbedding.Coefficients.RawScoreElection
import CriticalEmbedding.Coefficients.RealInertiaElection
import CriticalEmbedding.Coefficients.RetainedMaskElection
import CriticalEmbedding.Coefficients.SparseGramIncidence
import CriticalEmbedding.Coefficients.SparseGramWitness
import CriticalEmbedding.Coefficients.SparseRealExclusion
import CriticalEmbedding.Coefficients.SparseComplementLoss
import CriticalEmbedding.Coefficients.SequentialPencilStalls
import CriticalEmbedding.Coefficients.SymmetricStressCharts
import CriticalEmbedding.Coefficients.Continuation.AbsoluteScoreBudgets
import CriticalEmbedding.Coefficients.Continuation.ActualJetIncidence
import CriticalEmbedding.Coefficients.Continuation.AffineJetElection
import CriticalEmbedding.Coefficients.Continuation.CommonNumericalElection
import CriticalEmbedding.Coefficients.Continuation.ManifoldFiniteOrder
import CriticalEmbedding.Coefficients.Continuation.ManifoldSmallCoupling

/-!
# Coefficients mainline exports

Stress and Installation may import this module for the common integer
election, actual unchanged-row kernel transfer, absolute deterministic
one-/two-direction counts, real inertia, the same measured masked-score
window on genuine varying fibers, and real parameter elimination of ordinary
quadratic witnesses. The joint first-rank and real-inertia elections now use
the same actual global scalar family and its material cotangent stresses.

The canonical public conclusions include `actual_measured_score_window`,
`masked_compression_rotation`, `absoluteHeldInertiaNeighborhood`,
`oneTwoDirectionAbsoluteBound`, and `namedJetSpecialScore_projection_null`.
Further exports are `electAbsoluteMaterialInertia`,
`ae_rawDeletionExclusion_of_sparse_special`, and
`actual_master_bundle_masked_window`. They retain the same material firsts,
measured solution, held rows and masks.
The sparse Gram exports compute the actual joint Schur/Gram normal derivative
and the bounded-star witness coordinates; `exists_material_raw_election`
uses the real scalar atlas and the exact symmetric tensor dimension.
The bounded real sparse test now includes the genuine registered firsts and
all ranks from 3 through 10000. Actual transition-mask costs and the regular
and radical equations for an individual pencil stall are also exported.
`exists_physical_coefficient_window` retains the same chosen scalar tuple,
physical tensor sections, masks and measuring solution through every finite
jet order. The polynomial prefix kernel frame and causal joint normal map
retain all raw-dependent unselected data as ancillary data.
The raw sparse elections and the exclusion of eight square-root-many
prefix stalls remain mathematical inputs to their respective consumers.
-/
