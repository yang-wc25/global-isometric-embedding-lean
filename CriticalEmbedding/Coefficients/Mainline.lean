module

public import CriticalEmbedding.Incidence.Mainline
public import CriticalEmbedding.Coefficients.CanonicalPrimeUniformBounds
public import CriticalEmbedding.Coefficients.HeldInertia
public import CriticalEmbedding.Coefficients.MaskedSpan
public import CriticalEmbedding.Coefficients.ProjectiveScoreCharts
public import CriticalEmbedding.Coefficients.QuadraticIncidence
public import CriticalEmbedding.Coefficients.Continuation.AbsoluteScoreBudgets
public import CriticalEmbedding.Coefficients.Continuation.ActualJetIncidence
public import CriticalEmbedding.Coefficients.Continuation.AffineJetElection
public import CriticalEmbedding.Coefficients.Continuation.CommonNumericalElection
public import CriticalEmbedding.Coefficients.Continuation.ManifoldFiniteOrder
public import CriticalEmbedding.Coefficients.Continuation.ManifoldSmallCoupling

/-!
# Coefficients mainline exports

Stress and Installation may import this module for the common integer
election, actual unchanged-row kernel transfer, absolute deterministic
one-/two-direction counts, real inertia, the same measured masked-score
window, and real parameter elimination of ordinary quadratic witnesses.

The canonical public conclusions include `actual_measured_score_window`,
`masked_compression_rotation`, `absoluteHeldInertiaNeighborhood`,
`oneTwoDirectionAbsoluteBound`, and `namedJetSpecialScore_projection_null`.
They retain the same material firsts, measured solution, held rows and masks.
The raw sparse elections and the exclusion of eight square-root-many
prefix stalls remain mathematical inputs to their respective consumers.
-/
