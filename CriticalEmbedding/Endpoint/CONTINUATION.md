# Endpoint: proof continuation on the actual physical sequence

This continues the published first packet; it is not a new inventory. The fixed
manuscript is `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The first focus remains lines
3719–3723, with the incoming global dependencies retained. Only
`CriticalEmbedding/Endpoint/` is written. The public DAG remains unfrozen and
none of these candidates has been added to the public entry point.

## What is now proved

`physicalSeries_embedding`, `physicalSeries_embedding_of_increment_budgets`
and `physicalSeries_embedding_of_derivative_budgets` conclude, for the same
explicit function

\[
P(x)=F_0(x)+\sum_{j=0}^{\infty}U_j(x),
\]

all four fields of the prescribed-metric conclusion: smoothness, topological
embedding, injectivity of the actual manifold differential at every point,
and equality of its actual induced metric with the independently supplied
smooth positive metric `g`. Their target is exactly `E (criticalDim n)`.
The endpoint does not assume any of these four conclusions about `P`.

These are **proved consumers of actual operation estimates**. The arbitrary
closed-manifold construction of those operations and the unconditional theorem
of type `PrescribedMetricTarget` are still open. A conditional consumer and
the build of the target proposition are not the final theorem.

| Module | Proved role | Fixed TeX |
| --- | --- | --- |
| `SequenceIdentity.lean` | The actual recurrence gives equality with finite partial sums as functions, and convergence of those same iterates to the named sum. The actual power recurrence has positive amplitudes tending to zero. Original residuals use `g` and `F j`; a basis can be chosen separately in each tangent fiber. | 3474–3485, 3520–3529, 3664–3676 |
| `GradeControl.lean` | The actual width recurrence implies the actual observed grade tends to infinity. Unique membership in finite operation blocks and summable block quotas give one summable control and eventual bounds at every fixed derivative order on the same chart buffer. | 3457–3516, 3589–3669 |
| `SeriesEndpoint.lean` | Instantiates the pinned smooth metric-series theorem with the actual partial sums and the normalized original residual, then transfers eventual finite-iterate height bounds to this same sum. | 3664–3715 |
| `HeightSeparation.lean` | Retains chord margin `cb-L` and cross-component margin `db-2η`; strict `L<cb` and `2η<db` give global injectivity of the map with that projected height. Empty and disconnected sources are allowed. | 3688–3715 |
| `IncrementBudgets.lean` | Telescopes the actual finite history and charges each actual projected increment once. Nonnegative summable charges supply every prefix budget. | 3636–3646, 3688–3715 |
| `PhysicalSeries.lean` | Uses a single continuous linear height projection in the recurrence, increment estimates, limit and embedding conclusion. Its reference is the actual installed height. | 3664–3715 |
| `PathHeight.lean` | Integrates the actual differential along smooth paths, takes the intrinsic-distance infimum, proves finiteness within a component, and converts to the real chord estimate. The zero-bound case is handled using a finite-distance path rather than an invalid `0·∞` inference. | 3704–3710 |
| `DerivativeSeries.lean` | Obtains every increment's smoothness from the existing chart buffers. The same explicit auxiliary metric determines both intrinsic distance and source derivative norm; ambient derivative and value charges are projected once and passed to the full endpoint. | 3664–3715 |
| `InstalledHeight.lean` | Transfers the full height certificate through finite actual displacements, retaining its precise positive reserves for the subsequent series. | 2264–2267, 2303–2307, 3702–3714 |
| `ReferenceInstallationBridge.lean` | Reuses the proved Reference producer to choose the two margins before any installation history. Only the original projected height is fixed; all other initial coordinates may vary afterward. The finitely many actual operations retain their exact remaining margins. | 224–231, 2264–2267, 2303–2307, 3702–3714 |
| `PhysicalScaling.lean` | Proves the complete tensor scaling identity for `s*μ • native (s⁻¹ • (x-c))` and transfers its norm bound to an equal actual chart representative on the same open window. This includes derivative order zero. | 3314–3316, 3664–3669 |
| `UniformThreshold.lean` | Proves the quantified arithmetic inventory described below on one explicit tail, with every allowed loss, divisor, direction count and earlier span dimension still quantified after that tail is chosen. | 352, 409–444, 1123–1158, 1348–1354, 1381–1383, 1481–1520, 1581–1615, 1916–1923, 1948, 3720 |

### Identity of the map, the metric, and the controls

The recurrence is `F (j+1) x = F j x + U j x`. It is used both in the metric
series identity and in the finite-height budget. It is not replaced by a
separately selected convergence sequence. The exact metric residual is
`Installation.originalResidual g (F j)`, namely the original `g` minus the
actual induced metric. The normalization is multiplication by
`(μ^2 * h j)⁻¹`; positivity of `μ` and every actual `h j` justifies its inverse.
The theorem derives `h j → 0` from `h (j+1) = (h j)^(65/32)` and
`0 < h 0 < 1`, then uses `μ * sqrt (h j)` as the old limit lemma's defect
scale. The square of that scale is exactly `μ²*h j`.

Residual control in one finite basis at each point is extended to every
tangent pair by finite bilinear expansion. No smooth global frame or
trivialization of `TM` is assumed. The same buffer around a point works for
all derivative grades; each grade gets its own finite constant and starting
index. The block argument does not switch the summation control or the limit
when the grade changes.

The auxiliary metric in `DerivativeSeries` can be different from `g`.
Its `RiemannianBundle` instance binds both the derivative norm and the distance
in the reference margins. It does not replace `g` in the residual or the final
metric equation. Compactness is used only where needed to obtain an embedding
from a smooth global injection. There is no orientation, connectedness,
nonemptiness, global-frame or extra-coordinate premise.

### Exact scope of the common arithmetic tail

Write `S(n) = ceil(sqrt n)`. For a specified natural number `C`, the proved
threshold is

\[
T(C)=\max\{2^{40},[200(C+128)]^2\}.
\]

`arithmeticOnTail C n` proves its `ArithmeticOnTail n C` inventory for every
`n ≥ T(C)`. The inventory includes the explicit logarithmic pencil dimension,
the fixed-energy arithmetic already proved by Stress, four-point and cubic
fees, all the stated pencil exclusions and directness inequalities, and both
Schur charges for every `J ≤ C*S(n)`. The same-sheet exclusions quantify
every allowed earlier left span and weak-reading count. The finite-prime
comparisons are explicit exponential inequalities, and the large-prime
comparison holds uniformly for every integer divisor candidate `m>100`.
Those arithmetic comparisons do not themselves produce a successful random
array or prove a probability estimate for it.

The graph part derives the bound on the smallest qualifying dyadic order and
bounds the two programs' explicit `templateSlots` expression by `1400000*n`.
The actual point, incidence, template, independent reserve and additional
`C*n*S(n)` slot bounds fit the original vertical inventory. This does not
construct the finite projective plane, identify every geometric changed name
with the counted lists, or supply the bound on the additional names.

The threshold has no manifold or metric argument. A final application still
needs a **single absolute** `C` covering all actual permitted graphs, marks,
one-/two-direction kernels and extra slots before a manifold is chosen.
The output must also cover every dimension test needed to invoke the actual
construction. `T(C)` is therefore not asserted to be Theorem 1's `n₀`.

## Newly available reference producer and order of choices

Main `63c2e913b473876c1bbf22be22d35852e18e70cf` supplies
`Reference.exists_heightMargins_of_injective_immersion` in `HeightCharts.lean`.
It takes the same actual C¹ injective immersive height and an explicit smooth
auxiliary metric, and proves the two positive margins for its intrinsic
component distance, including positivity at distinct same-component points.
The empty and cross-component cases are part of that proof. The new sources
were fetched at that commit and verified by their Git blobs. Its reference
receipt is `Reference/CONTINUATION.md`; it is now a genuine producer available
to this endpoint, not an additional margin axiom.

`exists_heightMargins_before_finite_installation` now actually builds against
that producer. Its order is `auxiliary, b, smooth/injective/immersive b`, then
`∃ cb db`, then `∀ N K project F U ...`. It only requires
`project (F 0 x) = b x`. The actual recurrence, projected derivatives and
value estimates are required for `j<K` alone. The installed endpoint is exactly
`F K`, and its margins are exactly `cb-L` and `db-2η`. Its target dimension,
other initial coordinates and finite installation history are quantified after
the original height margins, so they are not inadvertently frozen too early.

The parallel Reference and Endpoint path/perturbation proofs have overlapping
scope. New adapters reuse the Reference producer. Two uncompiled duplicate
drafts for intrinsic positivity and component separation were withdrawn from
this publication after that producer became available.

The order of choices is material. A candidate considered in this window fixed
an already installed, potentially nonisometric `F0` before asking for arbitrarily
small total derivative corrections. That candidate was withdrawn after two
independent reviews: such a family would force the induced metric of `F0`
itself to equal `g`. This was an error in the candidate interface, not an error
found in the paper. The correct order in TeX 3333–3351 and 3460–3469 preserves
the original height or its reserved margins first, chooses the small budget,
then permits the corresponding installed `F0`, `h0`, `s` and `μ` to be produced.
Once one such installation and series are selected, all conclusions concern
that very same sequence and its explicit sum.

## First still-unclosed inputs

For the dimension edge, the first remaining substantive input is the uniformly
absolute geometric loss/slot bound, including the actual held kernels in TeX
1337–1390 and 1567–1573. Supplying one bound for a fixed manifold or fixed mark
does not close that quantifier. The numerical theorem now discharges the
listed comparisons once that genuinely uniform producer is supplied.

For the physical endpoint, the missing producer must construct the jointly
controlled actual `F`, `U`, block partition and coefficient data from each
eligible arbitrary `M,g`. It must deliver their fixed-buffer all-order
estimates, actual step equations, original residual bounds, and the two
remaining height budgets. The unsmoothed transfer term in TeX 3520–3529 must
still be charged. Estimates for a smoothed comparison map alone do not meet
the actual-residual input. All forcing/velocity/defect estimates must describe
the same global displacement. These are I04/Q04/L01–L04 construction inputs;
their absence is not repaired with a new axiom or by assuming the endpoint.

In the global source order, the Reference continuation still identifies TeX
81–93 as its first geometric missing construction: one controlled-dimensional
height projection avoiding both tangent and secant failures. The new height
margin producer consumes that height; it does not construct it in dimension
`2*n+1`. The horizontal start and subsequent reference construction also
remain separate obligations. Thus an unfrozen interface is not the only
obstacle to the unconditional theorem.

## Verification and reproducible scope

The toolchain is Lean 4.35.0, compiler
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The unchanged manifest pins Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. Every module listed in the first
table has a successful explicit target build and an independent source check.
The source and imported-object axiom receipts are in
`validation/continuation-*.log`; diagnostic attempts remain distinguishable by
their nonzero exit codes. The two direct root-owned series wrappers also pass
`-DwarningAsError=true`. No diagnostic failure is counted as a proof.

`ContinuationChecks.lean` explicitly enumerates the proved declarations for a
separate transitive axiom audit. It includes the previous seventeen deductions.
Every reported successful final proof closure is a subset of `propext`,
`Classical.choice`, and `Quot.sound`. The exact source/log inventory and the
combined commands are recorded with the publication checkpoint. No declaration
of the unconditional theorem is printed because no proof of it exists yet.

```sh
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake build CriticalEmbedding.Endpoint.ContinuationChecks
LEAN_NUM_THREADS=1 lake env lean -j1 CriticalEmbedding/Endpoint/ContinuationChecks.lean
LEAN_NUM_THREADS=1 lake env lean -j1 -DwarningAsError=true CriticalEmbedding/Endpoint/DerivativeSeries.lean
LEAN_NUM_THREADS=1 lake env lean -j1 -DwarningAsError=true CriticalEmbedding/Endpoint/UniformThreshold.lean
```

The default root still imports the target definition alone. Its successful
build is evidence about that scope only. Publication is restricted to the
owned directory, based on a freshly synchronized main with `expected_sha`
and `force=false`; the published files are then fetched individually and
compiled from those exact bytes. The independent post-publication receipt is
recorded afterward to avoid a circular self-hashing log.

## Reuse added in this continuation

The current proof actually imports and builds
`GlobalEmbedding.Offline.smooth_repair_series_metric_limit` from
`Offline/ChartSeriesLimit.lean` at the pinned export commit, without a
parallelizability or extra-coordinate assumption. `PhysicalScaling` reuses
`GlobalEmbedding.Continuation.iteratedFDeriv_slowDilation` from
`Smoothing/WeightedActualInverse.lean`, also at that commit. These are precise
module reuses, not applications of the older parallelizable main theorem.
The export has no established blanket license for its original code, as
already recorded in `REUSE_AUDIT.md`; the existing dependency pin is unchanged.

Mathlib's Riemannian path/distance, function-series and calculus modules are
used at the same exact SHA under Apache-2.0. Targeted cache retrieval is an
environment step and is recorded separately from theorem compilation.
Neither an entire fresh Mathlib rebuild nor a fresh local Janet–Cartan or
Sphere Eversion build is claimed in this continuation.
