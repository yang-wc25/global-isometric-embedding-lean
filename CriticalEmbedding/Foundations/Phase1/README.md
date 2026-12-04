# Foundations phase 1 review package

Window 1 owns `CriticalEmbedding/Foundations/` only. This directory contains
checked interface probes, a fine dependency proposal, and the evidence needed
for the coordinator to freeze the shared interfaces. It does not prove the
global existence theorem and does not change the public target or Lake setup.

The reviewed target baseline is `349ac48fa159f454cdab696d10c332cbfcc2e09e`.
The later main `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed` adds a resolved
manifest and a build-status note without changing the target. The independently
resolved manifest is byte-for-byte identical to that commit's manifest, blob
`a6c3c72629c4c9cf5736e04bae9707f7ec47f9b0`.

The paper is fixed at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, file
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The assigned source packet is
20–41; the blueprint also follows the relevant definitions and endpoint uses.

## Review order

1. `Blueprint.md` gives F01–F05, exact source locations, quantifier order,
   cross-group consumers and the first unclosed steps. `nodes.json` splits the
   proposal into smaller nodes; its statuses do not alter the root DAG.
2. `Interfaces.lean` checks arithmetic, closed-source topology, the actual
   differential pullback, its full quadratic expansion, its limit, and the
   embedding conclusion for a specified map.
3. `TensorInterfaces.lean` uses the existing symmetric-square quotient and the
   existing iterated Hom bundle. It checks intrinsic contraction naturality,
   the supplied metric as a smooth symmetric tensor, and pairing of smooth
   tangent sections with that same metric.
4. `ReuseInventory.md` separates exact source declarations, their hypotheses
   and licenses, earlier CI evidence, and this window's actual compilations.
5. `Audit.md` is the independent review. `Check.lean` prints the exact types and
   axiom dependencies of proved foundational leaves. `BuildReceipt.md` and
   `Logs/` contain the actual build and audit evidence.

## Public-interface decisions for the coordinator

Keep the current `PrescribedMetricTarget.{u}` quantifiers and exact dimension.
For the eventual proof, first choose a closed, universe-free arithmetic
threshold from the verified dimension inequalities, and then use it for every
`M : Type u` and every supplied metric. No component count, chart count,
derivative grade or metric-dependent constant may enter that threshold.

Keep `GlobalEmbedding.Paper.inducedMetric` as the common pointwise pullback.
The proposed `CovariantTwoTensorField` is a family in Mathlib's existing
continuous bilinear Hom bundle; `IsSmoothSymmetricTensor` records genuine
total-space smoothness and symmetry. It does not assert positivity for a
general residual and does not add an assumed tensor-bundle instance.

The actual symmetric quotient `GlobalEmbedding.Paper.SymmetricSquare V`
represents contravariant stresses on a tangent fiber. A covariant symmetric
form acts on it by the existing `symmetricBilinearDescend`. The new naturality
probe relates the actual functorial maps on both sides. A smooth symmetric
tensor field and a globally installed stress subbundle remain distinct
constructions; the latter still needs chart cocycles, the specified smooth
fiber metric, and compatible kernel projections.

The independent local source is `ivwumupy/JanetCartan` at
`bfbed1e1b5b191c0932f05b597406dc6e9374db1`. Its narrow module
`JanetCartan.Geometry.IsometricEmbedding.CoordinateTransfer.SmoothEmbedding`
contains the finite-dimensional bridge to Mathlib's `IsSmoothEmbedding`, and
was independently compiled against this project's pinned Mathlib. Adopting
that import requires the coordinator's Lake decision. This window has not
added the package or copied its source into the target repository. Its local
existence theorem is a comparison result, not an input producing the global
witness.

## Outstanding mathematical work

The arithmetic and rank probes assume only their explicitly displayed local
premises; in particular surjectivity of the actual normal-row map must still
be produced. The operator conjugation probe alone does not prove orthogonality
or smoothness of a family of projections. The same-map limit probe consumes
convergence of the physical derivatives and decay of the original metric
residual; it does not establish either convergence statement or global
separation.

The first remaining Foundations construction is the compatible smooth stress
bundle and its actual fiber metric/projections in general tangent charts.
`Audit.md` and `ReuseInventory.md` identify existing smooth symmetric-square
transport, local kernel graphs, positive matrix roots and frame projections
that can be used without a global tangent frame. Buffered derivative-order
norm comparisons remain a separate obligation. The rest of the paper's
existence and quantitative convergence arguments are the assigned downstream
subgraphs.

The root coordination documents still require a coordinator freeze before
phase 2. These probes do not open that gate. No automation, descendant agent,
or unverified background process is part of this package.
