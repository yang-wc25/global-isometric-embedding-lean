# New batch B09: the full Gram series of the same physical increments

Claim: Issue #1, comment 7440966497. This is the new B09 window, not the
original Convergence owner. Its sole write namespace is `CriticalEmbedding/NewBatch09/`.
Baseline: `a862fc21c96dc7041e485a5c4f620df6d0a19391`.
Source: `60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`,
TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 3662–3686.

## Local dependency graph and signatures (before implementation)

The common project graph is not frozen. This local graph only organizes
independently checkable statements; it changes no public assumption or entry point.

| Node | Exact input | Output | Consumer |
|---|---|---|---|
| B09.GS1 | A continuous bilinear map B and two sequences a,b with summable norms | Absolute summability on the product index; the sum equals B applied to the two vector sums | GS2, GS3 |
| B09.GS2 | Actual continuous linear derivative operators, an initial derivative, and the same finite prefix | Full ordered Gram identity, with both mixed terms; quantitative omitted-pair and prefix tails | GS3, explicit physical consumers |
| B09.GS3a | Existing fixed-chart derivative bounds for the same increments, including the finite early prefix | A summable majorant for every fixed order of the ordered Gram pairs, using the existing binomial Leibniz estimate | GS3b |
| B09.GS3b | GS3a and the original chartwise smooth series theorem | Convergence of each complete Gram series on that chart, and identification with the Gram of the same physical map | L04/L05 and original Endpoint owner |
| B09.GS4 | All actual declarations and their transitive imports | Independent compilation, full signatures, standard-axiom-only checks, and precise remaining obligations | Review |

## Division of work

* `BilinearSeries.lean`, `GramOperators.lean`, `SymmetricGramSeries.lean`:
  proof agent; abstract summation, actual operator Gram identities, and the
  same prescribed coordinate tensor's residual tail.
* `ChartGramSeries.lean`, `PhysicalGramSeries.lean`,
  `FullPhysicalGramSeries.lean`, `NativePhysicalGramSeries.lean`:
  reuse/bridge agent; consume the existing actual chart estimates and series
  declarations, including the exact native-to-physical scale factors.
* `IndependentChecks.lean`, `AUDIT.md`: independent reviewer.
* `RectangularLimits.lean`, `TensorGramSeries.lean`, local graph, build runner,
  receipts, and integration in this namespace: coordinator.
  Additional ownership is recorded in `DEPENDENCY_GRAPH.md` before implementation.

## Reuse and limits

Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and
globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` are already pinned
by the unchanged lakefile and manifest. Existing
`Convergence.Smoothing.gramPair_jet_le`, `Endpoint.actualIterate_eq_partialSum`,
`Endpoint.chartControl_of_finiteBlocks`, and the pinned actual smooth-series
theorems are reuse candidates whose precise imports and signatures are checked
before use. JanetCartan and sphere-eversion remain subject to the repository's
existing license, signature, and build audit; neither is substituted for the
global prescribed-metric construction.

The full double-series check is the supplemental argument in TeX 3678–3686.
It does not produce the missing Q04 joint correction, install the independent
prescribed metric, or prove the full Theorem 1. No theorem may assume its own
conclusion through a field, typeclass, axiom, or unverified external fact.
All ordered cross-stage pairs are retained. No orthogonality hypothesis is added.

## First verified package

All ten Lean source files listed above, including `IndependentChecks.lean`,
have passed actual Lean 4.35.0 compilation with `-j 1 -DwarningAsError=true`.
The independent entry point has exactly 58 `#print axioms` requests, all present
in the complete output and all using only `propext`, `Classical.choice`, and
`Quot.sound`. The complete source hashes, invocation, output hash and name count
are in `Logs/b09-independent-full.json`; the complete output is alongside it.
The default `lake build` also exited zero, reporting 2608 jobs. Its unchanged
root imports only the target proposition. That build is not a proof of Theorem 1.
The explicit command `lake build CriticalEmbedding.NewBatch09.IndependentChecks
CriticalEmbedding` also exited zero, reporting 3045 jobs. Its exact command,
time and output hash are in `Logs/explicit-lake-first.json`; the full output is
in the adjacent log. `Verification/validate_sources.py` independently matches
all 58 public declarations to all 58 axiom-query results and finds no proof
placeholder or custom axiom token in these ten sources.

The package proves full bilinear-tensor convergence in every derivative order
on a chosen chart buffer, for arbitrary finite subsets and actual square
prefixes. It accounts for both reference rows and all ordered increment pairs,
and identifies the limit with the derivative Gram of the same physical sum.
The actual stage with `l` increments uses the augmented square of side `l+1`.
The symmetric paper convention gives the same total sum after justified
reindexing. A separate quantitative order-zero tail compares the residuals of
the same independently specified coordinate tensor.

This is a local chartwise convergence result. No global finite-atlas norm,
actual Q04 correction, independently prescribed metric equality, retained
embedding separation, or complete Theorem 1 is inferred merely from it.
`AUDIT.md` records the precise open obligations and examples that expose
insufficient endpoint assumptions without contradicting the manuscript.

## Continuing work

Issue #1 comment 7441366443 renews the same claim and registers three finer
GS3 nodes: the actual manifold residual in a true maximal chart, a buffer with
compact closure inside the chart target, and an explicit every-order tensor
tail bound with the reference included in the prices. These do not change the
public entry point or another owner's path. Publication of this package is
not a stopping condition.

New branches, force pushes, scheduled reports, wake-ups, and descendant agents
are forbidden. The same three direct Astra Ultra agents continue. Subsequent
heavy compiler commands voluntarily use the common
`/workspace/shared/critical-lean-build.lock` without interrupting another window.

## Verified quantitative tails and a fixed finite observing atlas

The ten additional sources in the second package are OriginalMetricGramTail,
TargetRestrictedGram, TensorGramTails, PhysicalTensorJetTails,
OriginalMetricJetTails, ContinuationChecks, FiniteAtlasJetLimit,
CompactObservationAtlas, CompactMetricJetLimit and AtlasLimitChecks. Each has
passed a real strict Lean process. The two independent entry points report
23 and 18 exact axiom results, including four reused norm exports. Across both
packages, `Verification/validate_continuation.py` matches all 95 public
definitions/theorems in 20 sources to their actual archived kernel queries,
with no missing result, changed source, proof placeholder or custom axiom.
The union of the 99 query results is exactly the standard three axioms.

The quantitative tail uses the augmented sequence with the physical reference
as term zero. Its two omitted strips contain every ordered pairing and both
reference interactions. It bounds the full bilinear tensor's actual jets in
every order, uniformly on one open buffer whose compact closure is inside the
true chart target. The same independent original metric cancels as a function
on that buffer before taking the jets of the residual difference.

On compact M the buffers give a genuine source-side open cover, from which one
finite observing atlas is selected for every derivative order and prefix.
`finiteBlocks_originalResidual_finiteAtlasCjNorm_tendsto` proves convergence
of the difference between the actual limit residual and actual finite-prefix
residual in the pinned export's literal `finiteAtlasCjNorm`, including order
zero. It permits the empty manifold and empty atlas. The atlas is selected
after the given physical sequence; a different prescribed atlas needs its own
transition estimates. This does not assert that either residual is zero.

`CONTINUATION_AUDIT.md` and `ATLAS_AUDIT.md` state the exact mathematical
boundaries. `Verification/CONTINUATION_BUILD_REPORT.md` records the actual
commands and failures. The actual explicit three-check-entry Lake build exited
zero with 3861 jobs in 144.10 seconds; the actual default build exited zero
with 2608 jobs in 1.86 seconds. `Logs/continuation-lake-first/receipts.json`
records both, and `Logs/continuation-lake-audit.json` independently matches the
20 source hashes and all 99 actual Lake axiom results. The complete Lake logs
retain their module-system migration warnings; no warning-free Lake claim is
made. The separate strict source checks above also passed.

## Verified finite-material transfer

Issue #1 comment 7442410227 and `TRANSFER_PLAN.md` register the separate TR1–4
edge under `Transfer/`: convert the same outgoing tensor from a fixed finite
material-chart family to the fixed observer at each point, pay both transition
slots, and consume the existing block-entry and endpoint interfaces. The
original Q04 producers and Endpoint normalization remain with their owners.
The reported ActualLowGradeStep source is not yet a published import.
The continuation is independently verified as the five-source third package,
with TR5 registered in comment 7442648388.


The transfer package has seven public producer declarations and three
independent regression theorems. On the same fixed finite material family,
it pays both transition slots by a finite sum of squared transition norms.
It permits the chosen material chart to vary with the point and operation.
The block consumer spends the budget of the update's actual block, then
reuses the existing outgoing-state normalization. A separate normalized-table
consumer directly transports the actual divided residual in the same original
metric, avoiding any claim that a bounded divided residual implies a stronger
unscaled power estimate.

The explicit Lake build of both check modules and the unchanged root exited
zero with 3874 jobs. Each of the five sources then passed a fresh strict Lean
process. Fourteen exact axiom queries cover the ten new public declarations
and four reused exports; every result contains only the standard three
axioms. Complete successful and failed outputs, source hashes and independent
review are retained in `TRANSFER_AUDIT.md`, `Logs/transfer-audit.json`, and
`Verification/TRANSFER_BUILD_REPORT.md`. Across the three verified packages
there are 25 sources and 105 public definitions/theorems, covered by 113
archived axiom-query results including eight reused exports. This count is
not a count of proved components of the main theorem.

## Verified genuine normal-strain consumers

`NORMAL_PLAN.md` (Issue comment 7442760146), `PROJECTED_NORMAL_PLAN.md`
(7443026730), and `LOCAL_NORMAL_PLAN.md` (7443228935) fix the twelve-source
fourth package. It has 22 public producer declarations and six independent
regressions. Normality throughout an open set transfers one derivative from
the complete mixed Gram tensor to the actual comparison map. The projected
version prices the actual `Installation.nativeSecondFormArray`, and the local
immersion bridge proves its finite-order regularity from the actual derivative
being injective on that open set. No uniform singular-value bound is inferred
from injectivity.

The initial-data consumers reuse the existing radius for one fixed smooth
immersion and finite compact material menu. They select the radius before
the later normal field, derivative order and weight. The weighted conclusion
requires a positive weight at most one, because the initial shape producer
paid unweighted derivatives. Its conclusion is at the true compact observation
points; it is not a bound on the entire normality neighborhood. Empty material
menus and centers outside the chart target are allowed under the stated
observation and domain conditions.

The actual explicit Lake build of `Normal.Checks`, `Normal.ProjectedChecks`,
`Normal.LocalChecks` and the unchanged root exited zero with 3879 jobs in
22.89 seconds. All twelve sources then passed fresh Lean processes with
`-j 1 -DwarningAsError=true`. The 34 exact axiom queries, checked against both
the Lake source locations and fresh strict outputs, cover all 28 public
declarations and six reused exports. Every result reports only `propext`,
`Classical.choice`, and `Quot.sound`. Source hashes and all thirteen successful
process outputs match their frozen receipt. The independent validator also
checks the complete public declaration coverage and finds no proof placeholder
or custom axiom in these sources.

`NORMAL_AUDIT.md`, `PROJECTED_NORMAL_AUDIT.md`, `LOCAL_NORMAL_AUDIT.md`, and
`Verification/NORMAL_BUILD_REPORT.md` retain the exact contracts, actual
successful commands, and earlier failed attempts. The compiler base was
`83cdb6fdf70f87f272cbbf69e3e2d4e1eeca03a5`; the subsequent exact synchronization
to `f4314ecd4a9bc2d461dcf3fb2d6040f71d27ec9a` changed no existing Lean file,
root entry, Lake configuration or package pin. Across the four verified
packages there are 37 Lean sources and 133 public definitions/theorems,
covered by 147 archived axiom-query results including 14 queries of reused
exports. These figures do not count proved components of Theorem 1.

## Verified finite normalized shape rows

`FRAME_NORMAL_PLAN.md` (Issue comment 7443494826) fixes the five-source fifth
package, FR1–4. The actual absolute normalized row is the original divided
donor row with zero model, as a complete two-slot operator. A strengthened
column gives the coordinate of strength.adjoint applied to frame.adjoint
of the actual projected Hessian, divided by mu. The explicit self-adjoint
corollary is required to replace strength.adjoint by strength.

The actual displacement is the literal finite sum of coefficient times
normal column. Its complete normalized mixed tensor equals minus twice the
same coefficient-weighted rows. The ordinary and weighted jet estimates
retain every binomial product. Two genuine WeightedJetBound tables produce
a whole-open-window grade-J budget `2^(J+1) * sum_i C_i * R_i`. Both factors
are already weighted, so this result permits every positive delta. No second
mu inverse is charged after the normalized row has included it.

The actual FrameChecks-plus-root Lake build completed 3770 jobs in 7.32
seconds with exit zero. Every one of the five sources then passed a fresh
strict Lean process. Thirteen exact axiom queries cover ten public producer
declarations, one empty-family regression and two reused exports. All source
and raw-log hashes match the frozen receipt, and all query results contain
only the standard three axioms. `FRAME_NORMAL_AUDIT.md` and
`Verification/FRAME_BUILD_REPORT.md` record the independent verification and
the complete failed first attempt. Across the five verified packages there
are 42 Lean sources, 144 public definitions/theorems and 160 archived query
results, including 16 queries of reused exports. These are package counts,
not a count of closed dependencies of Theorem 1.

## Registered image-reconstruction continuation

`IN_IMAGE_PLAN.md` (Issue comment 7443856107) fixes IL1–5. It reads every
ordered unit-basis slot faithfully, uses the existing actual Gram inverse
to generate coefficients for a forcing genuinely in the actual row image,
and uses those same coefficients in a finite normal displacement. Its five
candidates and separate incomplete build evidence are excluded from the
verified fifth package. An off-image Euclidean projection is not identified
with the manuscript's chosen stress-metric projection. Image membership,
actual singular-value reserves and uniform inverse budgets remain explicit
geometric responsibilities. Actual Q04 joint estimates, same-map
residual-to-zero, retained embedding separation and Theorem 1 remain open.
Publication is not a stopping condition.
