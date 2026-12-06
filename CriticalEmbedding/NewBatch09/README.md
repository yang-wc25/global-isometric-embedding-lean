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

## Verified actual image reconstruction

`IN_IMAGE_PLAN.md` (Issue comment 7443856107) fixes IL1–5. Its five-source
scope in the sixth package reads every ordered unit-basis slot faithfully, forms the
actual finite row synthesis, and uses the existing Gram inverse to generate
the half coefficient of a forcing genuinely in that same operator's image.
The same generated coefficients form the literal finite normal displacement.
Its complete normalized mixed tensor equals minus the prescribed forcing
throughout the actual open normality window. Coefficient regularity is
produced from the actual rows and forcing; it is not supplied independently.

The actual InImageChecks-plus-root Lake build completed 3773 jobs in 27.31
seconds with exit zero, followed by five fresh strict Lean processes, all
zero. Sixteen explicit producer types and twenty actual axiom queries cover
sixteen producers, two zero-dimension/empty-row regressions and two reused
Gram exports. Every result reports exactly the standard three axioms. The
independent validator and the root's repeat both exit zero, matching all
five source hashes, six successful raw outputs and the two failed attempts.
`IN_IMAGE_AUDIT.md` and `Verification/IN_IMAGE_BUILD_REPORT.md` give the exact
commands, signatures, evidence and mathematical boundaries.

The successful historical driver froze all 51 then-existing B09 Lean inputs
while it ran two separate scopes. Its first IL scope passed completely; the
following CB scope failed; a separate second CB run later passed. The historical
manifest is an input-stability record, not a claim that 51 sources were newly
compiled. The released five IL sources and their default static validator
do not depend on CB. The auditor actually reproduced that validator in a
temporary minimal IL checkout with no CB file. A separate standalone IL
runner is provided for future reproduction; the archived successful runner
remains the unmodified historical combined driver.

Across the six verified packages, including the separate IL and CB scopes
in this sixth publication, there are 51 Lean sources, 172 public
definitions/theorems and 196 archived query results, including 24 queries of
reused exports (query occurrences, not necessarily distinct constants). These are package verification counts, not closed global
Theorem 1 dependencies. Off-image Euclidean projection is not identified
with the manuscript's chosen stress metric, and uniqueness for one column
family does not identify displacements built from different column spans.

## Verified coefficient budgets

`COEFFICIENT_BUDGET_PLAN.md` (7444112248) fixes CB1–4. It directly reuses the
original actual inverse-jet and adjoint estimates, produces the true entry
operator table from full-tensor row tables, and prices the same IL half
coefficient under an explicit numerical lower reserve. Its second actual
runtime batch passed Lake (3776 jobs) and four strict processes. The
independent and root validators each passed; sixteen exact axiom queries
cover eight producers, two numerical regressions and six reused exports.
All results contain exactly the standard three axioms. These four verified
sources enter the sixth release as a distinct scope with their own receipt,
audit and `Verification/COEFFICIENT_BUILD_REPORT.md`. The failed first
attempt remains archived. The formula includes the half factor once and
requires the actual numerical-class lower reserve; pointwise injectivity
alone does not replace that input.

## Verified supported normal displacement

`SUPPORTED_NORMAL_PLAN.md` (7444448294) fixes SP1–5. The canonical finite
displacement vanishes wherever its forcing vanishes, including at a singular
entry operator. Its closed support therefore lies in that of the forcing.
If that closed support lies in the open material window, actual local
regularity gives global Euclidean regularity. The same generated displacement
has the exact full normalized strain `-W` everywhere under the stated local
normality and genuine image hypotheses. A supplied position table extends
at the identical grade, width and price. No regularity or rank assumption is
imposed outside the window, where the displacement vanishes locally.

The separate SP scope in the seventh package passed Lake (3777 jobs in
9.21 seconds) and five fresh strict Lean processes. Ten explicit producer
signatures and sixteen exact standard-only axiom queries cover ten producers,
two public regressions and four reused exports. Both independent and root
validators match the frozen source and raw output hashes. The first failed
attempt and all five original source snapshots remain archived. See
`SUPPORTED_NORMAL_AUDIT.md` and `Verification/SUPPORTED_BUILD_REPORT.md`.
The closed-support buffer is essential; plain support containment does not
justify extending the local field smoothly. This scope has no CB dependency.

## Verified position, full velocity and complete self-Gram budgets

`POSITION_VELOCITY_PLAN.md` (7444734748) fixes PB1–5. Actual frame, strength,
full-tensor row and forcing tables, together with a common numerical reserve,
produce the position budget of the same generated displacement. The
coefficient table is produced by CB and is not an independent assumption.
The literal finite sum is identified with frame applied to strength applied
to that coefficient. Two existing bilinear jet estimates pay for composition
and evaluation, with position price `2^J * (2^J * KE * KA) * KC`.

A position budget `P` through grade `J+1` gives the full derivative budget
`P/delta` and the complete ordered self-Gram budget `2^J * (P/delta)^2`
through grade `J`. No cutoff derivative or cross term is dropped. Under the
same closed-support buffer, all three budgets hold with both regularity and
observation sets equal to `Set.univ`. This concerns one Euclidean material
field, not a constructed global manifold correction.

The PB scope passed Lake (3805 jobs in 19.20 seconds) and five fresh strict
Lean processes. Five explicit public theorem types and nine exact axiom
queries cover five producers and four reused declarations. Every result
contains exactly the standard three axioms. Two anonymous regressions check
the zero-dimensional grade shift and the full Gram of two equal unit
velocities, without adding public names. The first failed field-inference
attempt and all original source snapshots remain archived.
`POSITION_VELOCITY_AUDIT.md` and
`Verification/POSITION_VELOCITY_BUILD_REPORT.md` give the actual commands,
outputs, source hashes and necessary input boundaries.

Across seven packages, including the separate SP and PB scopes in the
seventh publication, there are 61 Lean sources, 189 distinct public
definitions/theorems and 221 archived axiom-query occurrences, including
32 queries of reused declarations. These are verification counts, not
closed dependencies of Theorem 1.

## Verified entry norms and the original numerical floor

`ENTRY_NORM_PLAN.md` (7445035148) fixes EN1–5 before implementation. The
eighth package contains five verified sources and six public theorems. For
the original nested bilinear operator norm and the original Euclidean norm
on all ordered entries, they prove
`norm T <= norm (bilinearEntries n T) <= sqrt(n) * norm T` and the exact
operator norm `norm (bilinearEntries n) = sqrt(n)`. The row-square identity
directly uses Mathlib's strong-dual Parseval theorem. The real inner-product
form realizes the upper constant. Dimension zero and nonsymmetric tensors
remain in scope; no Hilbert structure is added to the original form space.

Composition with this reading keeps the genuine synthesis lower floor
unchanged. In the actual coefficient consumer, the original row jet table's
zeroth term produces the entry operator's upper bound internally. The true
full-form floor supplies its lower bound, so the original half coefficient
gets the explicit sqrt(n) prices without separately assuming B, the desired
entry numerical class or a coefficient table. The geometric floor itself is
still an input, and no arbitrary stress-fiber metric is identified with the
Euclidean reading metric.

The third actual EN batch passed Lake (3780 jobs in 20.77 seconds) and five
fresh strict Lean processes. All six explicit producer signatures and ten
distinct axiom queries matched the independent scan; every query reports
exactly the standard three axioms. Three anonymous regressions check n=0,
the two ordered entries of a nonsymmetric form and the actual normal-row
synthesis class. The independent validator and root repeat both passed.
The first failed attempt lacked an explicit real-field argument. The second
returned one with an empty combined log, which does not establish its
internal cause; a later archival mkdir actually failed with ENOSPC. Before
the identical-source third attempt, only this workspace's regenerable IR
was moved to a separate temporary filesystem, with all 421 file contents
verified before and after and the original path preserved. All three full
source/runner snapshots and original process logs remain archived. See
`ENTRY_NORM_AUDIT.md` and `Verification/ENTRY_NORM_BUILD_REPORT.md`.

Across eight packages there are 66 Lean sources, 195 distinct public
definitions/theorems and 231 archived axiom-query occurrences, including
36 queries of reused declarations. These are package verification counts.

## Verified actual original-metric effect

`METRIC_EFFECT_PLAN.md` (7445325195) fixes MU1–4 before implementation.
The ninth package adds four verified sources and three public theorems.
They substitute the same canonical displacement into the original
`normalized_actual_metric_transfer` and the actual `chartHistoryTensor` of
the independently specified g. For the same F, Fbar and Werr with
`F-Fbar=mu*Werr`, the full divided residual change minus W plus the true
history cross equals minus the complete self-Gram of DN. This is an equality
of actual tensor-valued functions, with both ordered slots and mu nonzero.
The already divided residual has no second mu-squared factor.

The compensated budget is PB's full Gram price `2^J * (P/delta)^2`.
The frame consumer produces P internally from the genuine full-form floor
and the actual frame, strength, row and forcing tables through J+1, using
the explicit sqrt(n) entry prices. No coefficient, entry-class or output
error table is added as a premise. This concerns the actual Euclidean
material domain with exactly criticalDim n ambient coordinates; it does
not construct the global manifold update.

The fourth actual MU batch passed Lake (3926 jobs in 11.13 seconds) and
four fresh strict Lean processes. Three complete producer types and six
distinct axiom queries were independently matched to the original logs;
every query reports exactly the standard three axioms. An anonymous test
uses realized critical-dimensional velocities with nonzero history and
mu=2, detecting both a missing history term and an extra normalization
factor. All four source and runner snapshots from the first three failed
attempts remain archived. The third completed Lake and all producers, but
its strict regression rejected three unused simp arguments; only those
arguments changed before the fourth whole gate passed. The independent
validator and its root repeat passed. See `METRIC_EFFECT_AUDIT.md` and
`Verification/METRIC_EFFECT_BUILD_REPORT.md` for commands and full evidence.

Across nine packages there are 70 Lean sources, 198 distinct public
definitions/theorems and 237 archived axiom-query occurrences, including
39 queries of reused declarations. These are package verification counts.

## Verified full history cross and uncompensated metric change

`HISTORY_CROSS_PLAN.md` (7445550190) fixes HC1–4 before implementation.
The tenth package adds four verified sources and three public theorems.
The full operator budget pays the real history velocity only on
the closed support of the forcing. Support of the same displacement and
all derivative-support inclusions extend the actual mixed tensor's paid
table to the whole material domain. The two consumers retain both orders
of the historical cross and estimate the uncompensated original-residual
change by `2^J * ((P/delta)^2 + 2*H*(P/delta))`. The frame consumer produces
P internally. Actual production of H from the same chart smoothing is a
further edge. The independent positive g, F, Fbar, Werr, signed nonzero mu
and canonical displacement remain the exact same objects throughout.
No global numerical history bound, zeroth-order-only substitute or extra
mu-squared factor is assumed.

The second actual HC batch passed Lake (3928 jobs in 63.50 seconds) and
four fresh strict processes in 21.73, 27.09, 22.37 and 20.39 seconds.
Three complete producer types and six exact axiom reports, including
three reused operations, were matched to the raw output; every report
contains exactly the standard three axioms. Two anonymous checks cover
empty forcing support and the two full ordered cross terms of collinear
actual velocities. The first batch's HC2 term-layout/parser failure,
four original source snapshots, runner and output remain archived. Only
the application layout in that proof changed before the successful batch.
The independent validator and root repeat passed. See
`HISTORY_CROSS_AUDIT.md` and `Verification/HISTORY_CROSS_BUILD_REPORT.md`.

Across ten packages there are 74 Lean sources, 201 distinct public
definitions/theorems and 243 archived axiom-query occurrences, including
42 queries of reused declarations. These are package verification counts.

## Verified history budget from the same actual chart smoothing

The eleventh verified package contains SM1–4, registered in 7445956535
before its four production paths were created. The original chart smoothing,
moment estimate, finite-order cost and width inequality now produce
the history price
`uniformMomentCost m L CP CT 0 BW * u^2 * h^(epsilon*(m+2))`.
The derivative observations are only over Q inside an actual observing chart,
with J≤m and delta/u≤h^epsilon. The same reference, nonzero signed mu and
literal smoothing appear in the two real endpoint germs. The velocity table
therefore belongs to the same native history field consumed by the full
uncompensated metric update. No separately supplied numerical history table
is required by the final producer.

The second actual batch passed Lake (3994 jobs in 32.98 seconds) and four
fresh strict source processes in 6.59, 3.30, 9.42 and 6.12 seconds. Four complete
public types and eight exact axiom reports, including four reused exports,
were matched to raw output; each report contains only the three standard
Lean axioms. The runner froze 105 actual project imports and three controls
before and after every command. The independent validator and root repeat
both passed. The first real parser failure, all four original sources and
the original runner/log remain archived. Only the final consumer's binder
identifiers changed from pi/hpi to part/hpart; its mathematical signature
is alpha-identical, while named-argument callers must use the new names.
See `SMOOTHING_HISTORY_AUDIT.md` and
`Verification/SMOOTHING_HISTORY_BUILD_REPORT.md`.

Across eleven packages there are 78 Lean sources, 205 distinct public
definitions/theorems and 251 archived axiom-query occurrences, including
46 queries of reused declarations. These are package verification counts.

## Verified common-cutoff construction

The twelfth verified package contains CF1–5, registered as 7446351147
before the five production files were created. Mathlib's existing smooth
zero/one neighborhood theorem chooses one cutoff and open unit plateau
from fixed a and closed Q inside its target. The same original cutoff
operator constructs the actual current/comparison/history fields, their
global physical difference and both true endpoint germs. The actual
canonical smoothing is smooth, and its original history price transfers
on Q without a derivative price for the outer cutoff. This data construction
allows mu=0. The comparison-germ theorem also allows arbitrary amplitude:
the same columns and forcing, with comparison germs only on ordinary
nonzero forcing support, give exactly the same entire coefficient and
normal-displacement functions.

The first actual batch passed Lake (3948 jobs in 24.91 seconds), then all
five fresh strict source processes (2.94, 3.43, 4.03, 5.67 and 3.54 seconds).
All five sources and the runner were archived before the first command;
65 actual project imports and three controls remained hash-identical at
every process boundary. Four complete source heads match the registered
heads, and all eight actual axiom queries report exactly the standard three.
Two anonymous consumers check a Gaussian's pointwise unit value without
a neighborhood plateau, and zero forcing with unrelated comparisons.
The independent validator and root repeat passed. No CF attempt failed.
See `CUTOFF_HISTORY_AUDIT.md` and
`Verification/CUTOFF_HISTORY_BUILD_REPORT.md`.

The cutoff need not be compactly supported; Q may be empty or unbounded.
Geometric assumptions remain on the original open window intersected with
the true plateau, since the transition region can destroy immersion.
A noncompact coordinate support also does not automatically produce a
smooth physical zero extension across a chart boundary.

Across twelve packages there are 83 Lean sources, 209 distinct public
definitions/theorems and 259 archived axiom-query occurrences, including
50 queries of reused declarations. These are package verification counts.

## Verified realization of the original metric

The thirteenth verified package contains MC1–5. The actual chart pullback
of the independently given original manifold metric is mixed with the
standard real inner product using the fixed geometric [0,1] cutoff.
This literal full bilinear form is globally smooth, symmetric and positive
on nonzero vectors. At each point the original singleton quadratic bound
gives the strict unit-sublevel boundedness needed to construct a genuine
material-domain ContMDiffRiemannianMetric. The complete identity-chart
readout recovers the same form; no positive global metric infimum is assumed.

Each actual physical endpoint and its material representative then have
the same complete normalized residual as a true germ on the unit plateau,
including the original metric term. Applying this twice transports the
same physical update's weighted residual-change budget with the same
forcing, order, width, set and price. The actual physical increment and
its representative germ remain inputs to this transport theorem.

The fifth finite batch passed Lake (3232 jobs in 16.25 seconds), followed
by five fresh strict processes in 9.34, 6.11, 7.57, 5.81 and 3.52 seconds.
All five attempts preserve five pre-command source snapshots and the
same runner; ten actual processes are recorded. Each attempt checks its
complete 30-file project import closure and three controls at every
process boundary. Four deep-printed complete types, four anonymous
consumers and nine native axiom queries passed; each query reports only
the standard three axioms. Independent and root validators passed.

The original signature's sesquilinear standard-inner-product expression
failed to elaborate as a real bilinear sum. The registered repair uses
the already published nativeRealInner with the same two actual real
inner-product evaluations. This is explicitly a changed Lean expression,
with its exact semantic equality independently checked. Later failures
concerned standard typeclass selection, composition expansion, an unused
namespace in an open command and scalar simplification in an anonymous
consumer. All failed sources and raw output are retained. See
`MATERIAL_METRIC_TYPE_REPAIR.md`, `MATERIAL_METRIC_AUDIT.md` and
`Verification/MATERIAL_METRIC_BUILD_REPORT.md`.

Across thirteen packages there are 88 Lean sources, 213 distinct public
definitions/theorems and 268 successful consumer axiom-query occurrences,
including 55 queries of reused declarations. These are package verification
counts, not a claim that the main theorem has been proved.

## Verified source-buffered physical lift

`PHYSICAL_LIFT_PLAN.md` (7446886625) fixes four complete heads and five
paths before implementation. The literal chart-source indicator supplies
an actual physical increment. Exact support and target germs, followed
by a true support-closure buffer in the original manifold, yield global
smoothness. A compact coordinate window in the target and a Hausdorff
physical space suffice to construct that buffer. The final consumer
removes the separately supplied physical increment and its germ from MC4,
using this same indicator, original metric, forcing and numerical budget.
The thirteenth package carried the graph and registration evidence. The
fourteenth package carries the five successful sources and the complete
two-attempt runtime record. The closure condition is a sufficient condition
on the chosen window Q; Q can be noncompact, and a smaller supported field
can extend even if that larger window fails the condition. PL2 uses only
smoothness of N on the true chart target, with no global IsManifold or
Hausdorff assumption on M. PL4 retains the actual incoming physical map,
its material germ and the material full-tensor numerical budget.

The first Lake process exited 1 after 20.74 seconds, after all four
producers built. Only an anonymous interval-membership proof failed;
replacing le_rfl with Set.self_mem_Ici fixed that same obligation. Both
attempts archived all five exact sources and the runner before starting.
The second Lake built 3,230 jobs in 12.58 seconds. Five fresh strict Lean
processes passed in 4.64, 3.21, 1.53, 6.51 and 2.50 seconds. Both Lake
logs retain six module-format notices; the separate strict processes
emitted no warnings. All seven actual process records preserve the
30 recursive project inputs and three controls.

Four full public types, two anonymous boundary/empty-set consumers and
eight native axiom queries passed. Every reported closure contains only
propext, Classical.choice and Quot.sound. The independent and root
validators checked the real logs, pre-command snapshots and unchanged
registered types. See `PHYSICAL_LIFT_AUDIT.md` and
`Verification/PHYSICAL_LIFT_BUILD_REPORT.md`.

Across fourteen verified packages there are 93 Lean sources, 217 distinct
public definitions/theorems and 276 successful consumer axiom-query
occurrences, including 59 queries of reused declarations. These counts
do not assert completion of the main theorem.

## Verified physical tensor and residual locality

`PHYSICAL_TENSOR_PLAN.md` (7447131962) fixes five full theorem heads and
five absent production paths. The first two construct the genuine
covariant forcing section, its exact nonzero fiber carrier, whole
two-slot chart reading and global bundle smoothness from a physical
closure buffer. The remaining three preserve the actual original
residual under a physical-map germ, transport it through any genuine
observing chart target, and prove all-order full-tensor jet equality
outside the actual physical increment's topological support. The
dependent section uses its fiberwise nonzero set, not ordinary tsupport
of the total-space map. The fourteenth package carried only this plan,
phase-one record and registration. The fifteenth verified package adds
the five successful sources and all three runtime attempts.

The first Lake exited 1 in 30.18 seconds because the local notation text
IM.prod was parsed as a qualified identifier. The two occurrences now
use (IM).prod, including one public-head occurrence. The original plan
is preserved and the exact intended product model is unchanged; this is
not described as token-identical. Three deprecated proof names were also
replaced by their existing nondeprecated names. The second Lake exited 1
in 28.85 seconds at an anonymous skew-form consumer's unspecified scalar
type; its projection family now explicitly uses real continuous linear
maps. Two redundant simplification steps were repaired without disabling
linters. All original failing sources and logs remain available.

The third Lake built 3,229 jobs in 22.12 seconds. Five fresh strict processes
passed in 13.35, 9.97, 4.72, 4.25 and 3.05 seconds with no warnings. The
coordinator's helper archived fifteen source copies and three runners
before the respective attempts; every one of eight actual process records
preserved its 29 project inputs and three controls. Independent and root
validators checked all native outputs, five complete public types and two
anonymous regressions. Every one of ten query closures contains exactly
propext, Classical.choice and Quot.sound. The alternating form regression
has zero diagonal but nonzero ordered off-diagonal entries. The second
example distinguishes a zero increment value from a zero physical germ.
See `PHYSICAL_TENSOR_SYNTAX_REPAIR.md`, `PHYSICAL_TENSOR_AUDIT.md` and
`Verification/PHYSICAL_TENSOR_BUILD_REPORT.md`.

Across fifteen verified packages there are 98 Lean sources, 222 distinct
public definitions/theorems and 286 successful consumer axiom-query
occurrences, including 64 queries of reused declarations. These package
counts do not assert a proof of Theorem 1.

## Verified complete physical correction budget

`PHYSICAL_CORRECTION_PLAN.md` (7447354075) fixes five complete theorem heads
and five absent source paths. PC1 reads the actual global normalized
covariant error and transports any physical tensor's zero germ. PC2 uses
the actual increment and forcing supports to extend a local price to the
whole installation target. PC3 restores the actual raw error with price
μ²L, treating zero scale through the actual unchanged endpoint. PC4 joins
these to the same constructed increment and genuine forcing section,
proves both real error-carrier closures remain inside the physical buffer,
and retains every error jet as zero outside it in any observing chart.
The same L is asserted only in the installation chart. The residual
forcing has positive sign +μ²T because the residual is g minus Gram.
The fifteenth package contained only the plan, phase-one and registration.
The sixteenth package supplies all five verified sources and all three
actual runtime attempts. The five complete heads stayed token-identical
to the original plan. Two first-round proof failures and four second-round
proof failures are retained with their exact source snapshots; only those
proof terms were repaired. Third Lake built 3,238 jobs in 42.01 seconds,
then five fresh strict processes passed in 15.39, 14.92, 17.82, 11.09 and
2.84 seconds with no warnings. Each Lake log preserves four notices from
previous PL modules. Fifteen sources and three runners were archived
before commands; all eight actual processes preserved their 38 project
inputs and three controls. Five complete native types, ten standard-only
axiom queries and two independent scale/coordinate regressions passed.
Independent and root validators verified all receipts and unchanged heads.
See `PHYSICAL_CORRECTION_AUDIT.md` and
`Verification/PHYSICAL_CORRECTION_BUILD_REPORT.md`.

Across sixteen verified packages there are 103 Lean sources, 227 distinct
public definitions/theorems and 296 successful consumer axiom-query
occurrences, including 69 queries of reused declarations. These counts
are local verified work, not a proof of Theorem 1.

## Verified smooth and symmetric physical errors

`SMOOTH_PHYSICAL_ERROR_PLAN.md` (7447636146) fixes three complete heads
and four absent production paths. Existing actual height-Gram smoothness
and bundle section algebra give smoothness of the same normalized and
raw errors. True-target W symmetry gives the literal forcing and both
physical errors symmetry. The already proved full canonical normal
strain identity supplies that W symmetry under its existing conditions,
including zero scale. An independent consumer joins the two actual
outputs in the existing smooth symmetric tensor interface. No generic
algebra wrapper or new tensor definition is added. The sixteenth package
contained only the plan, phase-one and registration. The seventeenth
contains four verified sources and both actual attempts. The first Lake
failed in 118.06 seconds at two proof annotations that resolved IsSymm
to a different existing namespace. Two explicit BilinForm annotations
and one consumer's explicit two-slot evidence fixed this without changing
any public head. The consumer had not run in the failed first batch.
Second Lake3895/78.07s and four fresh strict processes at 39.56, 21.08,
37.89 and 47.36 seconds all passed. Both Lake logs preserve eleven notices
from older modules; four strict logs have no warnings. Eight sources and
two runners were archived before the six actual processes; all boundaries
preserved 53 project inputs and three controls. Three complete heads,
eight standard-only native axiom queries and three independent consumers
passed. Independent and root validators checked all runtime and source
records. See `SMOOTH_PHYSICAL_ERROR_AUDIT.md` and
`Verification/SMOOTH_PHYSICAL_ERROR_BUILD_REPORT.md`.

Across seventeen verified packages there are 107 Lean sources, 230 distinct
public definitions/theorems and 304 successful consumer axiom-query
occurrences, including 74 queries of reused declarations. The main theorem
is still open.

`PHYSICAL_CORRECTION_SIGN_REVIEW.md` records the exact signed connection
to the existing comparisonResidual and actual full-tensor contraction
receiver. The PC compensated-error target is positive in the residual
change, so its target tensor must match the negative incoming smoothed
deficit to produce contraction. A closed-torus, one-row canonical example
has quadratic compensated error while its plateau residual increases.
This invalidates only that shortcut; the manuscript explicitly demands
the separate correctly signed comparison estimate and its stronger rate.
The review is mathematical documentation, not a new Lean counterexample
or a claimed flaw in Theorem 1.

## Verified physical observation prices

`PHYSICAL_OBSERVATION_PLAN.md` (7447789408) fixes two full public heads
and three absent production paths. TO1 fixes genuine maximal charts and
a compact overlap before choosing a full two-slot price for all future
sections and positive widths at most one. It reuses the original tensor
transition and existing composition/Leibniz/cost lemmas. TO2 prices a
whole compact observation set by intersecting with the same physical
closed support buffer, then using the already proved zero germs outside.
The same geometric constant applies to the actual Err and Raw. The
seventeenth package carried only the plan, phase-one and registration.
The eighteenth supplies three verified sources and all four attempt
archives. Both public heads stayed unchanged. The first Lake failed
after both producers built, at the nonlinear consumer's derivative
proof. The second Lake passed; both producer strict processes passed,
but the consumer's strict process rejected an unnecessary tactic
combinator. Its only subsequent source change was the diagnosed single
line. A third attempt stopped at a Python exact-byte guard before the
shared lock or any Lean command: the guard expected an extra space
before the replacement semicolon. That failure, all source snapshots
and the attempted runner are retained separately from compiler records.

Fourth Lake completed 3,847 jobs in 78.19 seconds and the revised fresh
strict consumer passed in 65.53 seconds. The two producer strict gates
are the successful second-attempt processes at 60.01 and 63.23 seconds,
explicitly reused after checking their actual source/import/control
hashes; they are not attributed to the fourth attempt. There are seven
real compiler processes in total, twelve pre-command source copies and
four runner copies. Every compiler boundary preserves the 43 project
inputs and three controls. All accepted strict logs have no warnings;
the final Lake preserves 115 notices from external dependencies. Two
complete types, six standard-only native axiom queries and two anonymous
consumers passed. One consumer applies the same selected constant to
both actual physical errors. The other calculates the two-slot pullback
under z+z^3, including its nonzero first derivative, to test the width
restriction. Independent and root validators passed. See
`PHYSICAL_OBSERVATION_AUDIT.md` and
`Verification/PHYSICAL_OBSERVATION_BUILD_REPORT.md`.

Across eighteen verified packages there are 110 Lean sources, 232 distinct
public definitions/theorems and 310 successful consumer axiom-query
occurrences, including 78 queries of reused declarations. These counts
do not assert completion of Theorem 1.

## Verified finite physical changes

`FINITE_PHYSICAL_CHANGE_PLAN.md` (7448018638) fixes one complete public
head and two absent production paths before implementation. It expands
the actual residual change of F plus a finite batch about the same F as
the sum of the individual changes minus every pair's complete original
metricCrossTerm, each pair j<i counted once with scale mu^2. Existing
actual-update, cross-difference and rescaling identities supply the
proof; no disjointness, orthogonality or nonzero-scale premise is added.
The independent consumer checks real equal/opposite increments and
zero-scale/empty-prefix behavior. The eighteenth package included only
this plan, phase-one and registration. The nineteenth supplies both
verified sources and the complete three-attempt runtime record.

First Lake failed in 15.09 seconds at four producer proof sites. Reading
the existing tensor identities on two arbitrary tangent vectors allowed
real arithmetic to perform the required cancellations. A corresponding
zero-section proof in the consumer was changed preventively; that
consumer had not run in the first attempt. Second Lake built the producer
but warned about two unused private IsManifold instances. It then failed
at the independent line example's model-to-tangent rewrite. The final
producer omits only those two private unused instances, and the example
evaluates mfderiv_id on the real tangent vector before applying the
original model cast. The public theorem head stayed unchanged.

Third Lake completed 2,668 jobs in 20.18 seconds. Two fresh strict Lean
processes passed in 9.88 and 7.94 seconds with no warnings. The five
actual compiler processes, six pre-command source copies and three
runner copies are retained, with five project inputs and three controls
unchanged at every boundary. The full public type and four native axiom
queries all passed with exactly the standard three axioms. Three
anonymous consumers include actual repeated and opposite increments
with nonzero mixed corrections. Independent and root validators passed.
See `FINITE_PHYSICAL_CHANGE_AUDIT.md` and
`Verification/FINITE_PHYSICAL_CHANGE_BUILD_REPORT.md`.

Across nineteen verified packages there are 112 Lean sources, 233 distinct
public definitions/theorems and 314 successful consumer axiom-query
occurrences, including 81 queries of reused declarations. The exact
finite identity does not by itself bound the mixed terms or establish
the main theorem.

## Registered finite physical budgets

`FINITE_PHYSICAL_BUDGET_PLAN.md` (7448326282) fixes one complete head and
two absent production paths before implementation. FL1 will use the
same actual finite update and forcing, the original full cross readout,
existing orderedGram bounds and existing finite weighted sum estimates.
Given individual error prices L_i and actual coordinate velocity prices
V_i, its total price retains every pair as
sum_i L_i + mu^2 sum_{j<i} 2^J(2 V_j V_i). The observation set B only
needs to lie in the true target. Taking B to be a singleton permits
point-dependent prices while retaining each single error's stated
regularity on the whole target. FL2 checks the full public type and
independent real boundary consumers. The nineteenth package carries
only this plan, phase-one and registration; FL production and runtime
are excluded. Actual spatial-decay, local-count and Q04 cancellation
estimates remain with their existing owners.

Actual geometric image membership, common positive reserves and frame/shape
tables remain upstream inputs. Simultaneous global localization and means, Q04 joint
estimates, same-map residual-to-zero, retained embedding separation and
Theorem 1 remain open. Publication is not a stopping condition.
