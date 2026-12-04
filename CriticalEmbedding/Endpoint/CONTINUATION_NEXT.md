# Endpoint continuation: actual history, fixed chart residuals, and prior prices

This extends the verified Endpoint checkpoint `3499352791667c1fe3aef900ef5942da694365e3`.
It does not replace the first-phase inventory. The fixed paper remains commit
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`, with the endpoint at lines
3719–3723 and all global dependencies retained. Only the Endpoint directory is
changed. No public import, Lake configuration or common DAG is changed.

## The actual sequence reaches the existing terminal theorem

`CriticalEmbedding.Endpoint.exists_scheduled_physical_history` in
`ScheduledSeries.lean` consumes the actual finite-exit
construction from Convergence at `b35920652df7a16868f84d9b1f358a2be19795d9`.
Its returned state and entrance indices are used directly:

```text
F j = position (state j)
U j = move (stageIndex entry j) (state j) (state (j+1))
B r = Ico (entry r) (entry (r+1))
t j = C (stageIndex entry j) * h j ^ (1/3)
```

The block partition is unique and exhaustive. The entrance quota bounds every
actual finite block of this same scalar control. The physical endpoint uses
these same `F`, `U`, intervals and power recurrence. It does not independently
choose a convergence sequence or restart the amplitude at a grade change.
Its conclusion names `F 0 + tsum U` in exactly `E (criticalDim n)`.

`CriticalEmbedding.Endpoint.scheduled_embedding_of_chart_residuals_and_budgets`
in `ScheduledNativeSeries.lean` joins this exact scheduler output to the fixed
material-chart residual bridge and the previously priced ambient cost fields.
It derives the finite height discrepancies from the actual derivatives and
values, then passes them to the same-map terminal theorem. There is no separate
height-injectivity premise for the limit and no return to an arbitrary tangent
basis interface. The explicit auxiliary metric controls both the derivative
norm and intrinsic distance; the original independent `g` controls the final
exact metric equation.

The scheduler still needs `advance`, `forced` and `next` for the actual
cost-certified transition relation. In particular `forced` quantifies all
continuations of that relation from the attained start. Existence of one
arbitrary successor is not a proof that all admissible successors satisfy the
estimated finite-exit bound. The simultaneous finite-correction producer remains
an upstream mathematical obligation.

`HistorySplice` identifies the finite installation followed by this correction
as one actual history. It preserves the operation equation at both sides of the
boundary, including an empty installation. The whole-map equality
`G 0 = F K` gives

```text
F 0 + tsum (spliceHistory K U W) = G 0 + tsum W.
```

The resulting whole state sequence converges to this same map. The prefix budget
is the installation total plus the correction total, with every operation counted
once. The real scalar budget lemma explicitly requires nonnegative charges; it
does not infer such charges on an empty manifold from a vacuous pointwise bound.

## Fixed material charts control the original metric

Main `11a446c42aa3e3f0478be46a86e91dfe835e2d30` supplies Convergence's
`CriticalEmbedding.Convergence.physical_residual_limit_inputs`
in `Convergence/PhysicalResidualBounds.lean`. At every point, a single
actual maximal-atlas chart controls the divided residual through the whole
sequence. Its actual inverse derivative transports the coordinate directions to
the original tangent fiber. The result supplies exactly the three inputs to the
pinned `GlobalEmbedding.Offline.smooth_repair_series_metric_limit`:

1. `mu * sqrt (h j)` tends to zero.
2. The divided original residual is eventually bounded on every original tangent
   pair, with pointwise constants and componentwise starting indices permitted.
3. The original metric minus the Gram of the same `F j` equals the square of that
   defect scale times the divided residual.

`CriticalEmbedding.Endpoint.physicalSeries_embedding_of_chart_residuals`
in `NativeSeriesEndpoint.lean` feeds those
inputs directly into the existing terminal theorem. The recurrence converts the
actual `F j` into the actual partial sum; the height bounds pass to that same
limit. Smoothness, global embedding, injective differential and exact equality
with the independently supplied `g` all refer to this one named map.

The native Gram adapter derives smoothness of every `F j` from the smooth initial
map and the actual update by smooth increments. Its material chart is fixed in
`j`; native centers may vary, but `c j + s * y j = e x` for every operation and
the positive spatial scale is fixed for the selected history. Both tangent
slots, the metric and the native differential are evaluated at this same physical
point. A sequence of unrelated changing charts is not accepted as fixed-chart
control.

The outgoing-error adapter uses the actual Convergence L03 estimate for `j+1`.
Its coefficient may vary with the operation and block. The remaining quantity
`A j * h j^(1/64)` must have an eventual bound in each fixed chart slot. Removing
one finite initial term then supplies the fixed-chart divided-residual bound.
For `actual_transfer_chart_contraction`, the zeroth derivative and `a^0` reduce
to the coefficient norm. Its update `F + mu * V` must be identified with the
actual physical update; an unscaled native displacement cannot silently be used
as that physical `V`.

## Physical chart estimates and the order of the smallness choices

The new high-order chain is `PhysicalScaling` → `ChartTransport` → `ChartBuffer`.
For a material chart actually in the maximal atlas and a physical window through
the observation point, one compact buffer stays inside the real overlap. The
same buffer works for every derivative order. Smooth coordinate changes have
finite bounds at each order there. Composition with the actual native increment
then gives the preferred-chart hypotheses used by the series theorem, with the
factors `mu * s^(1-i)` for the actual derivative orders. These constants are fixed
in the operation index after one physical history and its positive scales have
been chosen.

Low-order prices used to choose the history require a stronger order of
quantifiers. `IntrinsicChartBudget` converts actual preferred-chart value and
first derivative bounds for an entire family into uniform intrinsic bounds,
using the explicit auxiliary metric and compactness. `ChartBudgetClass` indexes
that proof by every eligible map and pair of nonnegative weights. Thus its
constant is chosen before the map, operation or future radius:

```text
fixed physical buffers / local bounds / auxiliary metric
  -> exists C > 0
  -> forall rho > 0, exists r > 0 with C*r <= rho
  -> forall permitted scales, scalar budgets and actual increments.
```

Unique finite-block membership preserves the total weight:
`tsum t <= tsum quota`. Physical derivative costs are `C*mu*t j`; physical value
costs are `C*(s*mu)*t j`. For `0 <= s,mu <= 1`, one total native allowance bounds
both ambient totals. The tangent-vector estimate is given in the same auxiliary
metric as the later intrinsic-distance integration.

`NativeHeightBudget` proves the first derivative cancellation on an actual local
germ: the inverse spatial scale in the chain rule cancels the `s` in the
physical displacement. A pointwise equality alone would not justify taking this
derivative, so equality holds on a neighborhood. `FiniteAtlasHeightBudget`
obtains the transition bound from a fixed finite family of actual material charts
and closed buffers inside their sources. Near a center, closed buffers not
containing it can be avoided, and the remaining smooth transitions have a common
local derivative bound. The resulting global price precedes every subsequent
increment and scale. Its hypotheses still require the actual operation's germ
to be realized in one of those buffered material charts.

`SmallCorrectionFamily` reserves the raw height first, chooses one positive
ambient allowance, and only then requests the finite installation and correction
history at that allowance. The complete installed map satisfies
`installation.F K = correction.F 0`; fixing only a projection would not identify
that joining state. The initial full map is allowed to depend on the chosen
allowance. Requiring arbitrarily small total derivative corrections to one
already fixed nonisometric initial map would be an incorrect stronger interface.

The local comparison constant here may depend on the fixed manifold, auxiliary
metric and atlas. It is an inner price after the dimension is fixed. It is not
the absolute geometric constant in `CriticalEmbedding.Endpoint.arithmeticOnTail`, and is
never inserted into the outer dimension bound at TeX 3720.

## Precise incoming edges still open

These proofs do not construct the actual cost-certified operations for every
arbitrary closed manifold and independent metric. The first open incoming edge
at the endpoint is a joint producer of the installed reference, actual transition
relation and all its estimates on that same history. It must in particular prove:

- Realization of the fixed low-order source class before the radius-dependent
  installation, including the requested original-metric error and retained
  height (TeX 3333–3351 and 3457–3469).
- The same physical displacement satisfying all outgoing metric, velocity and
  moving-window obligations for Q04/L01–L03, and preservation needed for the
  scheduler's `advance`, `forced` and `next` (TeX 3353–3396, 3518–3658).
- Membership of the actual material germs in the previously priced finite atlas
  and buffers; pointwise availability of arbitrary charts alone does not prove
  this statement (TeX 3323–3331).
- The uniformly absolute geometric loss and additional-slot bounds used by the
  outer arithmetic tail, before selecting the manifold or metric (TeX
  1337–1390, 1567–1573 and 3720).

At the earlier global Reference edge, main
`90140c44b701db4cfb968d1a412a27da9fa55cab` now contains the actual
`CriticalEmbedding.Reference.heightExists_of_compact` in
`Reference/HeightExistence.lean`, blob
`ef5f794c157b91e98190574eacbd6f6c70e4060a`. Its same map into `E (2*n+1)` is
smooth, a closed embedding, and has injective differential, with no additional
geometric input. We fetched and inspected that exact source; this packet does
not yet import it into an Endpoint construction. It is no longer an unpublished
claim or a missing height-existence theorem. The next globally earlier
Reference obstruction remains the actual smooth bundle injection
`TM -> R^(2n-1)` (TeX 95–174). The joint H1/H2 and installation producers retain
their own unclosed inputs. The new `Reference.criticalHeightReadout` applies to
its own explicitly reindexed reference graph; identifying it with another graph
implementation still needs the actual coordinate identity. There is no new
axiom or endpoint premise hiding these obligations.

Theorem 1 is still unproved. A conditional endpoint consumer, a data structure
for a history, or a build of the public target proposition is not that theorem.
The proved empty-source witness, absence of orientability/connectedness premises,
and exact target dimension are preserved.

The subsequent full-tree synchronization to
`b600df275dbe66f9e226c9624fccff4a675da652` brought 480 verified changes from
Coefficients and Stress. The compare endpoint returned only 300 files, so both
complete recursive trees were compared and all 480 resulting files were fetched
and checked against their actual Git blobs. No Endpoint file was changed by
that synchronization. Coefficients now proves the common integer detection
matrix in every supplied nonempty old-row open window; small-prime election
must no longer be listed as an unproved numerical substep. Its next input is a
single real open numerical window with a feasible point on the actual rational
template graph and all required specialized bad-fiber estimates (TeX 1051–1085).

Coefficients' `MovingImageCounterexample.lean` separately shows that strict
pointwise ninety-percent rank in a varying image does not by itself provide a
uniform positive eigenvalue floor on a compact parameter set. The continuous
example has image/operator ranks 19/18 at zero and 20/19 away from zero, while
its nineteenth positive eigenvalue tends to zero. This obstructs that proposed
compactness inference, not Theorem 1. The actual held-row, reserve and prefix
stall-count producers still need their full geometric hypotheses and estimates;
this endpoint packet does not replace them by a new assumption.

## Revision and verification record

The prior publication's 32 files were read back individually at `34993527`, with
matching bytes and Git blobs. The exact fetched 13 Lean files were subsequently
strictly recompiled, as well as the 57-declaration audit and the default build;
all 16 commands exited zero. These noncircular post-publication receipts are
included in this continuation's `validation/continuation-postpublication-*` and
`validation/continuation-published-readback.json`.

A real tool interruption invalidated execution session `84893` before the first
`FiniteAtlasHeightBudget` Lake command had written an exit status. All three
existing direct agents were observed as interrupted and were resumed in their
original tasks, with no new agent. The unknown-session probe, preserved raw log,
and recovery record are retained separately. The unfinished command is never
counted as success. A fresh strict source run found ordinary elaboration/style
errors, which were repaired before rerunning the actual build and axiom audit.

The actual aggregate on synchronized main `b600df27` completed all three commands:
default Lake build (2608 jobs, 6.835 s), explicit `ContinuationChecks` build
(123.625 s), and a fresh strict source audit (28.166 s). The 103 exact queries
separate 95 proved theorems from eight data constructions or predicates. All
queried closures contain only the standard three axioms or a subset. The
owned transitive source closure consists of 28 Lean files.

The new manifest records the checked source blobs, exact commands and exit
codes, the explicitly queried theorem names, and the transitive axiom lists.
Failed diagnostic attempts remain in raw logs and are not counted as proof.
The toolchain and package pins remain Lean 4.35.0, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`, and globalEmbedding
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. Mathlib is Apache-2.0; the export's
original-code license remains unestablished as recorded in the earlier reuse
audit. No broader license or fresh complete upstream build is asserted.

All successful endpoint theorem closures contain only subsets of `propext`,
`Classical.choice` and `Quot.sound`. Publication uses a freshly synchronized
actual main with its `expected_sha` and `force=false`, then individual source
readback and compilation of those exact published bytes. The public DAG remains
unfrozen, and candidates stay out of the public entry point.

```sh
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake build CriticalEmbedding.Endpoint.ContinuationChecks
LEAN_NUM_THREADS=1 lake env lean -j1 -DwarningAsError=true CriticalEmbedding/Endpoint/ContinuationChecks.lean
```
