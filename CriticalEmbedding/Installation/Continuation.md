# Installation: actual-map and uniform-response continuation

This continues the published window-7 packet. It does not replace its claim,
dependency proposal, or earlier receipts. Work remains within
`CriticalEmbedding/Installation/`. The public DAG is not frozen and the
public entry point is unchanged. Theorem 1 is still unproved.

The source is the same manuscript commit
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`. This continuation was synchronized
through actual main `0577312e4abd5a7891a4d02c24dfb2584d6b885b`, including the
new Foundations, Reference, Coefficients and Correction proofs. Every copied
main file was checked against its Git blob. No uncommitted sibling work was
copied. Publication and subsequent readback receipts identify later heads.
Before publication the snapshot was synchronized again to
`b35920652df7a16868f84d9b1f358a2be19795d9`, including the further Incidence,
Foundations and Convergence leaves. Its 139 changed published files were
individually checked by Git blob. The current proof packet does not change
the public entry, package pins, or DAG. A final synchronization to
`3499352791667c1fe3aef900ef5942da694365e3` also verified all 32 later Endpoint
publication files; the proof-import and public-entry sources were unchanged.

## Newly proved mathematical content

### One actual initial map for the independently prescribed metric

`metricSubDebit` in `MetricDebit.lean` is an actual `ContMDiffRiemannianMetric`, with
bilinear form `g.inner - H`. Smoothness, symmetry, positive definiteness and
boundedness of its unit sublevel sets are proved from a smooth symmetric
tensor and the relative diagonal bound with `0 <= rho < 1`. Its four public
theorems identify the bilinear form, prove both relative comparison bounds,
and retain the exact residual of the same global map. The constructor is
data; it is not counted as an existence theorem for H5.

`H2SingleWitness.horizontalWitness_for_debit_family` consumes the existing
`Reference.Draft.approximationContract g' f`. It first obtains the H2 constants
from the fixed debit bound, then applies that one contract at the chosen
amplitude, actual reduced metric and accuracy. All estimates refer to one
horizontal map `u`. The contract itself is an explicitly unresolved upstream
theorem, rather than an axiom introduced here.

`initialCriticalGraph_singleWitness` constructs the actual map in
`E (criticalDim n)`. The horizontal coordinates are `E (2*n-1)`. The fixed
height map into `E (2*n+1)` is placed, with its original coordinate values,
in the vertical block; the remaining coordinates are zero. Standard finite
coordinate isometries prove the block Gram formula. For this same map the
theorem proves smoothness, topological embedding, injective derivative,
the full bilinear original-residual identity and the strict H2 error after
subtracting `H A`. Its constants precede `H`, `A`, `eta` and the selected `u`.
The two height margins are proved independently of the later horizontal map.
Here `n >= 7` pays only for the coordinate inventory. It is not asserted to
be the final absolute dimension threshold of Theorem 1. See TeX 317–339,
the H2 contract, and 2269–2307.

`NativeResidual` proves the derivative chain rule for the centered native
position of the same global map. The actual manifold Gram and the original
given-metric residual are pulled back along the same inverse-chart
differential in both tangent arguments. The inverse radius cancels the
radius in the first differential. The centering translation belongs to the
fixed baseline and does not change the global position differences.
See TeX 2291–2307.

`NormalStrain.inducedMetric_increment_trueSecondForm` proves the full finite
Gram increment intrinsically on the original manifold. It differentiates
the actual local normality relation and identifies the mixed terms with
the same map's `trueSecondForm`. A finite family of normal displacements
keeps the entire ordered double sum of their derivative Gram cross terms.
For the donor displacement, the modeled negative square and the error of
the actual shape row are separated by an exact identity. No row is replaced
by its model as an assumption. See TeX 2123–2131 and 2143–2186.

### A single small radius after the one horizontal witness is fixed

`NativeJets.iteratedFDeriv_nativePosition_succ` proves the exact factor
`s^j` for derivative order `j+1`, including constant subtraction and the
outer division by `s`. The compact-chart bounds are obtained from the actual
smooth global map and a genuine maximal-atlas inverse chart. Constants
precede the center and radius. A separate weighted bound includes order
zero, using the actual first derivative and the mean value inequality on a
compact convex chart piece.

`SlowRadius.exists_finite_native_slow_radius` obtains one strictly positive
radius for a finite family of compact chart pieces, including an empty
family. The map, slow tensor, slope and finite grade are fixed first. Every
smaller positive radius simultaneously controls all requested native
position derivatives of orders at least two, divided by the fixed slope,
and all positive derivatives of the actual normalized slow residual,
divided by its square. Smoothness of the true chart metric minus the Gram
of the actual coordinate derivative is also proved. The zero-order error
continues to come from H2. See TeX 2250–2307 and 2312–2344.

### Constants for the actual normal polar before graph and scale choices

`FirstJetClass.firstJets B a` consists of actual continuous linear maps `T`
with `norm T <= B` and `a * norm v <= norm (T v)` for every vector. It is
closed and compact in finite dimensions, including inconsistent bounds and
zero-dimensional spaces. Perturbations have a proved membership bound.
The actual normal projection is `2/a`-Lipschitz on this class when `a > 0`.
Bounded raw-jet coordinates and continuous closed threshold tests give
compact record guards. No topology or compactness of a space of graphs is
used.

`PolarGap` first proves the surviving lower frame bound, then applies the
fixed export's true normal-projection estimate. Its final theorem constructs
the genuine old-to-new normal isometry. It uses the actual binomial-series
polar and explicitly pays the projection difference for that direction.
For `0 < mu <= 1` and `norm D <= a/6`, its divided displacement is bounded
by `(7/a) * norm D * norm v`. There is no positive lower bound on `mu`.

`UniformPolar.transportRemainder (A,D)` is exactly

```
actualPolarOperator (normal (A + D)).starProjection
  (normal A).starProjection - (normal A).starProjection
```

It vanishes at `D = 0` for every `A`, including singular `A`. The module
proves ambient smoothness on the coercive small-increment class, also at
the boundary of that compact class. For fixed `B` and `a > 0`, it proves
the existence of all derivative bounds on
`firstJets B a x closedBall 0 (a/6)`. The constants precede every actual
frame, perturbation, graph, strength and defect amplitude.

`DividedResponse` proves the needed spatial cancellation. For a response
`R(A,D)` with `R(A,0)=0`, actual first and second derivative bounds on each
vertical ball imply

```
norm (mu^-1 * R(A(x), mu D(x))) <= C1 * norm (D(x))
norm d[mu^-1 * R(A(x), mu D(x))]
  <= C2 * norm (D(x)) * norm dA(x) + C1 * norm dD(x).
```

These are scalar multiples in the relevant normed spaces. The proof uses
the actual derivative, the mean value inequality on the increment ball,
and the vanishing base-direction derivative at zero increment. It never
assumes the coercive first-jet class is convex.

`NormalResponse.exists_uniform_actual_normal_response_bounds` discharges
those analytic inputs for the actual polar. The old and new projections
are computed from `fderiv f` and `fderiv (f + mu * u)` respectively. Their
identification with the first-array formulas is proved as an equality of
germs on the real open chart domain. The conclusion includes actual
differentiability and the derivative bound without an inverse defect
scale. It does not require equality of the old and new metrics.

`NormalColumns` applies this actual operator to a moving old normal column.
It proves equality with `actualNormalPolarEquiv` in the old-to-new
direction and retains the separate derivative term from the old column.
A unit column need not have zero derivative. These are local column
statements; no global normal frame or parallelization of the source is
introduced. See TeX 2225–2249 and 2344–2380.

### One margin for a finite menu

`UniformMargins.finiteWindowReserve` produces a single positive floor and
radius for a finite menu of compact guards and compact angular marks.
Each test only has to be continuous on its own open host. The second
theorem splits that reserve between model-to-installed error and later
drift. The installed record is allowed to differ from the model. The
constants precede the installed and moving records, and empty menus,
guards and mark fibers are allowed. The actual election, coverage and
membership of installed geometric records remain to be supplied. See
TeX 2218–2247 and 2382–2441.

## Exact proof boundary and current next steps

The first unresolved local installation producer in manuscript order is
still the joint smooth coefficient section of TeX 1971–1993, with all
named measuring, kernel, signed and angular tests holding for the same
choice. The new Coefficients continuation proves substantial election,
finite-jet and coupling leaves, but its own published README still records
the missing actual geometric incidence hosts and their dimension bills.
The H5 tensor must be formed from that same elected family and identified
with the actual stage debits.

At the earlier reference boundary, the exact existing proposition
`Reference.Draft.heightExists n M` and the producer of
`Reference.Draft.approximationContract g' f` are still open. The new
Reference continuation proves height stability, genuine chart/distance
estimates and metric reserves; it explicitly leaves the controlled
projection/immersion and H1/C1/H2 production steps unresolved. The theorem
`initialCriticalGraph_singleWitness` above is an application of that
contract and cannot be used as its proof.

Within I04, the previous missing first-jet polar difference quotient is now
proved through its first spatial derivative, with numerical constants in
the required order. Work continues on its composition with the full
divided second array, actual source-chart and local-frame transitions,
and the corresponding moving signed/Schur/angular records. Proving an
abstract compact reserve does not prove that the installed map belongs to
all those records. H6/H7 still require the actual finite stage construction
and the complete same-axis Gram estimates. Correction, smoothing and the
endpoint remain global dependencies. These obligations have not been
replaced by hypotheses of the final theorem.

## Reproduction and evidence

Pins are unchanged: Lean `v4.35.0`, compiler
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`; globalEmbedding
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. All ten actual package HEADs
were checked against the existing manifest. Its Git blob remains
`a6c3c72629c4c9cf5736e04bae9707f7ec47f9b0`. Fixed-source reuse retains the
license evidence and limits recorded in `Reuse.md`; this continuation does
not invent a license for first-party repositories lacking one.

The shared toolchain and source caches were reused read-only. Missing
dependency modules were compiled serially into this window's own output
prefix, from the pinned source files, with source blob hashes in the raw
log. Individual owned proof files use `-j1 -DwarningAsError=true`.
Independent import processes print their transitive axioms. Failed
elaborations are retained as failed attempts; their diagnostic `sorryAx`
messages are not accepted proof receipts.

The root `lake build --fail-fast` on synchronized main `0577312e` actually
exited 0 with 2608 jobs. Existing module-system warnings are recorded in
`logs/continuation-main-build.log`. The public root imports the target
proposition; that build is not evidence that the target is proved.
`ContinuationChecks.lean` separately imports and audits the proved leaves.
It actually elaborated 59 public theorem axiom queries from 13 new modules,
plus checks of two constructors, with only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`. The earlier nine algebraic
theorems remain available through `Checks.lean`. The four independent
cross-module consumer proofs and their actual source/output are retained in
`logs/independent-consumer.log`; they are not counted as additional exported
theorems.
The next publication receipt records complete file readback and a new
postpublication compilation.

From a checkout with the pinned dependencies, the isolated checks can be
rerun with:

```sh
LEAN_NUM_THREADS=1 lake build --fail-fast
LEAN_NUM_THREADS=1 lake build --fail-fast CriticalEmbedding.Installation.ContinuationChecks
LEAN_NUM_THREADS=1 lake env lean -j1 -DwarningAsError=true CriticalEmbedding/Installation/ContinuationChecks.lean
```

The complete original target remains: an absolute integer threshold, every
closed smooth manifold in each later dimension (empty, disconnected and
nonorientable cases included), every independently given smooth positive
metric, and the same smooth isometric embedding into exactly the critical
Euclidean dimension. There is no proved endpoint in this packet to report
as having passed its final axiom gate.
