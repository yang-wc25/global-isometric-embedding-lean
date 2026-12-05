# New batch B08: actual packet derivatives and scalar shoulders

This is the **new** batch's window 8, with an independent namespace. Original
`CriticalEmbedding/Correction/` and the other ten owners' paths remain theirs.
The work supplements Q04.02 with packet overlap estimates; it does not claim
the finite correction theorem or Theorem 1.

## Fixed inputs and claim

- Intake Lean main: `a862fc21c96dc7041e485a5c4f620df6d0a19391`.
- Mathematical source: `global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
  `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`,
  blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 3129–3153.
- Claim: [Issue 1, B08](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7440952697).
- Intake inspected the root coordination, dependency graph, reuse inventory,
  coordinator review and all original claims. The tree had no `AGENTS.md` or
  `claims/`. Subsequent review checked every new window and all 132 comments
  present before the shoulder amendment. Other owners' registered subgraphs
  remain theirs.

The exact local signatures and ownership in `DEPENDENCY_GRAPH.md` were agreed
before implementation. This freezes only these independent auxiliary leaves,
not the project's still-unfrozen public interfaces. There are exactly three
direct Astra Ultra workers: reuse/weight definitions, derivative proofs, and
independent review. The lead handles actual finite-family estimates and
publication. No descendants, new windows, schedules or wakeups are used.

## Mathematical objective

For a common positive width d, write

    W(d,x,z) = 1 + ‖x-z‖/d.

The triangle inequality gives W(d,z,z′) ≤ W(d,x,z) W(d,x,z′).
Allocate an arbitrary natural number of unused decay weights to obtain the
precise center separation reserve, then combine this with the existing
Leibniz estimate on actual `iteratedFDerivWithin` derivatives. The same result
is specialized to actual derivatives of positions and their metric pairings.
Finite sums retain the resulting separation budgets. A Schwartz specialization
derives, rather than assumes, the packet prices from actual profiles.

These results implement the paper's local decay bookkeeping without replacing
envelope weights by the largest cutoff radius. They do **not** construct the
pure/mixed response, prove complete carrier cancellation, bound its coefficients
uniformly over moving charts, or produce the same global quartic displacement.
Those exact remaining edges are recorded alongside the proven statements.

## Build scope

Lean 4.35.0 and the root manifest are preserved. `NativeDerivativeBounds.lean`
is imported from the original Correction package; Mathlib is the already
pinned `56a005855ea17e0b0958f73ec801ae140b0a1679`. No dependency is added.
The shared toolchain and pinned package sources are read only. After the
initial shared cache restore ended, B08 announced and performed one targeted
fill of four missing cache roots (245 new objects, successful exit); this only
added reproducible generated dependency cache. This package's build products
belong to its own local checkout. The pinned `globalEmbedding` package is
copied into a private local overlay so compiling its export does not write
another worker's output. All ten package revisions match the root manifest.

The first packet checkpoint contains ten production modules and `Checks.lean`.
They expose 35 proved theorems and eight definitions. The final strict source
checks all exited zero; `Checks.lean` individually queries all 43 declarations,
whose transitive axioms are contained in `propext`, `Classical.choice`, and
`Quot.sound`. It also compiles five independent consumers, including empty or
repeated-endpoint behavior, the sharp star exponent obstruction, genuine
finite Schwartz position families, and cancellation for a discontinuous unit
carrier. The exact receipts are indexed in `Validation/packet-checkpoint.json`.

The actual combined command
`lake build CriticalEmbedding.NewBatch08.Checks CriticalEmbedding` exited
zero with 3157 jobs. Its log is
`Validation/attempts/20261205T162027.443205Z-lake-build.log`.
Lake reported module-system migration warnings in imported sources; the
strict direct source checks also succeeded. Failed and interrupted exploratory
attempts are retained with their actual outcomes and do not count as passed
checks. Later invocations voluntarily serialize on the shared compilation
lock without stopping any other team.

The default root target is a proposition interface. Its successful build alone
would not prove the main theorem.

## Scalar shoulder checkpoint

The [W5 amendment](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7441287282)
covers scalar square roots across nonnegative guard shoulders at manuscript
lines 3072–3075. Its fine graph and exact signatures are in
`SHOULDER_PLAN.md`, with entrywise manuscript correspondence in
`SHOULDER_PAPER_MAP.md`. The eight production modules and one independent
check entry now have actual strict successful receipts for 26 theorems and
two definitions. The final check contains all 28 axiom queries, six complete
inferred signatures and eleven independent consumers. Its axiom union is
the same three standard Lean axioms.

The actual combined command
`lake build CriticalEmbedding.NewBatch08.GuardedSqrtChecks CriticalEmbedding.NewBatch08.Checks CriticalEmbedding`
completed with exit 0 and 3172 jobs. The final strict entry and this build
ran consecutively under one shared lock, with separate raw logs and actual
exit receipts. See `SHOULDER_AUDIT.md` and
`Validation/shoulder-checkpoint.json`; all earlier failures remain recorded.

The positive branch directly imports the pinned export's existing
`increments_sqrt_reserve_scaled_jets`. The finite assembly derives its
positive reserve and output derivative budget from the same actual signed
coefficients. Its uniform constant is chosen before the correction menu,
domains, scales and functions. The local quantitative wrapper needs input
regularity only on the broad open patch and prices only the closed guard
support. The qualitative chart wrapper accepts a genuine open-subtype
baseline and preserves the actual intensity under a change of representative.

The first packet at `6cfacc55d54803ceacdced0d56c8413a591d3cc0` has also
completed 76-file full remote readback and actual isolated recompilation.
Its post-publication Lake and final strict 43-query entry both returned zero;
the complete evidence is in `POST_PUBLICATION_AUDIT.md` and
`Validation/PublishedReadback1/`.

The second packet is published at
[`46aeee674f698f58c2bc1cdc2c1a43f6d74fc789`](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/46aeee674f698f58c2bc1cdc2c1a43f6d74fc789).
All 98 changed files were read back completely and matched byte-for-byte.
The isolated 1,234-file snapshot subsequently passed the explicit build,
default build, both fresh strict check entries and the fresh strict public
entry. Its 28 and 43 exact axiom queries still contained only the standard
three axioms. See `POST_PUBLICATION_SHOULDER_AUDIT.md` and
`Validation/PublishedReadback2/` for the actual commands and raw outputs.

The third packet is published at
[`eba67350ecbc69fc6fc3c4e7a6b63715015ffce9`](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/eba67350ecbc69fc6fc3c4e7a6b63715015ffce9).
All 136 changed files were read back in full and matched their UTF-8 bytes,
SHA-256 and Git blobs. The fixed 1,368-file snapshot, including 1,045 Lean
sources, passed all six actual post-publication commands. Its explicit
build completed 3,887 jobs in 190.585 seconds; the default build completed
2,608 jobs. The two fresh strict consumer entries queried exactly 12 and
8 distinct declarations, all with only standard Lean axioms. See
`POST_PUBLICATION_CONTINUATION_AUDIT.md` and `Validation/PublishedReadback3/`.

The fourth packet is published at
[`65098f81cc11a8cfa7ca03aca12137fb846bb605`](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/65098f81cc11a8cfa7ca03aca12137fb846bb605).
All 118 changed files were read back in full with exact bytes, SHA-256 and
Git blobs. The isolated 1,434-file snapshot passed all nine actual commands,
including the 3,988-job explicit rebuild, the 2,608-job default build, and
five fresh strict check modules querying exactly fifteen distinct new
declarations. Only the three standard Lean axioms occur. All source hashes
and ten package revisions matched before and after the run. See
`POST_PUBLICATION_CUTOFF_GRID_AUDIT.md` and `Validation/PublishedReadback4/`.

## Registered continuation and remaining producers

The W6 and W7 contracts in `SAMPLING_MULTIPLIER_PLAN.md`,
`OBSERVATION_TAIL_PLAN.md`, `OBSERVATION_FAMILY_PLAN.md` and `W7_PLAN.md`
were fixed before implementation. They distinguish fixed-site sampled intensities,
actual observation-variable multipliers, diagonal sums and full metrics.
Their declarations are separate from the W5 checkpoint's count.
The eight W6/W7 production modules now have actual strict receipts for
twenty declarations. Their two independent check entries have also passed:
twelve plus eight exact, disjoint axiom queries contain only the standard
axioms, and all six concrete consumers compile. This covers fixed-site
sampling, the same finite intensities, observation-dependent multipliers,
the complete ordered finite-family metric and the auxiliary position tail.
The actual combined Lake gate returned zero after 304.395 seconds and 3887
jobs. The frozen ten-source checkpoint contains 18 theorems, two definitions
and twenty disjoint independent axiom queries. See
`CONTINUATION_INDEPENDENT_AUDIT.md` and
`Validation/continuation-checkpoint.json`. This gate includes the two earlier
check entries and the unchanged public root; it does not prove Theorem 1.

`W8_COVECTOR_CUTOFF_PLAN.md` records the actual lifted-covector cutoff and
the same projected normal covector with the original forcing. It preserves
the mixed derivative of the cutoff and the unmatched kernel reading.
The original physical row is `A Eᵀ II / μ` for the paper's self-adjoint
strength. In an arbitrary frame/strength implementation the adjoint of the
strength is retained. The normal Riesz identification and placement remain
explicit upstream obligations, coordinated with B09's actual shape-row work.

`NATIVE_GRID_COUNT_PLAN.md` records the actual single-lattice ball count
and normalized shell sum, directly using the original `nativeGridCenter`.
The lattice indices are distinct, and this local result does not account
for repeated windows or cross-chart transport. W8's seven declarations,
the four grid declarations, two supported-forcing theorems and the two
one-theorem kernel scopes now have twelve successful strict source commands
and five independent consumers. They contribute exactly 13 theorems and
two definitions, with 15 independent axiom queries and 12 mathematical
examples. Their actual combined Lake gate returned zero with 3,988 jobs
after 301.88 seconds. `CUTOFF_GRID_INDEPENDENT_AUDIT.md` and
`Validation/cutoff-grid-checkpoint.json` preserve this exact scope.

The following contracts are isolated from that twenty-declaration scope.
`FORCING_SUPPORTED_CUTOFF_PLAN.md` uses the original forcing inside the
exact cutoff plateau, then prices the same row coefficient by its actual
operator factors. `OBSERVATION_KERNEL_CUTOFF_PLAN.md` bounds ordinary jets
of the outer defect on a supplied observation kernel, including grade zero.
Neither identifies a supplied kernel or coefficient with an unconstructed
physical response or an observation integral.
`HERMITIAN_KERNEL_CUTOFF_PLAN.md` supplies that ordinary kernel table from
two actual centered Schwartz profiles, retaining the half-Hermitian factor
and the complete doubled-carrier subtraction. Its one-theorem source and
independent check remain outside the W6/W7 publication scope.

An earlier intake was `239525aa85eddb4a3c1dcd0d220c53b2c5295433`;
341 Issue comments through 7444341971 were reviewed. Its 28 external
source/document changes since `eba67350` were synchronized by exact Git blob,
with no change to existing Lean sources, the public root, package pins,
Lake configuration or this owned prefix. The W6, W8 and grid original
dependency closures are complete. The grid history retains the real failed
import caused by an omitted module-system output companion; all companions
were restored under the common lock and the bounded continuation completed.
The grid producer's first strict run then exposed two pinned-API mismatches
and an unused tactic; the corrected source and its actual finite-intensity
consumer both passed, followed by four exact independent axiom queries.

The next registered plans are `CONTINUOUS_CENTER_ENVELOPE_PLAN.md`,
`FORCING_SUPPORTED_CUTOFF_JETS_PLAN.md` and
`HERMITIAN_CENTER_INTEGRAL_PLAN.md`. They consume the existing Haar dilation,
the actual moving row inverse and relative stress chart, and the same fixed
outer cutoff inside one spatial integral. These future Lean scopes are
excluded from the fifteen-declaration cutoff/grid gate. Integrating a fixed
observer jet and differentiating the integral remain separate statements.

The fifth publication baseline is `d72d50c1e0dbab451d9f6cdaeb0eae8a5c752aee`,
with 377 claim comments reviewed through 7444943238. The mapped-grid and
two direct-consumer registrations are comments 7444738948 and 7444853368.
Successive immutable-tree comparisons and exact file reads preserved all
other owners' new files. The 262 changed blobs after the tested `50c28530`
contain no modified existing Lean source, root control or owned path.
All 57 foreign sources in the fifth gate's actual import closure still
match their published Git blobs; the ten package pins and compiler hash
also match. `Validation/center-moving-publication-baseline.json` records
these provenance checks separately from the actual Lake result.

The center-envelope, moving-cutoff and Hermitian-center integral scopes
now have six independently checked declarations: five theorems and one
definition in three production files and three independent consumers.
All six strict source commands returned zero. Their actual combined
thirteen-target Lake command returned zero with 3,994 jobs in 22.620 seconds.
`CENTER_MOVING_INDEPENDENT_AUDIT.md` and
`Validation/center-moving-checkpoint.json` retain the exact six-query scope,
five concrete consumers and genuine failed attempts. The separately registered
`OBSERVER_CENTER_DERIVATIVE_PLAN.md`,
`FORCING_SUPPORTED_CUTOFF_ANNULUS_PLAN.md` and `MAPPED_GRID_COUNT_PLAN.md`
cover respectively one true derivative interchange, two actual annulus
leaves, and three mapped-lattice population/summation leaves. They have
their own signatures, dependencies and independent consumer scopes and
are not included in the six-declaration center/moving count.

Production of the global mean, actual positive kernel entries, attained
coefficient budgets, physical carrier and the common installed map remains
with the original Correction owners. Theorem 1 remains unproved.
