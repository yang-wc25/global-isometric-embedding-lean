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

## Next registered leaf

The [W5 amendment](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7441287282)
covers scalar square roots across nonnegative guard shoulders at manuscript
lines 3072–3075. Its fine graph and frozen intended signatures are in
`SHOULDER_PLAN.md`. This first packet checkpoint does not claim those future
modules have compiled. Positive-branch quantitative square-root estimates
already exist in the pinned export and will be imported. Production of the
global mean, the actual positive kernel entries, and the common installed
map remains with the original Correction owners.
