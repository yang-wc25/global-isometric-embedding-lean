# Window 4: coefficient interfaces and proof checks

This directory belongs to window **#4/10**. It contains the phase-one proposal for
the coefficient subgraph and isolated Lean checks of its reusable leaves. The
public coefficient interfaces, shared DAG and Lake setup have **not** been frozen.
The project entry point does not import these checks.

The target remains the fixed manuscript's global Theorem 1: one absolute integer
threshold before the choice of manifold and independent metric, arbitrary closed
smooth manifolds including empty, disconnected and nonorientable ones, and the
same smooth embedding into dimension `n * (n + 1) / 2` inducing that metric. These
local leaves do not prove that target or the full coefficient election.

## Sources and review order

The manuscript is `yang-wc25/global-isometric-embedding` at
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, file
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, Git blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`. This packet first covers lines **842–1478**,
with upstream and downstream dependencies retained.

1. [BLUEPRINT.md](BLUEPRINT.md) gives every proposed node's meaning, binder
   templates, precise manuscript lines, predecessors and unresolved proof steps.
2. [dependencies.json](dependencies.json) records 43 nodes and their 108 edges,
   a topological order, external contracts and file-level proof receipts.
3. [Interfaces.md](Interfaces.md) specifies the exchange with Incidence, the
   actual marked kernel, and the coefficient data consumed by Stress.
4. [REUSE_AUDIT.md](REUSE_AUDIT.md) records exact repositories, revisions,
   declarations, licenses, local builds and upstream CI evidence separately.
5. [AUDIT.md](AUDIT.md) is the independent review, including the first unresolved
   inferences and the distinction between moving kernels and varying basic images.
6. [VALIDATION.md](VALIDATION.md) and `Logs/` record actual commands, source hashes,
   exit codes, successful axiom reports and the limits of those results.
7. [POSTPUBLICATION.md](POSTPUBLICATION.md) records all 50 immutable-commit file
   readbacks and the ten successful commands run after publication.

## Concrete proof checks

All declarations below are in `CriticalEmbedding.Coefficients.Phase1Check`.
Their definitions and proofs can be reviewed without adopting a shared interface.
See the validation receipt for the exact checked source revisions.

| File | Declarations | Manuscript use |
|---|---|---|
| [Checks/FiveMoments.lean](Checks/FiveMoments.lean) | `fiveMoments` | Five distinct scalar nodes force all five coefficients to vanish; C01.1, lines 899–923. |
| [Checks/PrincipalPivot.lean](Checks/PrincipalPivot.lean) | `existsPrincipalPivot`, `eqOfPivotRows`, `sparseFinrankBound` | A symmetric matrix has a full-rank principal pivot; pivot rows determine a bounded-rank completion; a sparse bounded-rank linear subspace has dimension at most `r * (Δ + 1)`; lines 925–944. |
| [Checks/SparseSupport.lean](Checks/SparseSupport.lean) | `existsPivotCoveringColumns`, `nonzeroColumnCardBound` | All nonzero columns lie in the union of pivot stars, with at most `rank D * (Δ + 1)` columns; lines 925–934. |
| [Checks/GramDifferential.lean](Checks/GramDifferential.lean) | `gramDifferential` | The explicit half-right-inverse formula solves the symmetric linearized Gram equation; lines 950–955 and 1038–1044. This is the algebraic identity, not a codimension theorem. |
| [Checks/CompactKernelGap.lean](Checks/CompactKernelGap.lean) | `compactKernelGap` | Continuous strict positivity on each kernel gives one positive quadratic lower bound on a compact parameter set; C05.2, lines 1436–1450. Kernel rank may vary. |
| [Checks/Reuse.lean](Checks/Reuse.lean) | Eight upstream signature checks and seven explicit axiom checks | Actual pinned Mathlib and `GlobalEmbedding` declarations, including finite-parameter avoidance. |
| [Checks/All.lean](Checks/All.lean) | Eight explicit local theorem axiom checks | Independent joint import check of this packet. |

The principal-pivot and sparse results require only a field. They cover zero
rank, empty indices, finite fields and characteristic two. The five-moment and
half-inverse tests state their stronger characteristic assumptions explicitly.
The compact-kernel statement allows an empty parameter set and zero kernels.

## Required ordering decision

The rough edge `G04/G05 → C01` must be split before integration. The raw finite
inventory supplies C01/C02; the raw exclusions and genuine jet tests feed the
all-angle held-rank construction; only then can the actual kernel `W` consume
C04/C05. Lines 361, 365, 474–481 and 737–746 already use coefficient exclusions.
The 43-node proposal separates these stages and includes inertia, complex rank,
reserve, stalled-square and masked-score tests in **one common raw election**.
Repeated existential choices of different scalar fields would not supply the
required same marked kernel.

The first open algebraic assembly is the concrete typed name inventory from
Incidence. The first open dimension-dependent assertion is the nonlinear
rank-chart/Gram incidence calculation at C01.3–4. The generic-fiber specialization
and real descent at C02.4 remain unproved; a jointly varying numerical/raw array
cannot simply be specialized to arbitrary fixed numerical data. The blueprint
states the necessary real-defined exceptional-set and fiber hypotheses.

The compact-kernel proof does not repair a different issue: pointwise strict
rank on a rank-changing **basic image** does not by itself give a uniform
perturbation margin. The audit supplies an explicit counterexample to that
additional inference and a fixed-register-threshold repair candidate. This is
not presented as a counterexample to Theorem 1.

## Coordinator handoff

The initial claim was recorded on Issue #1 at base
`349ac48fa159f454cdab696d10c332cbfcc2e09e`; subsequent main snapshots, including
`88a480c880f0e77c33557b1231b2a0d4f98f9d0a`, were synchronized before publication.
Only this directory is authored by window 4. The coordinator must decide the
actual finite inventory and stress carriers, the split of the common DAG,
dimension/generic-fiber interfaces, and permitted upstream dependencies. The
original Lake pins and root entry point remain the coordinator's responsibility.

Reproduce the checks with the original pinned setup:

```sh
LEAN_NUM_THREADS=1 lake build CriticalEmbedding.Coefficients.Checks.All
LEAN_NUM_THREADS=1 lake env lean -j 1 CriticalEmbedding/Coefficients/Checks/All.lean
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean -j 1 CriticalEmbedding.lean
```

The default `lake build` currently checks the existing public root. Its success
does not certify all isolated check modules and does not prove the proposition
`PrescribedMetricTarget`. The explicit check target above is required for this
packet. The global release gate still requires the completed theorem proof and
an axiom report on that proof's entire dependency closure.
