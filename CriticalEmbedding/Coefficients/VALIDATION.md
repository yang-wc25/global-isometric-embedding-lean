# Actual validation of the window 4 phase-one packet

The subsequent [publication receipt](POSTPUBLICATION.md) records the successful
branch update, exact file readback and independent compilation after publishing.

This receipt covers eight proved coefficient leaves and exact upstream interface
checks. It does **not** certify the complete C01–C05 construction or Theorem 1.
All times below are UTC on 2026-12-04. Raw output is under `Logs/`; each command
receipt alongside it records the command, working directory, start/end time,
exit status and output byte count. `Logs/source-audit.json` gives the exact
Git blob and SHA-256 of every checked Lean file.

## Environment and snapshot

| Item | Actual value |
|---|---|
| Initial claim base | `349ac48fa159f454cdab696d10c332cbfcc2e09e` |
| Latest synchronized main for this receipt | `3afe2d784193f840f0797db830a23dc56455ca81` |
| Toolchain | `leanprover/lean4:v4.35.0` |
| Lean binary commit | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Lake version | `5.0.0-src+eb6cafb` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| globalEmbedding | `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` |
| Manifest Git blob | `a6c3c72629c4c9cf5736e04bae9707f7ec47f9b0` |
| Fixed manuscript Git blob | `c823daa54a9eac94ac2c2fc5926082c84ab415ab` |

All 75 files in that remote main snapshot were fetched or matched against the
earlier exact snapshot and verified by Git blob before the rebase build. The
common root, Lake configuration and manifest were not edited. The shared DAG
still reports `frozen: false`. Only `CriticalEmbedding/Coefficients/` is authored
by this window. The three direct agents performed interface/reuse, proof and
independent review work; the parent ran the serialized builds. No descendants or
scheduled jobs were created.

The original `lake update` resolved the pinned dependencies but its automatic
cache post-hook exited 1. The retry with `MATHLIB_NO_CACHE_ON_UPDATE=1` exited 0
and produced the manifest above. Selected Mathlib cache acquisition completed
successfully; those cache results are not proof-build results. After observed
shared-host resource congestion, this window cancelled its own unfinished broad
build and parallel probes (tool exit 130), then ran one compiler at a time with
`LEAN_NUM_THREADS=1` and direct `lean -j 1`. The final receipts below are completed
commands, not timeout inferences. The identical runtime is shared read-only with
window 1 to avoid another multi-gigabyte extraction.

## Successful checks

| Command, relative to the package root | Result | Raw log |
|---|---|---|
| `lean -j 1 CriticalEmbedding/Coefficients/Checks/FiveMoments.lean` | Exit 0; one local theorem | `Logs/five-moments-final.log` |
| `lean -j 1 CriticalEmbedding/Coefficients/Checks/GramDifferential.lean` | Exit 0; one local theorem | `Logs/gram-differential-final.log` |
| `lean -j 1 CriticalEmbedding/Coefficients/Checks/PrincipalPivot.lean` | Exit 0; three local theorems | `Logs/principal-pivot-second.log` |
| `lake build CriticalEmbedding.Coefficients.Checks.SparseSupport` | Exit 0; 1891 Lake jobs; two local theorems | `Logs/sparse-support-first.log` |
| `lake build CriticalEmbedding.Coefficients.Checks.Reuse` | Exit 0; 2776 Lake jobs | `Logs/reuse-build-final.log` |
| `lake build CriticalEmbedding.Coefficients.Checks.All` | Exit 0; 2782 Lake jobs; includes successful `CompactKernelGap` build | `Logs/coefficient-all-prepublish.log` |
| `lake build` after synchronizing main `3afe2d7` | Exit 0; 2608 Lake jobs | `Logs/rebased-snapshot-prepublish.log` |
| `lake env lean -j 1 CriticalEmbedding.lean` | Exit 0; independent public-root compilation | `Logs/public-entry-prepublish.log` |
| `lake env lean -j 1 CriticalEmbedding/Coefficients/Checks/All.lean` | Exit 0; independent eight-theorem axiom check | `Logs/coefficient-independent-prepublish.log` |

The direct compiler's `LEAN_PATH` was assembled from the pinned packages'
`.lake/build/lib/lean` directories. The equivalent Lake reproduction is in the
README. Lake emits module-system migration warnings for pre-module source files;
these are not proof errors. No successful result above used warning suppression.
Lake job counts include cached/replayed dependencies and are not counts of newly
proved theorems.

The independent `All.lean` output at 15:47:09 prints the following eight proof
constants. Each depends exactly on `[propext, Classical.choice, Quot.sound]`:

```text
CriticalEmbedding.Coefficients.Phase1Check.fiveMoments
CriticalEmbedding.Coefficients.Phase1Check.gramDifferential
CriticalEmbedding.Coefficients.Phase1Check.existsPrincipalPivot
CriticalEmbedding.Coefficients.Phase1Check.eqOfPivotRows
CriticalEmbedding.Coefficients.Phase1Check.sparseFinrankBound
CriticalEmbedding.Coefficients.Phase1Check.existsPivotCoveringColumns
CriticalEmbedding.Coefficients.Phase1Check.nonzeroColumnCardBound
CriticalEmbedding.Coefficients.Phase1Check.compactKernelGap
```

The source scan strips comments and strings before checking the seven owned
`.lean` files. It finds no `sorry`, `admit`, `axiom`, `sorryAx`, `unsafe`,
`native_decide` or `implemented_by`. The compiled axiom closures provide the
stronger check on the listed proofs and their dependencies. The proposed local
DAG has 43 unique nodes, 108 edges, existing predecessors and a verified
topological order. Every referenced TeX interval is within the fixed source.

## Actual upstream checks

`Checks/Reuse.lean` checks eight named signatures and prints the axioms of seven
named declarations. In particular, the imported
`GlobalEmbedding.Paper.finite_parameter_avoidance` and
`GlobalEmbedding.Paper.manifold_finite_operator_smooth_iff` built in this target
environment and have only the standard three axioms. The avoidance conclusion
still requires its genuine joint-derivative rank hypothesis. This receipt does
not supply the geometric sprays or complex generic-fiber descent.

The isolated source
`JanetCartan/LinearAlgebra/DetectorGram.lean` at JanetCartan commit
`bfbed1e1b5b191c0932f05b597406dc6e9374db1`, blob
`1b57e24604c0eda99ca6344674e747ef81ea3e31`, was compiled directly with
`lean -j 1 --root=<pinned-checkout> -o <own-output> <original-source>` using the
identical pinned Mathlib cache. The checkout was clean. Compilation exited 0
with empty output (`Logs/detector-gram-upstream-shared.log`). A separate probe
importing that generated object exited 0 and printed standard-three-axiom
closures for `exists_uniform_weightedGram_lower_bound`,
`exists_uniform_weightedGram_perturbation_bound` and `detects_of_span_eq_top`
(`Logs/detector-gram-axioms.log`). The source was not copied into this repository,
and JanetCartan was not added to Lake. Its code redistribution license remains
unverified. The whole JanetCartan local isometric embedding theorem was located
and read but was **not** rebuilt by this window.

## Failed attempts retained separately

`Logs/Attempts/` preserves the exact failures rather than replacing their output
with a later successful result:

* `principal-pivot-first.log`: an equality rewrite changed the dependent `Fin`
  index in the reconstruction proof. The fixed source uses an explicit rank
  inequality calculation; the successful blob is recorded in `source-audit.json`.
* `compact-kernel-first.log`: the first prototype imported `Normalize`, whose
  compiled object was absent. The final proof uses elementary norm operations.
* `compact-kernel-final.log`: despite this historical filename, this command
  exited **1**. The old source blob `83e3d953f0d6431e55929a593ee5f0fcf1aa3b02`
  failed in its last scalar identity. A general scalar-homogeneity helper fixed
  that rewrite. Successful blob `1535f74062843d944c3379addfaa0cf508cd2320` is covered
  by `coefficient-all-prepublish.log` and the independent check.
* `detector-gram-upstream.log`: this first attempt used this window's narrower
  Mathlib cache, missing `Adjoint.olean`. The subsequent successful command used
  the shared, identical-version cache.

Compiler error recovery printed `sorryAx` for incomplete declarations in the
two failed proof attempts. Those outputs are historical failures, not approved
proofs. No such axiom occurs in the successful current theorem closures.

## Remaining release gate

The finite matrix proofs close C01.2 and the linear-space/support portions of
C01.3. The quadratic identity is only the algebraic part of the Gram submersion
argument. The compact-kernel proof closes a fixed-ambient compactness leaf; it
does not construct the physical masked scores or the global tensor bundle.
Nonlinear dimension theory, generic-fiber specialization, real descent, the
single smooth election and the actual W handoff remain obligations.

The public root currently imports a proposition definition. There is no proved
global Theorem 1 constant on which this window can honestly run the requested
final axiom check. A zero-error build of that definition does not satisfy the
global release gate. Phase-two shared integration requires the coordinator's
explicit interface/DAG/Lake freeze.

## Publication-base synchronization

Before creating the commit, main advanced to `be6b16f83b173e95ffd2b25a2a9f6f7817352429` through the Stress and Reference phase-one packets. All remote files at this newer snapshot were synchronized and Git-blob verified. The shared root/configuration/DAG did not change. An additional actual `lake build` exited 0 on this base (2608 jobs); see `Logs/lease-base-build.log` and its JSON receipt. The proof source blobs above are unchanged.
