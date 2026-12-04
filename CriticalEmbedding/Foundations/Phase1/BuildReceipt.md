# Foundations build receipt

## Scope and fixed inputs

This receipt certifies the phase 1 statement and foundational leaves below.
There is no theorem proving `CriticalEmbedding.PrescribedMetricTarget` in this
package. In particular the successful default build does not certify existence
of the nonempty global witness.

- Target baseline: `349ac48fa159f454cdab696d10c332cbfcc2e09e`, then synchronized
  with `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed` before publication.
- Lean: `4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, release
  binary for `x86_64-unknown-linux-gnu`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Existing export: `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.
- Local comparison source: `ivwumupy/JanetCartan` at
  `bfbed1e1b5b191c0932f05b597406dc6e9374db1`.
- Root Lake configuration was unchanged. `lake update` resolved the exact
  same manifest subsequently published by the coordinator, blob
  `a6c3c72629c4c9cf5736e04bae9707f7ec47f9b0`.

The original files fetched from the private target and the fixed TeX were
verified individually with `git hash-object`. Native private `git clone` was
unavailable without credentials, so the target was a verified GitHub-connector
snapshot. The public upstream dependencies were actual Git checkouts at the
specified detached revisions. No credentials were copied into the project.

## Commands and observed results

Commands ran in `/workspace/scratch/17c4b3643eda/repo`, with
`/workspace/scratch/17c4b3643eda/toolchain/lean-4.35.0-linux/bin` prepended to
`PATH`. Early commands used `LEAN_NUM_THREADS=2`; the final combined checks
and default build used `LEAN_NUM_THREADS=1`.

| Command | Exit | Observed output | Raw log |
|---|---:|---|---|
| `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update` | 0 | Exact pinned dependencies resolved | `Logs/lake-update.log` |
| `lake build CriticalEmbedding.Foundations.Target` | 0 | Build completed successfully, 2606 jobs | `Logs/baseline-target-build.log` |
| `lake build GlobalEmbedding.Paper.SymmetricSquareFinrank GlobalEmbedding.Paper.SymmetricBilinearDescendUnique GlobalEmbedding.Paper.SymmetricSquareLinearMap` | 0 | Build completed successfully, 3144 jobs | `Logs/tensor-upstream-build.log` |
| `lake build CriticalEmbedding.Foundations.Phase1.Check` | 0 | Build completed successfully, 3330 jobs; all 20 new proved leaves elaborated | `Logs/foundations-check-build.log` |
| `lake build` | 0 | Current default entry and its closure built, 2608 jobs | `Logs/whole-snapshot-build.log` |
| `lake env lean CriticalEmbedding.lean` | 0 | Successful independent entry-point elaboration, no stdout | `Logs/public-entry-build.log` |

Lake's job totals include dependency and cached tasks; they are not counts of
newly proved mathematical results. Module-system migration warnings occur in
the existing export, the unchanged target, and the interface probe that imports
Mathlib modules. There were no compilation errors in the completed builds.

The three new source blobs are recorded in `Logs/source-hashes.json`:

| File | Git blob |
|---|---|
| `Interfaces.lean` | `521440384e63d2e3a293a0243aa90bd47596174c` |
| `TensorInterfaces.lean` | `5ec5f4138b381435e822964de9e32b009596fbf7` |
| `Check.lean` | `81a0cfb5bf5313fc1be70f8489dd04c0384d1927` |

## Axioms of actual proved leaves

`Check.lean` requests 22 axiom outputs, 20 for this window's theorem
declarations and two for the imported `inducedMetric_apply` and
`symmetricSquare_finrank`. Independent parsing matched every request to one
compiler result, with no omission or extra target. `dimension_split` and
`vertical_height_room` use `[propext, Quot.sound]`; the other 20 outputs use
`[propext, Classical.choice, Quot.sound]`, with universe annotations where
printed. No nonstandard axiom occurred.

The full signature and axiom output is `Logs/foundations-check-build.log`,
SHA256 `348619b16e06dc0563f8c1025a894704c98893687b1f5cfc175ca04171904b55`.
The probe files contain no `sorry`, `admit`, custom axiom, unsafe declaration,
or `PUnit` replacement. These observations concern the displayed leaves, not
the unproved global existence statement.

## Independent narrow local-source checks

The following exact source files were each compiled, exit 0, using the target
package's pinned Mathlib environment:

```sh
lake env lean --root=/workspace/scratch/17c4b3643eda/vendor/JanetCartan /workspace/scratch/17c4b3643eda/vendor/JanetCartan/JanetCartan/Geometry/IsometricEmbedding/MetricPreservation.lean
lake env lean --root=/workspace/scratch/17c4b3643eda/vendor/JanetCartan /workspace/scratch/17c4b3643eda/vendor/JanetCartan/JanetCartan/Geometry/IsometricEmbedding/CoordinateTransfer/SmoothEmbedding.lean
```

Each file's exact content was then placed in a temporary probe with only
`#print axioms` commands appended. Those probes also exited 0. The four checked
declarations were `JanetCartan.PreservesRiemannianMetric.mfderiv_injective`,
`JanetCartan.exists_smooth_inverse_chart`,
`JanetCartan.isImmersion_of_injective_mfderiv`, and
`JanetCartan.isSmoothEmbedding_of_injective_mfderiv`. All four outputs contain
only `[propext, Classical.choice, Quot.sound]`. The exact output is preserved
in the two `Logs/janet-*-axioms.log` files.

The 6905-project-module import closure of the local existence endpoint was
not rebuilt. That endpoint is not imported by the target. Historical upstream
CI of the older parallelizable endpoint is separately identified in the reuse
inventory, including its different target dimension and complete premises.

## Resource retries and remaining gate

During simultaneous builds in the shared host, a direct single-file check
timed out after 60 seconds (exit 124). Several redundant probes and a planned
additional F04 upstream build were canceled (exit 130). They produced no
source-level diagnostics and are not counted as successful builds. The final
combined `Check` build above completed on the final source blobs after the
window serialized its compiler work.

The additional smooth symmetric-square transport, kernel-chart and projection
modules in the inventory remain source-inspected candidates unless a later
receipt explicitly checks them. A coordinator freeze of the public interfaces
and refined DAG is still required before phase 2 integration. The present
successful default build, independent entry check and foundational axiom
audit do not discharge that gate or the full theorem's release gate.
