# Foundations build receipt

## Scope and fixed inputs

This receipt certifies the phase 1 statement and foundational leaves below.
There is no theorem proving `CriticalEmbedding.PrescribedMetricTarget` in this
package. In particular the successful default build does not certify existence
of the nonempty global witness.

- Target baseline: `349ac48fa159f454cdab696d10c332cbfcc2e09e`, then synchronized
  with `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed` before the first publication.
  The first publication is `88a480c880f0e77c33557b1231b2a0d4f98f9d0a`.
  The following main, `7c99b985a69323ae05c52f1eee903bcb1fd18e6b`, adds the
  Convergence review package. All 22 changed files were fetched and verified
  against their Git blobs before the present follow-up.
  Main `be6b16f83b173e95ffd2b25a2a9f6f7817352429` then added 30 Reference
  files; those were also fetched and individually blob-verified unchanged.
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

The following follow-up closes the canceled upstream build and checks three
new local projection leaves. A coordinator freeze of the public interfaces
and refined DAG is still required before phase 2 integration. Successful
default builds and foundational axiom audits do not discharge that gate or
the full theorem's release gate.

## First publication: readback and independent recompile

The first commit changed only 20 files below the claimed Foundations path.
It was based on the freshly read main at `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed`
and published with that exact expected SHA and `force=false`. Every published
file was read back from commit `88a480c880f0e77c33557b1231b2a0d4f98f9d0a`;
all full contents and all Git blob hashes matched the checked local files.
`Logs/published-readback-88a480c8.json` records the 20 matches and the following
postpublication commands.

| Postpublication command | Exit | Evidence |
|---|---:|---|
| `lake build` | 0 | `Logs/postpublish-whole-build.log`, 2608 jobs |
| `lake env lean CriticalEmbedding.lean` | 0 | `Logs/postpublish-public-entry.log`, successful with no stdout |
| `lake env lean CriticalEmbedding/Foundations/Phase1/Check.lean` | 0 | `Logs/postpublish-axioms.log`, all 22 requested outputs |

## F04: fixed models, actual kernels and overlap identities

After the resource-contention cancellations, the four narrow upstream modules
were built successfully, exit 0, with 2845 jobs:

```sh
lake build GlobalEmbedding.Paper.SmoothSymmetricSquareTransport GlobalEmbedding.Paper.SmoothFrameNormalProjection GlobalEmbedding.Paper.SupportedKernelRadicalClosed GlobalEmbedding.Paper.SupportedKernelBlockChart
```

`Logs/f04-upstream-build.log` has SHA256
`bb21fa277fd627160bd272cb91caf32737261b76f4626ce3f5414ad83004b54d`.
The separate upstream signature/axiom check is retained as
`Logs/f04-upstream-axioms.log`; all seven requested declarations use precisely
the three standard axioms. The exact pinned source blobs and declaration
premises are in the reuse inventory. The additional two Mathlib cache objects
were obtained successfully; the cache receipt is `Logs/f04-cache.log`.

The final `lake build CriticalEmbedding.Foundations.Phase1.UpstreamChecks`
also exited 0, completing 2848 jobs. Its log is
`Logs/f04-projection-check.log`, SHA256
`9c4d860e446f3f211d007f086cb8905db9db75d9b8e3583f3aca84ca39fe97d0`.
`Logs/f04-command-results.json` records both commands, exit codes and digests.
The final projection source blob is
`322e090c61218628b4bc96b59eb63418ce9b12d0`, and the corresponding check source
blob is `3fe5612c0b531b65d6d38dd2a82b929d3c16096b`.

Filtering the compiler output by the issuing `UpstreamChecks` module accounts
for exactly ten requested axiom reports: seven upstream declarations and
these three new theorem declarations:

- `contDiffOn_kernel_starProjection`: smooth surjective rows give a smooth
  family of the actual kernel orthogonal projections in fixed real Hilbert
  models, on the specified parameter set and at the same regularity order.
- `map_kernel_of_intertwining`: the actual row-intertwining equation and an
  injective change of row values identify the two kernels.
- `kernel_starProjection_intertwines`: an isometric change of stress model
  identifies their actual orthogonal projections pointwise. This identity
  does not require either row map to be onto.

All ten reports contain exactly `propext`, `Classical.choice` and `Quot.sound`.
The earlier 20 checked leaves and these three make 23 proved foundational
leaves. The generic hypotheses of these local tools are not new hypotheses
on Theorem 1: the eventual geometric application must prove them for its
actual rows, chosen fiber metric and local identifications. In particular an
arbitrary raw tangent chart change is not asserted to be an isometry.

## F04: actual smooth ambient stress bundle core

The next isolated construction applies `symmetricSquareMapL` to the real
transition operators of `tangentBundleCore I M`. It inherits the tangent
atlas, its chart domains and its preferred index at each point. The
transition identity and composition laws are proved on the required
overlaps. This gives an actual `VectorBundleCore`; Mathlib constructs its
total-space topology from those transitions. The carrier identification
with `SymmetricSquare (TangentSpace I x)` is not used as a global
trivialization. The pure-product chart formula checks both actual tangent
coordinate changes.

| Command | Exit | Result and log |
|---|---:|---|
| `lake build CriticalEmbedding.Foundations.Phase1.StressBundleCore` | 0 | 2851 jobs, `Logs/stress-bundle-core-build.log` |
| `lake build CriticalEmbedding.Foundations.Phase1.BundleChecks` | 0 | 2852 jobs, `Logs/stress-bundle-axioms.log` |

The corresponding SHA256 digests are
`05a4e5592595ecab9404e18c8ab637f44e9dcd270d17b848f141417619bc7d44`
and `934d1ed30741fc68c155db22e4695a5d9f6af1267b656f1bec99a60ca657af33`.
`Logs/stress-bundle-command-results.json` records the actual commands,
exit codes and digests. Source blobs are
`99d1246f33a880fc60ba132815137b67f0d37ba5` for `StressBundleCore.lean` and
`b438ea6c32910e6e3b8133711860df21e4f7ea98` for `BundleChecks.lean`.

The six selected axiom reports all contain exactly the three standard
axioms. They cover three data definitions (`symmetricSquareCore`,
`stressBundleCore`, `stressFiberEquiv`) and three theorem declarations
(`symmetricSquareCore_isContMDiff`, `stressBundleCore_isContMDiff`,
`stressBundleCore_localTriv_product`). The former contain checked core
construction data and proofs of the transition laws; they are counted
separately from the theorem declarations.

The package now has 26 proved foundational theorems and these three audited
core data declarations. Together with nine selected upstream declarations,
the three check files issue 38 axiom requests. There is still no declaration
proving the global embedding target. The first outstanding F04 construction
is a selected smooth positive fiber metric and its dual; choosing the metric
induced by `g` is permitted but is not an extra premise of Theorem 1. The
actual row maps, their ranks, kernel subbundles and derivative estimates
remain to be supplied in the reviewed geometric interfaces. No global bundle
instances or shared public imports were installed by this isolated probe.

## Complete main snapshot before the second publication

The final full-tree synchronization used main
`c299e54707b63d5bfbba31b79ceec759b50e8ce1`, tree
`641f5465d6679376031fdeb774ea16326050db01`. The recursive Git tree was
untruncated and contained 299 blobs. All 278 files outside Foundations were
matched byte-for-byte by Git blob against this main, including intervening
work from the other numbered windows. The other 21 published files comprise
the unchanged target and this window's first package; the six locally
modified documents are the known follow-up changes. The new coordinator
review and corrected root reuse inventory were read. The root DAG remains
`frozen=false`. `Logs/followup-main-sync.json` records this snapshot.

Against that complete snapshot, the actual serial commands `lake build`,
`lake env lean -j 1 CriticalEmbedding.lean`, and the explicit Lake build of
all three Foundations check modules each exited 0. Full logs are
`Logs/followup-main-build.log`, `Logs/followup-public-entry.log`, and
`Logs/followup-all-checks-build.log`. Exact commands and SHA256 digests are
in `Logs/followup-final-command-results.json`. The last command explicitly
includes all seven Phase1 Lean files through their three check modules;
the default build still checks only the shared public entry closure.

`Logs/followup-axiom-audit.json` independently matches all 38 requested
declarations to their outputs and checks the standard axiom whitelist.
It also matches every one of the 26 local theorem names to a selected
axiom request. `Logs/followup-source-hashes.json` records all seven source
blobs. The direct source scan found no `sorry`, `admit`, custom axiom,
unsafe declaration or `PUnit` substitution in these files.

Main advanced once more during preparation, to
`e7f7a1e51b8e610cd378ba5a087f6c7deb6ecb23`. The 89 additional or changed
unowned files were fetched and all unowned files rechecked against its full
Git tree; see `Logs/followup-rebased-sync.json`. The unchanged public entry
and all three Foundations check modules were then built together, exit 0,
with the exact command and digest in `Logs/followup-rebased-results.json`
and raw output in `Logs/followup-rebased-build.log`. This preserved every
other window's intervening publication. The root DAG is still unfrozen.
