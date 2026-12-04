# Correction publication and readback receipt

This is a Phase 1 verification receipt. The global prescribed-metric embedding theorem and the finite correction theorem Q04 remain unproved.

## Published source and scope

- Source commit: [`3afe2d784193f840f0797db830a23dc56455ca81`](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/3afe2d784193f840f0797db830a23dc56455ca81).
- Parent was the freshly synchronized main `7c99b985a69323ae05c52f1eee903bcb1fd18e6b`.
- The main update supplied that exact `expected_sha` and `force=false`; the service returned success.
- The commit changed exactly 21 files, all in `CriticalEmbedding/Correction/`. Comparison of the complete trees found no other changed path.
- All 21 files were subsequently fetched at the immutable source commit. Each complete content and Git blob identity matched the submitted source. The local files were checked again against those returned blobs before compilation. See [publication-readback.json](validation/publication-readback.json).

## Actual commands after publication

Each command ran sequentially with `LEAN_NUM_THREADS=1` under the unchanged pinned manifest and Lean 4.35.0. These are completed commands, not planned checks.

| Command | Actual result | Complete log |
|---|---|---|
| `lake build` | Exit 0, 2608 jobs. The default entry imports the existing target definition. | [postpublication-lake-build.log](validation/postpublication-lake-build.log) |
| `lake env lean -j 1 CriticalEmbedding.lean` | Exit 0. This checks the unchanged public entry and does not prove the target proposition. | [postpublication-entry.log](validation/postpublication-entry.log) |
| `lake env lean -j 1 CriticalEmbedding/Correction/Phase1/InterfaceChecks.lean` | Exit 0; nine existing theorem declarations and their transitive axiom reports rechecked. | [postpublication-interface.log](validation/postpublication-interface.log) |
| `lake env lean -j 1 CriticalEmbedding/Correction/Phase1/AlgebraChecks.lean` | Exit 0; both owned algebraic proofs rechecked. | [postpublication-algebra.log](validation/postpublication-algebra.log) |

All eleven selected theorem-level axiom reports contain exactly `propext`, `Classical.choice`, and `Quot.sound`. They concern the two actual algebraic lemmas and nine existing reusable theorems; none is a claim about the unproved global theorem.

| Owned Lean file | Git blob | SHA-256 |
|---|---|---|
| `AlgebraChecks.lean` | `8133d106ce8082dc4baf8ecd696983fc1487371c` | `3293396784382196b9bf2be067d0b1bd9ed329f460dba0592b1352e47d74ad4c` |
| `InterfaceChecks.lean` | `74df34ea56c3af911e74a726a8a879e7b31f7557` | `94e49e031775a38e75c86f976ba7a036419db7bff33c5b50d31d307ab80b3ac0` |

The source-token scan found no `sorry`, `admit`, or custom `axiom` declaration in either owned Lean file. This is supplementary to, and weaker than, the recorded theorem-level kernel checks. See [owned-source-scan.json](validation/owned-source-scan.json).

## Receipt update and final candidate refinements

Before preparing this receipt update, main advanced to `03a4ae9d9160d9e47416e9fc4813452f474171df`. Its 42 added Stress files were fetched at that commit, verified against their Git blobs and synchronized without editing them. The unchanged default build then completed again with exit 0 and 2608 jobs; see [receipt-parent-build.log](validation/receipt-parent-build.log).

Main subsequently advanced to `ad2fb41de8064a1d616b522da573d1b0b495a679`. All 54 new Reference/Installation files were likewise fetched and blob-verified before the receipt commit. The rebuilt default target again exited 0 with 2608 jobs; see [receipt-parent-ad2fb41d.log](validation/receipt-parent-ad2fb41d.log). Both synchronization steps retain other owners' exact source bytes.


Final receipt synchronization used main `cd3d8708ff71209c1eb1585d19737c0830de69c7`. Its 113 newly changed files were fetched and blob-verified. `LEAN_NUM_THREADS=1 lake build` completed with exit 0; see [receipt-parent-cd3d8708.log](validation/receipt-parent-cd3d8708.log). The receipt update changes only owned documentation and logs; both Lean blobs remain those of the published source commit.

The receipt update preserves both owned Lean blobs above. It stores the postpublication logs and refines the unproved blueprint contracts: the finite-polynomial leaf explicitly assumes `m > 0`, provides a smooth-family route through a finite-dimensional Gram right inverse, and supplies one jet family before quantifying over all material/angle marks. These corrections are required by parameter differentiation in TeX 2748 and 2779–2782. They add no theorem, axiom, shared interface or dependency package.

The reviewed subgraph has 22 intermediate nodes and 16 analytic leaves, with 86 internal and 19 external predecessor edges. The JSON and blueprint node sets match and the graph is acyclic. The finite polynomial branch is kept separate from the infinite-condition-(A) Schwartz branch. Neither branch is asserted to be complete.

## Remaining release gate

`COORDINATION.md` still requires coordinator approval before shared Phase 2 integration, and the root `dag.json` is still unfrozen. Required producers include the actual geometric input class and the two-row physical-Schwartz inverse, followed by simultaneous sampling, the global mean and the same-displacement finite estimate. The root target continues to quantify an absolute dimension threshold before the arbitrary closed manifold and independently prescribed metric. No parallelizable, orientable, connected, local or extra-dimension substitute has been accepted here.

## Subsequent coordinator-requested transfer check

After the receipt commit `597f92354a6b87351ebf1dbcca299c3e05ab342f`, the coordinator requested concrete same-map and scale alignment. The independent final verification of that receipt is now also retained at [final-receipt-597f9235.log](validation/final-receipt-597f9235.log); all four commands exited 0.

The follow-on `TransferChecks.lean` supplies two additional whole-tensor transfer proofs, with the exact final source hash and chronological build results in [BUILD_STATUS.md](BUILD_STATUS.md), [transfer-checks.log](validation/transfer-checks.log) and [transfer-independent.log](validation/transfer-independent.log). Both earlier Lean files remain unchanged. This extension is Phase 1 interface verification and does not freeze the public graph or prove the finite solver. Its publication/readback and final recompilation are reported in Issue #1 alongside the immutable commit.

The actual-transfer extension was synchronized with main `5d1613e973d518390a12ff9bbf1e6f24a8d3ff58`: 138 newly changed files were fetched and verified before materialization. The default build then exited 0; see [transfer-parent-5d1613e9.log](validation/transfer-parent-5d1613e9.log). The explicit TransferChecks target independently built successfully (3194 jobs), and the strict direct Lean recheck also exited 0.
