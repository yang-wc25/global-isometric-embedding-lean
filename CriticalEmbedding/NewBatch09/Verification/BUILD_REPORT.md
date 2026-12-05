# B09 first-package verification

This report applies to the ten frozen Lean sources in `Logs/source-scan.json`.
It does not include continuation drafts and does not certify Theorem 1.

## Fixed inputs

* Initial target main: `a862fc21c96dc7041e485a5c4f620df6d0a19391`.
* Synchronized main for the explicit package build:
  `6cfacc55d54803ceacdced0d56c8413a591d3cc0`.
  Its 76 added files were read into the local checkout and each complete byte
  sequence checked against the corresponding Git blob. No existing import,
  lakefile, manifest or public entry point changed in that update.
* Lean 4.35.0, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
* Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
* globalEmbedding export `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.
* Manuscript commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
  full TeX file Git blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`.

The frozen package consists of BilinearSeries, GramOperators, ChartGramSeries,
PhysicalGramSeries, RectangularLimits, TensorGramSeries,
FullPhysicalGramSeries, NativePhysicalGramSeries, SymmetricGramSeries,
and IndependentChecks. The JSON source manifest gives exact SHA256 and Git
blob SHA1 values; no compiler objects are published as proof sources.

## Actual commands and outcomes

| Verification | Actual result | Complete evidence |
|---|---|---|
| Pinned direct source checks, `lean -j 1 -DwarningAsError=true` | All ten frozen sources passed during development | Per-module/direct receipts under Logs where archived; earliest three checks remained in the original tool output |
| Independent complete `IndependentChecks.lean`, in a new Lean process | exit 0, 6.38 seconds | `Logs/b09-independent-full.json` and `.log` |
| `lake build` | exit 0; 2608 jobs | `Logs/default-lake-first.json` and `.log` |
| `lake build CriticalEmbedding.NewBatch09.IndependentChecks CriticalEmbedding` | exit 0; 3045 jobs | `Logs/explicit-lake-first.json` and `.log` |
| `python CriticalEmbedding/NewBatch09/Verification/validate_sources.py` | exit 0; 58 public declarations and 58 corresponding axiom results | `Logs/source-scan.json` |

The explicit Lake build ran with `LEAN_NUM_THREADS=1` while holding the common
`/workspace/shared/critical-lean-build.lock`. The package-level strict source
checks are distinct from the Lake build: some unchanged imported legacy files
emit migration warnings about Mathlib's module system during Lake builds.
Those warnings are included in the complete logs and are not silently removed.
The proof agent's earliest successful strict checks of BilinearSeries,
GramOperators and SymmetricGramSeries had their output captured by the actual
tool calls but did not write separate log files. The archived independent
complete check records those exact three source hashes and their real kernel
axiom queries; the explicit Lake log separately records their compilation.
Ordinary dependency receipts are not relabeled as those missing strict logs.

Before publication, main advanced to `fd305bfd033c7263af928a9a93cc68c01304e10d`.
All 258 changed paths were synchronized and their complete Git blobs verified;
none changed an existing Lean source, Lake configuration, manifest, or this
package's imports. `Logs/prepublication-base.json` records that comparison.
The publication parent may advance again; any further synchronization and
full readback are recorded separately instead of rewriting past build inputs.

The independent complete output SHA256 is
`ff5eb875b1307e8a4bf2e30dc42c3e2c560babd930241b52a730a4d671389214`.
The explicit Lake output SHA256 is
`3c588e6557e4f49e5903461b1dc8da7fbfb8d756ebfddddf97e89503c35a682d`.

## Kernel axiom queries and lexical checks

The independent entry point actually executes all 58 `#print axioms` requests.
Its result for `withReference` has no axioms. The union over every queried
public definition and theorem is exactly:

```text
propext
Classical.choice
Quot.sound
```

Every public declaration in the ten-file manifest has a query, and every query
has a complete matching result. The source scan removes comments, finds no
`sorry`, `admit`, `sorryAx`, `axiom`, `opaque` or `constant` declaration tokens,
and records each complete source hash. This lexical scan is only a supplement;
the real compiler, imported definitions, and kernel axiom output are the
substantive proof evidence.

## Preserved failures and corrections

The dependency bootstrap first failed because a partial local namespace
shadowed the read-only cached namespace. The corrected local output tree merges
cached artifacts as file links and unlinks any output link before compiling
that module locally. The first failed dependency receipt and complete output
remain under `Logs/dependencies-first/`; the successful recovery is separate.

The first rectangular uniform-limit proof referred to an unavailable API name.
It was replaced by the direct entourage/filter argument and passed a new strict
check. The first tensor module required explicitly exposing the lambda beneath
`chartGramTensor` before rewriting iterated derivatives; the separate second
receipt records the successful compilation. The physical-prefix development
also preserved its failed elaboration logs before the successful final source.

The first lexical coverage parser counted only nonempty axiom lists and thus
missed `withReference`'s explicit no-axioms result. That parser result is retained
in `Logs/source-scan-attempt01.json`; the corrected parser handles both output
forms. It did not expose a Lean proof failure.

## Scope and remaining obligations

The local statements use the actual derivative operators of the specified
reference and increment sequence, the full bilinear tensor operator norm, every
ordered pair, and real finite physical prefixes. All derivative orders share
one chosen chart buffer. The native bridge retains the original material chart,
actual global maps, and the scale factor `(s * μ) * (s⁻¹)^k`.

The theorem signatures explicitly consume the finite-block estimates that have
not yet been produced unconditionally by the original Q04 construction. They
do not infer that the prescribed residual is zero from Gram summability alone,
and do not infer global injectivity from a limit of embeddings without retained
separation. The public root still defines the target proposition only. No
complete main theorem, no final theorem-level axiom audit, and no fatal
counterexample to the manuscript are claimed. The next registered GS3 nodes
continue in the same namespace after publication.
