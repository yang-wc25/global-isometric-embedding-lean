# B09 quantitative residual tails and the finite observing atlas

This report concerns the ten new sources extending the first published B09
package `dffecdd926d33e462a15c9bd52764ca35ce8d2ea`. Together they give 20
frozen sources and 95 public definitions/theorems. The separately registered
`Transfer/` continuation is excluded. No result here certifies Theorem 1.

## Inputs and source identity

Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and
globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` remain unchanged.
The manuscript remains `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`.

The exact source hashes, byte sizes and Git blob hashes are in
`Logs/continuation-source-scan.json`. The strict DAG runner records every
frozen source before and after its actual compiler process. The independent
reviewer separately checked the production source hashes, full raw transcripts,
requested names and axiom sets in `Logs/continuation-audit-all.json` and
`Logs/continuation-audit-atlas.json`.

All 120 changed files from the first B09 commit to main bc6d492e were copied
and verified as complete Git blobs. The subsequent 470 files to a249026d and
41 files to af9b4fe6 were likewise verified, including all original-owner and
other-batch updates. No existing Lean source, Lake configuration or package
manifest changed in these updates. See `Logs/continuation-main-sync.json`,
`Logs/main-sync-a249.json` and `Logs/main-sync-af9.json`. Publication performs
a fresh current-main comparison rather than assuming that this head remains
unchanged.

Before this publication another 140 files through main 78b81fa5 were copied
and verified against their Git blobs. They affect CompactParametrix and
NewBatch07 only, with no changed existing Lean source. The complete receipt is
`Logs/main-sync-78b.json`.

## Actual strict checks

| Source or batch | Outcome | Archived receipt |
|---|---|---|
| OriginalMetricGramTail | strict exit 0; four actual axiom reports | `Logs/originalmetric-checks-04.json` |
| TargetRestrictedGram | strict exit 0; three actual axiom reports | `Logs/target-restricted-second.json`, `Logs/target-restricted-axioms.json` |
| FiniteAtlasJetLimit and original norm prerequisites | all three actual compiler processes exit 0 | `Logs/atlas-limit-first/receipts.json` |
| CompactObservationAtlas | strict exit 0 | `Logs/compact-observation-atlas-first.json` |
| TensorGramTails | strict exit 0, 10.84 seconds | `Logs/continuation-dag-first/receipts.json` |
| PhysicalTensorJetTails | strict exit 0, 8.08 seconds | same finite DAG receipt |
| OriginalMetricJetTails | strict exit 0, 11.29 seconds | same finite DAG receipt |
| CompactMetricJetLimit | strict exit 0, 8.58 seconds | same finite DAG receipt |
| ContinuationChecks | strict exit 0, 5.92 seconds; 23/23 exact results | same finite DAG receipt and independent audit JSON |
| AtlasLimitChecks | strict exit 0, 2.86 seconds; 18/18 exact results | same finite DAG receipt and independent audit JSON |
| Source/receipt consistency check | exit 0; 20 sources, 95 declarations, 99 results including four reused exports | `Logs/continuation-source-scan.json` |
| Explicit three-entry Lake build and unchanged root | exit 0; 3861 jobs, 144.10 seconds | `Logs/continuation-lake-first/receipts.json` |
| Default Lake build | exit 0; 2608 jobs, 1.86 seconds | same Lake receipt |
| Independent Lake source/log audit | 20/20 source hashes, 99/99 actual named axiom results, both commands exit 0 | `Logs/continuation-lake-audit.json` |

All strict source commands use `-j 1 -DwarningAsError=true` and a fresh Lean
process. The finite six-node DAG held the common build lock from Unix
1796491818.2995653 to 1796491865.8710644. Each source has its own complete log;
the first four of those successful producer logs are empty because they emit
no warnings or messages. The complete independent transcript hashes are:

* ContinuationChecks:
  `ff617a608cb951c6722f9a024ce82363d589d743e9bbb16a2bc48225e8ae4fd2`.
* AtlasLimitChecks:
  `1751537aaa46385a852c64cca68ec0a4669656c3ca40190757bf0c2e16d06d73`.

Every public definition and theorem is covered by a real query. The 20-source
union of dependencies is exactly `propext`, `Classical.choice`, `Quot.sound`.
The four extra queries cover the pinned original norm definitions and estimates.

## Lake verification

The actual explicit command is

```text
lake build CriticalEmbedding.NewBatch09.IndependentChecks
  CriticalEmbedding.NewBatch09.ContinuationChecks
  CriticalEmbedding.NewBatch09.AtlasLimitChecks CriticalEmbedding
```

It is followed by the actual default `lake build` in one finite batch under
the common lock, with `LEAN_NUM_THREADS=1`. The exact unsplit command arrays,
source hashes, queue time, acquisition time, results and raw output hashes are
written by `Verification/verify_lake_continuation.py` to
`Logs/continuation-lake-first/receipts.json`. Both commands finished with exit
code zero, with every frozen source unchanged. The explicit command completed
3861 jobs in 144.10 seconds and the default command 2608 jobs in 1.86 seconds.
The lock was acquired at Unix 1796492694.2798655 and the finite batch finished
at 1796492840.271609. The complete output hashes are
`42b0fef06812f5e382e9bc3c934312499cf6dbf0c1d2023e4850e32c1da4f031`
and `150602ae73b55fd9b25eb260c3550c8c1cb9500e5d4d6452bd6ac34638ac6a9d`.

The independent reviewer matched all 20 source hashes and all 99 actual
`#print axioms` results in the explicit Lake transcript, including their source
file and line locations. The logs contain 137 and 7 warning lines respectively,
including Mathlib module-system migration messages. They are preserved without
filtering. Successful Lake exit codes are not described as warning-free builds;
the separate strict checks have their own actual commands and evidence.

The unchanged default root still imports only the target proposition. Even a
successful default build does not establish the target theorem.

## Preserved failed attempts

The first quantitative jet-tail check needed an explicit finite derivative
order. The next corrected the scalar Tendsto multiplication type and the two
complement-subtype binders. A later long elaboration timed out at one million
heartbeats. Factoring its generic HasSum remainder estimate made it small;
that generic private helper still needed the complete codomain instance in
the fourth check. The public tensor theorem obtains that instance automatically
from real-valued bilinear and multilinear operator spaces. The successful
six-node batch uses the corrected source, without an added completeness
premise on its real inner-product target.

TargetRestrictedGram first encountered a notation-hygiene error. Early original
residual checks exposed a redundant section variable and an unavailable API
name for differentiating a subtraction. Their failed logs remain distinct from
the successful later checks. Preliminary interface-only/regression checks and
a guarded compile that never reached Lean are not counted as successful source
proofs. Any Lean recovery constants appearing in failed logs belong to those
failed attempts; the final source and actual kernel queries contain no such
dependency.

The first package's early three strict checks originally had no dedicated raw
log files. This continuation archives genuine later strict replays of the same
unchanged three sources, each exit 0, in `Logs/core-three-strict.json` and the
three adjacent empty logs. These are later replays, not reconstructed historical
outputs. `Logs/publication-readback-first.json` separately records the first
publication's complete 183/183 immutable-SHA content verification.

## Mathematical scope

The actual reference contributes its row and column to every tail price.
Physical stage l is the augmented square of side l+1. The buffer is common to
every derivative order and has compact closure in the real chart target. The
original metric is independently prescribed, and its common chart pullback
cancels before differentiating the difference of the two residual functions.
One finite source-side cover is selected once, before derivative order and
prefix, and feeds the pinned literal finiteAtlasCjNorm including order zero.

The construction of a single actual Q04 correction satisfying all required
estimates remains upstream. Residual differences tending to zero do not imply
that the limiting residual itself vanishes. Quantitative separation for the
same map must also come from the original construction and endpoint. This
package does not alter those premises, the target dimension, or the quantifier
order of Theorem 1, and does not report a fatal counterexample to the manuscript.
