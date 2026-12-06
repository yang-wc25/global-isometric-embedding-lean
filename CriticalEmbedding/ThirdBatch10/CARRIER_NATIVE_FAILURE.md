# N02 first native failure and continuing integration

This is an evidence update for the existing TB10.N02 claim, not a new mathematical claim or an accepted N02 source release. N01 remains the one natively accepted public theorem in this window. The manuscript's Theorem 1 remains OPEN.

## Actual first run

The `n02-author-01` run used the source baseline recorded in its original specification, `6463e385cfec563cb4ae0581fdaf0ec5fbe251ba`. Its new local producer and consumer were not claimed to have been published at that baseline. It queued at 17:37:58 UTC on 2026-12-06, acquired the existing two shared locks at 18:35:16, and executed the following commands:

| Actual command | Start–finish UTC | Exit |
| --- | --- | --- |
| `lake env <pinned Mathlib cache binary> get Mathlib.Analysis.SpecialFunctions.ExpDeriv` | 18:35:17–18:35:29 | 0 |
| `lake build CriticalEmbedding.ThirdBatch10.IntegerCarrierChecks` | 18:35:29–18:35:47 | 1 |

The producer dependency failed. The first target log contains six errors, at two constant-complex-multiplication conversions and four uses of the same incorrectly shaped differentiability-order fact. No successful N02 consumer compilation or axiom-query result followed in this run. Cache retrieval is not a theorem check.

`verification/carrier-native01/original-records.json` contains every byte of the preserved failed state: 23 frozen source/control/query inputs, the original runner and specification, the completed receipt, both raw command logs, and the original snapshot manifest. These are 29 archived files with 119552 original bytes. The archive is 133497 bytes, Git blob `8a08e4990ecb45410a3c03fdbb6c6de40d60e61b`, SHA-256 `7e35f6f61d492d12ab69a5a31b68915eb1aa20c32945d85dc94560290f85dcaf`. Its adjacent manifest gives the exact identities of all archived files. Paths within the archive describe the recorded local run; they do not modify another owner's repository paths.

The receipt actually checks that all 23 inputs were unchanged across execution and that all ten dependency HEADs matched the pinned manifest with tracked-clean source worktrees. Lean was 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Lake was 5.0.0-src+eb6cafb. The raw log preserves the resolved runtime path and actual command lines.

## Minimal repair, still subject to native acceptance

After preserving that complete failed snapshot, the producer was changed from 5865 bytes (Git `b418c5d57fb756cf906321db47683623e83242ca`) to 5752 bytes (Git `a37c7b0978e710ce6af9c4ce8e98c7d459ec9cb0`). Two applications now use the existing `HasFDerivAt.const_mul` API, which directly returns the required pointwise product; the common order fact now states that the finite order `k+1` is nonzero, exactly as required by the fixed `ContDiffAt.differentiableAt` interface. The complete 899-byte public header remains unchanged. The independent failure-and-repair review is archived separately.

`verification/carrier-native01/repaired-producer.lean.txt` preserves this candidate as evidence, not as an accepted canonical module. The old failed source remains intact inside `original-records.json`. The revised producer needs its own actual successful target, fresh source compilation, independent full-type and transitive-axiom queries, and recorded input checks.

The existing second native operation, `n02-author-02` / session 63362, was submitted at 18:39:43 UTC. It freezes 26 inputs, adding the original-occurrence consumer J6c and its exact independent replay. At the dated preparation observation recorded in `verification/carrier-native01/second-run-observation.json`, it had not acquired the locks, `native_started=false`, and `commands=[]`. This historical observation asserts no later outcome. No duplicate native queue was opened.

The J6d segment specification was published at `264cc9b4dc6171cd0332f5a6f3156660951dca20` and completely read back by root and the independent reviewer before its proof body was written. Its 3169-byte source and 4316-byte independent replay are local, statically reviewed candidates. They are not inputs to session 63362 and require a subsequent native gate. This update does not add any canonical Lean source or count any N02 declaration as accepted.

## Reuse and exact remaining obligations

The accompanying reviews connect the existing interfaces without adding duplicate public wrappers. The occurrence product must agree with the canonical exponential as a function on an ambient neighborhood before transporting its full derivative field or higher jets. Equality only on a segment is insufficient for an ambient Fréchet derivative. J6d itself differentiates the literal canonical carrier, and its Hessian hypothesis covers every point of the segment.

The actual real stress map is linear in the covector slot, while its stress fibre and selected frame may depend on the material point. The typed handoff and determinant review retain those changes and the correct operator-norm comparison; they do not manufacture the physical response word or the required uniform bounds.

On the sampling side, the manuscript's Schur opening can preserve the ratio derivative in a marked left/right two-plane family. The C1-opening review distinguishes this family from a single unmarked spectral function at the high-corank node. It gives explicit smooth kernel lifts using the fixed complementary pivot, without dividing by the opening parameter. Existing P04/B06 declarations provide intermediate lifts, root continuation and a whole-interval derivative bound; the actual installed pencil, same branch and sampling-chart identities remain the original owner's obligations.

The measure handoff uses existing measure monotonicity and N01 to transport an actual source domination on an outer product box to a domination of the same scalar pushforward. Finite covering boxes may overlap when only an upper bound is needed. It retains the distinction between almost-everywhere equality, which transports measures, and neighborhood equality, which transports ambient derivatives. No SFinite assumption on the transverse measure is silently added.

The finite-return exponent review checks simultaneous strict inequalities conditional on the paper's stated upstream estimates. It is mathematical review, not Lean acceptance or a construction of the missing geometric witnesses. The source-acceptance matrix retains the full target quantifiers, the exact critical dimension, and the requirement that metric equality and embedding use one and the same map.

All earlier manifests remain historical to their recorded immutable commits. The original three direct roles continue; the public DAG, original claims, root entry, Lake configuration and every foreign module are unchanged by this evidence update.
