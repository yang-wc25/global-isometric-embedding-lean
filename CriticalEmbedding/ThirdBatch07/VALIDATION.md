# Native validation of the first nine C07 theorems

This record covers exactly five producer modules, nine theorems, five definitions, the two complete-signature consumers and All/Checks. It does not cover the subsequent FourModeResidualJets candidate or assert global Theorem 1.

## Environment and exact sources

Lean 4.35.0 uses revision eb6cafb7290e8bd5f2937522d8d804f58f02bafc; Lake is 5.0.0-src. Mathlib remains at 56a005855ea17e0b0958f73ec801ae140b0a1679 and globalEmbedding at 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b. All ten package HEADs matched the manifest. Project imports were restored by exact published Git blob. Existing shared tools and caches were reused under the existing lock.

Source aliases produce Lake repository-status notices. Those notices do not change the verified source bytes or the strict Lean outcome. Existing upstream module-system warnings are retained in raw logs. The final C07 producers have no source warnings.

The source baseline was d168aac74c00c613596481203a011b8d9bff09c8. Intervening main changes did not modify the imported source, root controls or fixed configuration. Command receipts record actual executables, cwd, timestamps, exit codes and before/after source hashes.

## Successful native commands

| Record | Actual scope | Exit | Evidence |
|---|---|---:|---|
| Author seven | Checks build; strict TerminalMixedGram, MixedGramJets, MixedGramTensor, PhysicalMixedGram and the original Checks | All 0 | [receipt](verification/author-seven/receipt.json) and per-command raw logs. |
| First transported vector | Explicit TransportedResidualGram build, 3767 jobs | 0 | [raw log](verification/transport-first.log). |
| Author nine: explicit | All and Checks build, 3770 jobs | 0 | [raw log](verification/author-nine/explicit.log). |
| Author nine: default | Default lake build, 2608 jobs | 0 | [raw log](verification/author-nine/default.log); the root still only defines the target proposition. |
| Author nine: strict | TransportedResidualGram, All and Checks | All 0 | [receipt](verification/author-nine/receipt.json) and per-command raw logs. |
| Independent seven | Complete frozen types, seven anonymous consumers and seven axiom queries | 0 | [receipt](verification/independent-seven/receipt.json), 16:52:54–16:53:07 UTC. |
| Independent two | Complete frozen types, two anonymous consumers and two axiom queries | 0 | [receipt](verification/independent-transport/receipt.json), 16:55:49–16:55:55 UTC. |

The strict command is lake env lean -j1 -DwarningAsError=true followed by the source path. The explicit build is lake build CriticalEmbedding.ThirdBatch07.All CriticalEmbedding.ThirdBatch07.Checks --fail-fast. The first four strict producers ran at 16:49:36–16:50:02 UTC; the transported-vector producer at 16:55:34–16:55:41 UTC. Source hashes remained unchanged across acceptance runs. Previously verified unchanged producer sources were not retested merely to inflate the count.

## Actual types and kernel axioms

Checks contains an explicit #check @ and #print axioms for all fourteen public names. Its [strict raw output](verification/author-nine/Checks.log) gives all full types and only propext, Classical.choice and Quot.sound for every name. The reviewer separately consumed all nine full frozen signatures, supplying every argument, and performed nine fresh type/axiom queries. [C_NATIVE_REVIEW](C_NATIVE_REVIEW.md) records exact raw log digests and producer/consumer identities.

The canonical files have no sorry, admit, custom axiom, unsafe proof or native_decide. The actual kernel reports contain no sorryAx or project-specific axiom. This claim covers this packet and its transitive proof dependencies, not every unrelated repository file.

## Earlier attempts and corrections

Raw earlier attempts are kept in [native-seven-01](verification/native-seven-01); [outcomes.json](verification/native-seven-01/outcomes.json) records exact exit codes and source identities.

1. terminal-first.log exited 1: row_ordered_cross left an additive commutativity goal. Adding abel changed only its proof body.
2. c07-first-complete.log exited 1: the sparse checkout lacked the published NativeResidual source. Its exact blob 780e21b19e9b278da7e7bb15555e6c6503db21dd was restored. These bad imports were not failures of the tensor theorem's proof body.
3. c07-second-complete.log exited 0 for the first seven theorems, but two redundant ring tails produced six linter messages. That source is recorded as 8875893997dfa7bcc4f2d25579d4b7518043d23a. Removing only those tails gave accepted strict source 85b32e0a9a040af9128de9704b616c77552513f4.
4. Three earlier upstream builds were interrupted by this coordinator with exit 130 while recovering the precise cache. They are not counted as successful builds or mathematical failures. The narrow official cache retrievals exited 0. No other team's process was stopped.

The exact earlier Checks source is retained as [Checks.before_transport.lean.txt](verification/native-seven-01/Checks.before_transport.lean.txt). The current Checks adds the two transported-vector names; the historical receipt is not silently associated with changed text.

## Scope and open obligations

Every conclusion concerns actual position maps. No final Gram estimate is assumed. Common-buffer support orthogonality is explicit; the price retains t and t², the true donor scaling μ/(2C) and normalization by μ². The full tensor estimate first derives regularity from the original maps, then applies the existing uniform-unit-slot theorem. The physical result uses the same affine pullback and paid old widths. The vector result derives basis-column prices from raw vector/operator data and pays all d coordinates.

Actual elected fields, global overlap compatibility, physical budgets and uniform prices are still needed. The main self-Gram and the background linear term remain. In particular, a tangent position of size μ² can have an order-one linear interaction with the background after division by μ². Full H7, installation, correction, convergence and the prescribed-metric Theorem 1 remain open.
