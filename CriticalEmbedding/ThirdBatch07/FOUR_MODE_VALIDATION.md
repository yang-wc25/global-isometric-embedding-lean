# Validation of the four-mode primitive increment

## Accepted result and exact scope

This increment adds exactly one theorem, `CriticalEmbedding.ThirdBatch07.FourModeResidualJets.exists_fourModePrimitive_native_jetBudget`, to the previously accepted nine-theorem packet. It introduces no new public definition. The current explicit entry point therefore covers ten theorems and the same five definitions, in six producer modules. Full H7 and the exact global Theorem 1 remain open.

The public head was frozen in FOUR_MODE_BLUEPRINT.md at commit 29a7fcdff83d70dd7e03ba4ae4f958b6d0089db0, following Issue #1 claim 7461159344. The accepted producer is 3666 UTF-8 bytes, Git blob 1f52e3685375bfbcdce1cddf498dbeed95188546 and SHA256 7883d14c6d9c87aa15df2c2517495ab57c407dd8873b65c83934c1fc7735174e. Its independent full-signature consumer is 1780 bytes, Git a4d12f656b32b3a80d78992e94743aea982464bf. The combined All and Checks inputs are Git 5c4c5df1650ea53c7f1657f9ac80ba6631cf605d and c063866d87e0a2900923dcff9f65479f54bd5ff7. All four matched before and after the aggregate gate.

## Actual native gates

All executions use the pinned Lean 4.35.0 runtime (revision eb6cafb7290e8bd5f2937522d8d804f58f02bafc), Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679, globalEmbedding 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b and the unchanged original manifest. No Lake configuration, root target or package pin was changed. Native work used the existing /workspace/shared/critical-lean-build.lock, device 65040, inode 934756.

| Gate | Actual outcome | Evidence |
| --- | --- | --- |
| First producer Lake run, session 26470 | exit 1; the proof-local Coeff let alias obstructed pair projections | verification/four-mode-01/first-failed.log and exact first-failed.lean.txt |
| Second producer Lake run, session 69853 | exit 0; 3766 jobs; only the proof-local type abbreviation was changed to a local notation, leaving the complete public head unchanged | verification/four-mode-01/second-build.log and outcomes.json |
| Producer strict Lean, session 8065 | exit 0; actual result collected at 17:21:58 UTC | verification/four-mode-01/producer-strict.log and producer-strict-receipt.json |
| Independent full-head consumer, session 81542 | exit 0; 17:23:01.441865–17:23:59.962513 UTC | FOUR_MODE_NATIVE_REVIEW.md and verification/four-mode-01/independent-receipt.json |
| Explicit All and Checks Lake build, session 89778 | exit 0; 3776 jobs; 18:16:30.475857–18:20:56.118892 UTC | verification/author-ten/lake-build.log and receipt.json |
| Combined strict Checks, same session | exit 0; 18:20:56.119925–18:23:06.906846 UTC | verification/author-ten/Checks-strict.log and receipt.json |

All timestamps in this table are on 2026-12-06. The first and second producer runs and producer strict run did not separately instrument their execution start/end times; the archive does not invent them. The explicit aggregate was queued at 17:25:05.281018 and acquired the existing lock at 18:16:30.474971. Its wait is not presented as compiler execution time. The actual commands are recorded in the receipts; the aggregate runner is preserved in verification/verify-author-ten.py.

The strict invocations use `lake env lean -j1 -DwarningAsError=true`. The aggregate command was `lake build +CriticalEmbedding.ThirdBatch07.All +CriticalEmbedding.ThirdBatch07.Checks`. The strict output contains fifteen actual `#check @` and `#print axioms` results. Each of the five definitions and ten theorems depends exactly on propext, Classical.choice and Quot.sound. Root and the independent auditor separately parsed both complete aggregate logs, matched all names against Checks.lean, and verified the four before/after input hashes. The additional R3 anonymous consumer had already been run independently; no repeat native gate was counted for merely rereading these logs.

The aggregate receipt SHA256 is 1790becf8ae05b2c10be5ab2f1975032ad26edb99b7609d8323b6b6c10e5400c. The Lake log SHA256 is 3a0b1acf9d9cf0d43e489204a4db82f4e19cbf6c1735628ad10d88f03f74be2a. The strict log SHA256 is 4d7781d3a604f9922e667aba87deff491e182dae7e4e2058531846ff1072e77f. A parsed convenience index is verification/author-ten/axioms.json; the original logs are authoritative.

The six accepted producer modules and their actual entry/check consumers contain no sorry, admit, custom axiom, unsafe declaration or native_decide outside comments. An initial archive-preparation text scan matched the English phrase kernel-axiom in a Checks.lean documentation comment. Inspecting that line and removing nested Lean comments from the scan resolved this packaging false positive; no Lean source or proof was edited, and no failed compilation was suppressed. The kernel axiom queries are separate actual checks.

## Reuse and mathematical limits

The result applies to the literal second primitive of the two cosine and two sine coefficient vectors, at the same physical point c+s*y and original terminal phase angle+nativePhase(phi,c,s). It fixes J, the raw price R, the physical phase, compact K and open Omega before H. H is uniform over later centers, positive widths s<=1 and s<=r, physical coefficient fields within the stated grade J+1 budget, native observation domains and offsets. This R3 statement assumes the physical coefficient field is smooth to all orders, as its frozen interface specifies. Later finite-grade velocity interfaces are separate nodes, not a silent strengthening of this accepted statement.

The proof imports the existing FourierMeanDebit, PeriodicNativeJets and NativeAccelerationJets and directly applies the existing periodic native field ceiling. The true elected coefficients, their physical budgets, normal transport and identification with the paper's actual character remain inputs supplied by the geometric owners. This is not a construction of the whole main packet, its slow mean, its old-background linear cancellation, a terminal shape estimate, or the full H7 bound.

The first nine-theorem packet and its 38-file FIRST_PACKET_MANIFEST.json remain the immutable historical snapshot at commit 5879de3d8708276d4784e2b01da7ad072e67594d. Their five producer sources and old independent consumers are unchanged. The current All and Checks deliberately add R3 and are covered by the new increment manifest. The unchanged default root target was actually built in the first packet (2608 jobs); it still imports only the target proposition and does not certify Theorem 1. It was not rerun merely to add a duplicate default-target result.

The archive also records the byte-verified relocation of this checkout's own build directory to /tmp/c07-d347d43f4c1d-native-objects under the same lock: 304 files, 118533631 bytes, identical hashes before removing this checkout's old copy. No foreign source, output, lock or process was changed. Lake's source-status notices originate from the already verified pinned package views; the strict Lean sources themselves produced no warning or error.

## Later nodes and publication discipline

Q1, R4, Q2, R5 and Q3 have their own published phase-one blueprints and unchanged complete heads. Their proof candidates and independent consumers are excluded from this code release and from the accepted count. Actual Q2 acceptance/main provenance remains a prerequisite for Q3; actual R4 acceptance/main provenance remains a prerequisite for R5. Compact readback receipts for those already published plans and the first packet accompany this increment and do not assert additional native results.

Only CriticalEmbedding/ThirdBatch07 paths are published. The original Installation/NewBatch07 owners, other windows, root controls, Lake files and pins are preserved. Root updates actual latest main with expected_sha and force=false, then reads back every published file in full; the existing independent reviewer separately checks the canonical source, interface and evidence records. Publication, partial compilation and this tenth theorem are not stopping conditions. The same three direct agents continue the original task.
