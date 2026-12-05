# Independent readback of the cutoff and grid estimates

The published commit `65098f81cc11a8cfa7ca03aca12137fb846bb605` has parent `c3d6c9fa51784459d99e52f9c9dc6fd025bea538` and tree `7747c9743ff6a2816c7163c43b859406fe8d4ab6`. GitHub reports one commit ahead and zero behind the parent. Its 118 added or modified paths exactly match the allowlist. I recomputed byte counts, SHA-256 and Git blob hashes for all 118 downloaded files, totaling 1,594,213 bytes. They include twelve Lean files. The independent report describing their proofs and twelve mathematical examples retains SHA-256 `9dc64b2c1fee47bd017c587f1ea478539d708f620c7711779e75a1159bd53a8b`.

The isolated source snapshot has 1,434 files, 1,083 Lean sources and 9,346,348 bytes. Its file sizes, Git blob hashes and SHA-256 digests were checked from the snapshot on disk. For all nine commands I verified that the raw log has the SHA-256 in the receipt, that the process exited zero and that the verifier recorded matching source hashes before and after the process. All ten package HEADs matched their pins before and after the replay.

| Gate | Seconds | Verified output |
|---|---:|---|
| Pinned Lean version | 0.101 | Lean 4.35.0 |
| Explicit Lake targets | 440.969 | 3,988 jobs |
| Default Lake target | 2.582 | 2,608 jobs |
| Strict covector checks | 4.826 | 7 declarations |
| Strict grid checks | 3.647 | 4 declarations |
| Strict supported-forcing checks | 3.510 | 2 declarations |
| Strict observation cutoff check | 2.803 | 1 declaration |
| Strict half-Hermitian cutoff check | 3.073 | 1 declaration |
| Strict public entry | 1.876 | Public source elaborated |

The five independent axiom logs match the names and order of the immutable sources and cover 15 distinct declarations. Every closure contains exactly `propext`, `Classical.choice` and `Quot.sound`. The final zero-exit receipt has SHA-256 `4123072294f92a4f14e84b2e26f222d0baffcbee249685cc792b9244a01cfc21` and completion time 20:18:50 UTC on December 5, 2026. These results certify the cutoff and grid estimates. The global prescribed-metric embedding theorem remains open.
