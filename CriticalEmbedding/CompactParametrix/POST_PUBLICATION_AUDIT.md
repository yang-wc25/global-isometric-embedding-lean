# Independent verification of the first published packet

Commit `719f2457637a27fa6349e88506932c879bfba1e3` has a successful post-publication build of the two public consumer modules and the project's default entry. The build log carries the earlier queue label `prepublication01`. Its recorded start was 2026-12-05 16:55:32.916103 UTC, after the readback source bytes had been installed.

| Check | Independent result |
| --- | --- |
| Commit readback | Compared all 50 texts in the preserved publication payload with the same 50 paths in `READBACK_PACKET1.json`. Recomputed the SHA-256 digest and the Git blob SHA-1, including Git's blob header, for each text. All 50 agreed with the readback records. |
| Compiler input | Rehashed all seven local Lean source files. Their bytes matched the committed readback records. Their latest modification time preceded the recorded build start by 12.0597 seconds. |
| Build | Lake ran both `CoreChecks:olean` and `ProjectedChecks:olean` plus `CriticalEmbedding`. It exited 0 after 14.963 seconds and reported 2,628 jobs. Seven module-system warnings belonged to upstream or existing files outside the packet. |
| Public declarations | Enumerated thirteen theorems and five definitions in the five published proof modules and matched them by exact name against the eighteen axiom reports. These cover the five one-sided analytic results and all thirteen algebraic subquotient declarations. |
| Axioms | `kernelProjection` and `kernelProjection_apply` reported `propext` and `Quot.sound`. The other sixteen also reported `Classical.choice`. No other axiom appeared. |

The raw output is `Logs/public-build-prepublication01.log`, SHA-256 `e6d32b4f2fc1c1bef697fcfad1697cfef6d217bc1f307afb33ec47a350560723`. The command, start time, elapsed time and exit status are recorded in its JSON receipt. The default project entry imports the target proposition. Theorem 1 and its proof-level axiom audit remain open. The sixteen withheld declarations from the larger local investigation contribute zero to the published count.
