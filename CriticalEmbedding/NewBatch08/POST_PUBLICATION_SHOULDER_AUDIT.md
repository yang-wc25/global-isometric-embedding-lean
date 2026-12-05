# Second packet: immutable publication revalidation

The second packet is commit `46aeee674f698f58c2bc1cdc2c1a43f6d74fc789`,
parent `2a5ffede6cbd84f8ec5c9e2e9f3b40401895845a`. The main update used that
exact expected SHA and `force=false`. All 98 changed files were downloaded
from the immutable commit; every complete UTF-8 body and Git blob matched
the upload. The entire tree difference is exactly the 98-file own-path
allowlist, with no deletion. Independent review repeated these comparisons.

## Actual fresh snapshot gate

The isolated snapshot contained 1,234 exact source/document/evidence files.
Its first-party build directory was initially absent. The finite verifier
held the common compiler lock once, without nested locks; it ran the actual
commands below and stopped on any nonzero result. Queue submission was
`2026-12-05T18:33:34.606475+00:00`; actual work ran from
`2026-12-05T18:41:23.054769+00:00` to `2026-12-05T18:42:33.056042+00:00`.

| Actual command | Exit | Seconds | Raw log SHA-256 |
| --- | ---: | ---: | --- |
| `/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin/lean --version` | 0 | 0.037 | `635589304fce64d50649da806a8aaeb80e0469a82713c5576ca465f852ac4b81` |
| `lake build CriticalEmbedding.NewBatch08.GuardedSqrtChecks CriticalEmbedding.NewBatch08.Checks CriticalEmbedding` | 0 | 58.939 | `badd4c7d7892e6dafdbcad8e77da67aefd7b86a285abef16ae28a4c93276718e` |
| `lake build` | 0 | 1.911 | `419a20191e901440f3e21e5879bdf60cd0f83e9c721749218f7ebabf7511935d` |
| `/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin/lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch08/GuardedSqrtChecks.lean` | 0 | 3.976 | `1bc5ea2b196e3de1d5771aef1a77529fdccb869572f7958256f34af3e9dc4eb7` |
| `/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin/lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch08/Checks.lean` | 0 | 2.67 | `b9d3758a77eca3118d963e2ef047e94c71758463a0b06c494772994ea1da1650` |
| `/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux/bin/lean -j1 -DwarningAsError=true CriticalEmbedding.lean` | 0 | 2.015 | `ab9cfdbad18c33211c90fc2351cfb1d79f666d1c7581445bc249f1c8fa15e422` |

The explicit Lake build completed 3172 jobs; the default build completed
2608 jobs. Fresh strict shoulder checks returned all 28 exact public names
and elaborated the 11 independent consumers. Fresh strict first-packet checks
returned all 43 names and its five consumers. Both axiom name sets matched
their source queries exactly and used only `propext`, `Classical.choice`,
and `Quot.sound`. The public root was independently compiled strictly; it
still states the target proposition and does not prove Theorem 1.

All 1,234 snapshot files retained both their SHA-256 and Git blob hashes
before and after every actual command. All ten package HEADs matched the
manifest before and after. The Lean 4.35.0 executable SHA-256 was
`bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`.

The unchanged verifier, six raw logs, six per-command receipts, exact
remote manifest, complete snapshot manifest and final verification record
are archived under `Validation/PublishedReadback2/`. The final verification
record SHA-256 is `bb65af93b5642989f512ee22c1b0b7937babd6fd519f1eaf02a3fbabbd795d3a`.

## Continuation

This completes the post-publication gate for the first and second packet.
W6/W7 sampling and multiplier sources, W8 covector cutoff calculations and
the registered local grid-count producer continue with their separate
claims and receipts. None of those drafts is counted in this gate. No new
agent, branch, schedule or automatic wakeup was created. The main theorem
and the original geometric/response producers remain open.
