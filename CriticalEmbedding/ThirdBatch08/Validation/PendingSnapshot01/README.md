# ThirdBatch08 pending candidate snapshot 01

This immutable data snapshot was captured from 2026-12-06T20:33:56.331551+00:00 through 2026-12-06T20:33:56.383214+00:00.
It preserves already-registered work while the two original native requests wait
for the unchanged shared lock. It executes no validation program, creates no new
canonical Lean module or public declaration, and adds no accepted result.

## Actual evidence and pending gates

| Existing node | Evidence at capture | Still required |
| --- | --- | --- |
| B | b-native-01 failed before the producer body; b-native-02 producer exited 0 and its old checks exited 1; the three API-reference repairs are frozen in the current checks | Original b-checks-03 is waiting, steps empty, exit null; explicit BCD Lake gate |
| C | c-native-01 completed all four native stages with exit 0, including the existing dependency checks and the producer/checks; actual logs are preserved | Explicit BCD Lake gate; no claim that native compilation is a Lake build |
| D | Original d-native-01 is waiting, steps empty, exit null | Its two Mathlib stages, producer, checks, and explicit BCD Lake gate |
| J1 | Existing phase-one anonymous consumer and validation programs are statically reviewed | Successful BCD gates, then actual J1 native and explicit Lake gates |
| E | Existing phase-one producer, three consumers, and validation programs are statically reviewed | Actual BCD and J1 gates, then E native/query and explicit Lake gates |

The BCD bcd-probe-01 receipt is a real sandbox probe with `is_build=false`.
Its exit 0 is not a Lean or Lake proof result. BCD's real six explicit targets
and original default target have not run. The default root imports a proposition
definition; its successful build alone could not establish Theorem 1.

## Frozen phase-one provenance

| Node | Issue claim | Published phase-one commit |
| --- | --- | --- |
| B | 7461030493 | e4b399082d0f71d09c8aede4f4550cf04016db79 |
| C | 7461599088 | a01a62f60a43ed02e7ffd19735c09ee1aa4693da |
| D | 7462299636 | 56a747e2d9bf74705151ac1d500eb8d4d7ed9774 |
| J1 | 7462895300 | f105579e60e3ba6fbbf1bb4aa51f4fe2195bad7f |
| E | 7463453742 | 0982920bc3d4c1da4d26384507e78ffe2558767b |

Each phase-one package was published and read back by the root and the original
independent reviewer before the corresponding proof bodies were written.
These JSON strings preserve those existing bodies, including still-unverified
bodies, without changing the project's accepted Lean entry points.

## Reading and restoration

Every text record contains its original path, complete UTF-8 text, byte count,
SHA-256, and Git blob SHA-1. `MANIFEST.json` hashes the actual snapshot files.
Original absolute paths inside the preserved validation programs and receipts
describe this execution environment. They are evidence, not a portable install
script. Restore only reviewed owned files, after checking current main, claims,
pins, source hashes, dependencies, and the shared lock policy. Do not execute a
preserved program merely because it appears in this data snapshot.

`attempts.json` includes full old failed receipts/logs and their exact source
snapshots. It never replaces them with the current repaired source. Reused
foreign sources occur only as historical data; their canonical owner paths are
unchanged. Object inventories and all native/Lake binary caches remain in their
original locations and are not claimed to be reproduced by this packet.

The live waiting receipts are historical observations at capture time. Later
execution must publish its own genuine commands, exits, logs, object provenance,
and axioms. No sorry/admit/custom axiom or extra theorem assumption is introduced
by this packet. Theorem 1 and its end-to-end dependency closure remain OPEN.
