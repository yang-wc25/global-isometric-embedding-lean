# Current status of B10 runtime recovery

**The read-only prebuild view passed both the machine check and an independent fresh-view check. The subsequent native attempt exited 72 before starting a build.** B10 has 107 historically accepted names. S1 and T29 await native acceptance. Theorem 1 remains open.

| Evidence | Actual result |
|---|---|
| Source and fix supply | The machine and independent readbacks verified 15,936 source destinations and 55 fix files. Root later reread both sets. |
| Read-only freeze 02 using controller 03b | Exit 0, `VERIFIED_PREBUILD_MERGE`. All 46,642 expected artifacts across 2,694,676,830 bytes matched. The 225 D6 and 30 T28 paths designated for reconstruction were absent. |
| Independent verification | A separate read-only view reproduced both the merged-artifact and donor digests, including all 55 fix winners. It checked 93 source mappings, 11 source trees and 10 package revisions. The 2,073-byte original observation and the 4,401-byte identity-bound copy are both preserved. |
| Native attempt 01 | Exit 72, `BUSY_NO_PAYLOAD`. The primary shared lock was busy. Its file descriptor was closed without acquiring the lock. The secondary lock was never attempted. No sandbox wrapper, Lean or Lake command started. The independent busy review is included. |

The first 03a guard had rejected a read-only overlay because its per-mount flags reported `rw`. The diagnostic found `ro` in the superblock flags and `ST_RDONLY` on the directory. Controller 03b checked both the selected mount row and directory status. Earlier README files record those intermediate evidence cutoffs.

The next eligible attempt must pass both lock checks before rebuilding the missing D6 and T28 artifacts. The planned T28 sequence includes its full ten gates in the current context, followed by S1 against that verified predecessor. None of those native steps ran in attempt 01. The older S1 session 86928 still has an unknown final exit.

The complete file list is in [the aggregate upload manifest](publication-manifest.json). Original receipts, their raw stdout and stderr where available, and the compressed and decompressed journal identities remain available through the preceding checkpoint manifests.
