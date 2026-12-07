# Read-only freeze 02 result

Controller 03b completed its first read-only merged-view check. The wrapper ran on 2026-12-07 from 00:16:45.053588 to 00:18:17.365882 UTC and exited 0. The controller also exited 0 and recorded `VERIFIED_PREBUILD_MERGE`. This updates the earlier [checkpoint README](README.md), whose cutoff preceded the result.

The merged view matched all 46,642 expected artifact records across 2,694,676,830 bytes. The recorded differences list is empty. All 225 designated D6 paths and 30 designated T28 paths were absent as required for the prebuild check.

The receipt records zero native commands, zero shared locks, and zero newly accepted names. B10 retains 107 historical accepted names. S1 and T29 await native acceptance. Theorem 1 remains open. The independent fresh-view check is outside this evidence cutoff.

The [addendum manifest](manifest-addendum-03.json) binds the complete regular-file contents of the freeze directory, including the request, worker state, receipt and both empty wrapper streams. Separately, it binds root’s earlier 6,015-byte local readback of the publication base. That earlier readback covers the initial archival payloads.
