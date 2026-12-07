# B10 runtime recovery checkpoint

The source and cache-fix supplies passed their file checks. The first controller freeze stopped at a mount check before it started Lean or Lake. This evidence leaves the historical B10 count at **107 accepted names**. S1 and T29 await native acceptance. Theorem 1 remains open.

| Operation | Recorded outcome |
|---|---|
| Full-copy preflight | Exit 1 at the capacity check. It verified zero sources and created zero destinations. |
| Source supply 03 | Dry run and apply both exited 0. The apply receipt verifies 15,936 destinations and 194,338,745 logical bytes. |
| Cache fixes 03 | Dry run and apply both exited 0. The apply receipt verifies 55 files and 2,840,143 bytes. |
| First read-only freeze, controller 03a | Wrapper and controller both exited 1. The failed receipt records zero shared locks, zero native commands and zero new accepted names. |
| Mount diagnostic 01 | Exit 0. It inspected the actual package view, recorded all nine overlay mount rows, and made zero writes inside the view. |
| Controller 03b | Root and independent static reviews authorized a fresh read-only freeze. At this checkpoint root had started that attempt. Its terminal receipt and any outcome belong to a subsequent checkpoint. |

The source and fix supplies each have a machine receipt with exact journals, an independent actual readback and a later root physical readback. Across the two supplies, the latter rechecked 15,991 destinations. The previous S1 attempt retains its historical WAITING receipt and unknown final exit.

## Why the first freeze stopped

The 03a guard required `ro` in the per-mount flags. The following diagnostic found `rw` there and `ro` in the filesystem superblock flags at all nine package overlay mounts. All nine had only lower layers. Their directory status reported `ST_RDONLY`, as did the separately inherited Cli directory. These readings explain why the old predicate refused the LeanSearchClient build directory.

03b opens the expected directory, uses its mount ID to select the exact overlay row, and checks directory read-only status independently. A read-only view requires `ro` in at least one flag set and `ST_RDONLY` on the directory. A writable view requires `rw` in both flag sets and a clear `ST_RDONLY`. The first freeze receipt and the corrective review remain separate evidence.

## Reading the records

- [Base manifest](manifest.json) lists the supply receipts and journals, donor inventories, owned-fixture tests, source-only reviews, and earlier publication receipts. For gzip files it records both the original compressed blob and the exact decoded JSONL.
- [First addendum](manifest-addendum-01.json) binds the 03a source, static reviews, input request and full failed freeze logs.
- [Second addendum](manifest-addendum-02.json) binds the mount diagnostic, 03b source and specification, and the two static reviews. It contains no freeze-02 receipt or later native result.
