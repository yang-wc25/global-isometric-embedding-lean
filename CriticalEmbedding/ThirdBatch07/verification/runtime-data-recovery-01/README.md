# C07 runtime recovery data and source evidence

This packet preserves two independently checked, immutable evidence archives for the existing shared recovery led by TB01. It adds no canonical Lean declaration, native execution, accepted theorem, shared lock, runtime epoch, or second staging tree. The exact Theorem 1 remains open. All historical records retain their original stage and evidential limits.

## Archives

| Archive | Compressed bytes | Ordinary tar members | Payloads / uncompressed payload bytes | Git blob |
|---|---:|---:|---:|---|
| `original/data-recovery-evidence-01.tar.gz` | 3,728,579 | 119 | 118 / 11,531,158 | `5a487c654131add793dcf3fb4c8c874c07eaa9f3` |
| `followup/data-recovery-followup-evidence-01.tar.gz` | 1,684,185 | 77 | 76 / 5,272,125 | `258a6ae6efdb87124a6638ebc71aef5a32a271cc` |

The SHA-256 values are, respectively,
`ddbbf7bdfe003a073c832dd7b8e55f63db4854bc03710ecdb60717f5129188da` and
`bfaab9aa509916110256ee795704432b53f9e1a41763488b74b45ba5ed2ef012`.
Each archive includes its complete payload manifest; an exact external copy is provided beside it. All tar members are ordinary relative files with mode 0444. Neither archive contains symlinks, the 461 MB Mathlib cache, or the 594 MB official toolchain archive.

The original contains the sealed 46-file R13 cache investigation, real provider and root receipts, the official import graph, source identities, static loader inspection, both unexecuted C07 data-materializer source versions, and independent reviews. Of its 118 payloads, 117 retain the original bytes. The sole declared exception replaces only an internal `source_file_id` value in one provider receipt; both original and public identities are in its manifest. The original receipt remains local. The independent review checked this exact transformation and the scan's stated scope.

The follow-up contains the actual R13 source/header crosscheck, corrected implicit-`Init` closure, independent closure review, B06 monitor source compatibility review, recovered original C07 wrapper and review documents, the first archive's local review, and exact later root receipts. Its 76 payloads all retain their original bytes. It references, but does not embed, the first archive.

## Reusable results and limits

The actual R13 import walk has 2,859 project/global/external source files, of which 2,850 have corresponding external cache modules. Existing NB10 source tarballs already contain all 77 files absent from its selected view: 73 Mathlib and four GlobalEmbedding files. No second download or replacement source workspace was created. The ordered import names, repeats and flags of all 2,850 external source headers match the actual `.ilean` records.

The former 1,505-module platform set is only the explicit-import closure of 204 frontier modules. Real Lean elaboration adds `Init` for the non-`prelude` headers. Its closure contributes 151 additional modules, giving **1,656**. The exact final sorted list is 44,831 bytes, Git `7d998b72be747af68439b9e79aa0b1e26091e31f`, SHA-256 `0cbed20f8987c56b6fa5e60393b77043b64e74945c76afb3dd17e8161a57ea97`, equal to TB10's existing list. All 1,656 core sources are explicit `prelude`; their six facets total 9,936 files and 1,531,782,754 bytes. These are verified source/data identities, not installed first-hit or compiler-execution claims.

The fixed R13 package graph still has a Lake configuration input for Cli even though the R13 module closure contains no Cli modules. The nine existing source archives do not by themselves establish that package's complete configuration. The ProofWidgets source tar contains the relevant widget files, but their actual installed freshness must be checked. Mathlib's `errorOnBuild` is insufficient on its own to exclude `npm install` in an earlier stale `widgetPackageLock` prerequisite. Two short decimal-produced `.hash` records remain unchanged; numerical equality is not the same as satisfying Lake's fixed-width hash parser.

The recovered C07 wrapper has no SIGTERM handler. B06's existing group-TERM-then-KILL policy cannot guarantee that this wrapper writes its `wait4`/finished/fsync record. Delaying only KILL does not repair that incompatibility. The B06 source retains its own draft and ownership contract; this packet does not authorize its execution or invalidate its separate use. The restored 4,444-byte original C07 monitor review is preserved exactly. Old native terminals and missing finished records remain UNKNOWN.

TB01 retains sole ownership of shared staging and the runtime recovery gate. C07's private `toolchain-data-01` was not created. New observations of TB01 completion markers are not substituted for its own actual producer and independent acceptance records. No program in either archive has been run as part of this publication.

## Verification

The root's independent archive check exited 0 in actual tool result `1267e1`; the follow-up check exited 0 in `b06494`. Both reopened every original payload path and compared full bytes as well as length, Git blob and SHA-256. The independent agent's original archive reader ended session 58860 at `2340cd` / exit 0, and its separately recorded scan ended session 5618 at `d145f7` / exit 0. Its follow-up archive check is actual `c756a2` / exit 0, including single-gzip framing, all 77 members, original-path comparisons, and six nested manifests.

The actual command source and original independent reports/returns are included outside the archives for review. The root tool-return object file preserves the actual recorded result fields; it is a new serialization, not a claim to an earlier byte-for-byte transcript file. The original files inside the sealed archives are unchanged.

Earlier receipts record historical UTF-8-only binary fetch errors. Those errors concern that connector interface, not corruption of the archives. Publication verification must retrieve the complete binary files at the fixed candidate or published commit with `fetch_file encoding=base64` and compare the decoded-byte identity. PRE and actual POST publication receipts are issued separately; this README does not pre-claim either.

The earlier handoff in Issue 1 comment 7473497379 is included verbatim. The repository-wide DAG, original ownership and historical Lean acceptance counts remain unchanged.
