# Independent review of the synchronized native run

The local receipt and phase-two source inventory identify baseline commit `4de6e08e7730b58b10643f4c2e6af3dbc7e8c3ca` and tree `520fd79036b6ffcf2e94be9fd5289bdc19a826a3`. I read the validator, receipt, four full raw logs and synchronization record locally. The latter reports 12,471 tree entries without truncation. This review performed no remote query, compiler run or change to a package.

I recomputed the UTF-8 file lengths, Git blob IDs and SHA-256 values of all 21 recorded inputs and compared the two ordered input lists for equality. The 10 repository controls and 8 existing module dependencies agree with their tracked blob IDs in the synchronized inventory. The two candidate modules and separate native verification file agree with their previously reviewed hashes. The three controls that formerly carried an extra local trailing LF now match exactly, including lakefile.lean, lake-manifest.json and lean-toolchain.

I separately ran local read-only git revision and tracked-status checks for each of the 10 manifest packages. All ten checked-out revisions match the manifest and receipt, and every tracked source tree is clean. This includes mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding at `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The remaining verified packages are plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries and Cli.

| Command | UTC on 2026-12-06 | Exit | Log bytes | Recomputed log SHA-256 |
|---|---|---:|---:|---|
| Explicit Lake target for ThirdBatch10.Checks | 16:57:40–16:57:45 | 0 | 6719 | 0fd64948cbed41e04dde286de6fd879d8376a808e03d13c85625960a1cee9018 |
| Direct Lean check of ThirdBatch10/SubmersionSlicing.lean | 16:57:45–16:57:53 | 0 | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| Direct Lean check of NativeVerification.lean | 16:57:53–16:57:57 | 0 | 1821 | 36f790dff1732b01d92c239e1775807e73ea45acc98edfc6b1a95062f05748d1 |
| Default Lake build | 16:57:57–16:58:02 | 0 | 1859 | fbf7bb678f5fdfc9b2fae198def61dac5a21d59a5e90a327e3e4ca3a57794860 |

All four log digests match the actual receipt. Its own SHA-256 is `70cdfe5d0496b60009d865fae27eabe3deec0f6f4d1c6a4bd7dbb45511999115` (13,400 bytes), and the synchronized inventory SHA-256 is `7e7ed86415c86324391762210ee97a97f3896d137ff2e701035e9ab67f8e894f`. The receipt records successful completion, native_started=true and source_unchanged=true.

The first Lake command replayed the modules and reported 2,838 jobs. The direct source invocation elaborated the 4,485-byte producer in a new Lean process and returned successfully with an empty log. The subsequent fresh process checked the complete universe-polymorphic type and returned precisely propext, Classical.choice and Quot.sound for N01, the B07 weighted-density dependency and the private replay of the full anonymous proof. The raw query log includes a binder-name linter hint. Its 3,048-byte input retained SHA-256 `07f679ed21cbf87d4d81ffe4ed38b0ded9836c213ead9e5c2cd1103dbc79edc5`.

The default build replayed the induced metric and Foundations.Target and reported 2,608 jobs, including previously recorded module-import compatibility messages. The repository root imports Foundations.Target alone. This run revalidates the synchronized dependency closure and TB10.N01; it does not prove the global prescribed-metric embedding theorem.
