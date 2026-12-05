# Rebuild of the published multiplier and exterior grading sources

Commit `8b64fcae5097893c918758075c4a1e99a55d1535` published two theorems, `adjoint_holderL_mul` and `exteriorHilbertDegreeProjection_apply_equiv`, together with their seven anonymous consumer examples. The expected parent was `e19957e9f5d92c1286939be12f3b3b935d4cffa4` and the committed tree was `9ca00297b5a0b35a23c0624b24be329df9c5a78d`. The main update disabled force. Its comparison reported one commit ahead and zero behind, with the expected single parent.

The independent review decoded the 61 full UTF-8 files received for this fixed commit, recomputed the SHA-256 and Git blob for each, and matched every byte to the frozen packet and downloaded archive. The comparison contained exactly 61 paths and its blob for each path matched the downloaded content. The packet included four Lean source files. Historical source snapshots were archived as plain text. The readback receipt `READBACK_LP_GRADING.json` has SHA-256 `dbc33d02758d71597add26ba787d984e1fbb88fb929ea9c7fe89f0efe6be9e94`.

| Event on 2026-12-05 | UTC | Evidence |
| --- | --- | --- |
| The four downloaded Lean sources were materialized in the build tree | 20:38:01.825551 | All four files matched the committed text and blob. |
| The four modules' local build products were cleared | 20:38:01.855324 | The inventory contains 64 distinct products, exactly 16 per module, all under this project's build directory. |
| Lake started rebuilding the downloaded sources | 20:40:22.261138 | The command started 140.435587 seconds after materialization and 140.405814 seconds after the reset. |

The reset inventory `Logs/lp-grading-postpublication-cache-reset.json` has SHA-256 `746802becb6865672182520e573f7d2e99ac2da50a05e40215f60b67422a7a5c`. The explicit Lake command named both consumer targets and the unchanged project root. The raw output records a separate `Built` entry for both producers and both consumers. Lake completed 3,068 jobs in 12.085352 seconds with exit zero. All 11 tracked project source hashes matched before and after the command and agreed with the successful prepublication source set.

The two native axiom queries reported exactly `propext`, `Classical.choice` and `Quot.sound` for each of the published theorems. The seven module-format notices consisted of five from the existing induced-metric file and two from the project target. Every packet module built without a warning. The raw log `Logs/selected-lake-lp_grading_post28.log` has SHA-256 `712c2c1ffaf303dce232aa8daab02a5c39eb0364d254835f72339e19d2a73a30` and its paired JSON has SHA-256 `4241aaa89a8ddf292f52dc4559b014338e51980f97e3b0765e8c879480eb04ca`. The independent comparison matched the hashes, actual start and elapsed times, four built modules, 11-file source map, two axiom lists and warning origins to `LP_GRADING_POST_PUBLICATION_VERIFICATION.json`, SHA-256 `18a63764892932b6b132efa1309b410a93c70bb6d1fa40b33fa403091971b10c`.

The cumulative published auxiliary scope is 51 theorems plus 19 definitions or abbreviations in 33 Lean files. Theorem 1 remains open. The default root continues to state the proposition.
