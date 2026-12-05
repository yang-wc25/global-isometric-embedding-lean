# Independent postpublication verification of the exterior character

The four CP13 theorems were published at `541e91e33af26eacbdcdc49251db6d27b56ef945` with parent `af9b4fe67dd755247e8c2466f095686384d8de0a`. Independent inspection compared every downloaded file with the frozen 21-file payload, recomputing its byte count, SHA-256 and Git blob. All 21 matched, and the three working Lean sources matched their downloaded copies. The readback receipt `READBACK_CHARACTER.json` has SHA-256 `6f9953ec391472cc15c33ee5abc366a34a54b691cd916054e61ed95fd98006fc`.

The source copies were materialized at 17:41:46 UTC on 2026-12-05. The cache-reset record lists 39 previously built artifacts from those three modules. The verification command started at 17:57:36 UTC, 949.669 seconds after materialization. It ran `lake build --fail-fast +CriticalEmbedding.CompactParametrix.ExteriorChecks:olean CriticalEmbedding` on Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The actual output reports separate builds of `ExteriorScalar`, `ExteriorTrace` and `ExteriorChecks`. Ten seconds after starting, the command had exited zero with 2,665 jobs and a measured runtime of 9.494 seconds.

| Downloaded source | SHA-256 verified before and after the command |
| --- | --- |
| `ExteriorScalar.lean` | `a25e88766f6fc6740db07910dccb84e674840e31a27711170f5dd5cde49edbd2` |
| `ExteriorTrace.lean` | `2b889612754c504c2ac5669e97c958335ceffad65a114fc2adb6ffe5e54ff925` |
| `ExteriorChecks.lean` | `128a09d91b9cc5e5a578af186022d71465a2679299933e1f2106d9612ea9f564` |

The consumer checked the degree-zero, above-dimension, zero-dimensional and characteristic-two cases. The four axiom lists correspond one for one to `exteriorPower_map_smul_id`, `exteriorPower_map_neg_id`, `trace_exteriorPower_neg_id`, and `alternating_trace_exteriorPower_neg_id`. Every list was exactly `propext`, `Classical.choice`, and `Quot.sound`. Five previously recorded module-format warnings were replayed in `GlobalEmbedding.Paper.InducedMetric` and two in `CriticalEmbedding.Foundations.Target`. The CP13 sources produced zero warnings.

The independently hashed raw log `Logs/ExteriorChecks-lake-ext_post13.log` has SHA-256 `b9d2874be6ae46c2746d22b5af39a4c0322c155f81588d60784328ceea2677d8`. Its paired JSON records the command, start time, settings, source hashes and exit code. The public mathematical count after this packet is 17 theorems and five definitions. The global embedding theorem remains open.
