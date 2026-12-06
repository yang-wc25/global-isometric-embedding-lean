# Independent native evidence review for ThirdBatch02

The reviewer read root-owned raw logs, inputs and receipts. No additional Lean or Lake process was launched for this audit. The proof targets here are two leaves of the reference construction. The global target is still open.

## Attempt 04

The strict run receipt has SHA-256 `3cd91d44b31fc60fe63f8a08b6f94bba7c3097854020cf2271ad302db3e245a7`. Recomputed SHA-256 for all 12 files in the attempt's input snapshot and the current checkout matches the receipt before and after the run. All 10 listed dependency commit identities match the manifest's expected identities. Both strict commands used `-j 1 -DwarningAsError=true` and explicitly wrote the named module's object. The receipt records exits; the reviewer independently recomputed the log sizes/hashes and inspected their contents.

| Module | Exit | Seconds | Log bytes | Log SHA-256 |
| --- | ---: | ---: | ---: | --- |
| ContractionReserve.Physical | 0 | 10.027 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| NormalTube.OffsetChord | 0 | 3.268 | 133 | `871a406f899f3043f3e315ab608de0ce4f928a8302b584f737764b9a05972020` |

The 133-byte log names `CriticalEmbedding.ThirdBatch02.exists_local_normal_offset_chord_lower` exactly once and lists precisely `propext`, `Classical.choice`, and `Quot.sound`. H2's empty log is its successful strict compilation; it does not by itself report an H2 axiom query.

| Current source | Git blob | SHA-256 |
| --- | --- | --- |
| ContractionReserve/Physical.lean | `006dd30d76536556ea3e91ef277d1c1f8cdb93e8` | `ffa2b7753d17947dd8f846126a8f9c771ee55a0971cc0af85d388d9ebe4d0a82` |
| NormalTube/OffsetChord.lean | `7130932da7880d43d37e2b95fa0187d1521a9b6e` | `be2e663d80337bb7f5ecfda24305555509b499b71d380b7cd8f66895ad904348` |
| Checks.lean | `c04aaef726b82cfa251475b4ec6eb0d827e4708f` | `081f5cd8a9d1cc01ee7a7a2e815afa72c6b41174e223e6403a563b3b5e6dfb2d` |

All three source files have zero occurrences of the standalone tokens sorry, sorryAx, admit, axiom or unsafe. Both production statements exactly match their frozen public headers. Checks contains two full-type anonymous consumers and a third example deriving base-point and offset uniqueness. Its latter bound applies only to the first offset, leaving the second offset unrestricted in its own normal space. The file statically lists exactly one axiom query for each named public theorem.

## Attempt 05 and final local conclusion

Release receipt SHA-256 is `5fb787a344fa3bd23d6e8531b40bcfb33a21c6dc95d3909bf9fe0ae3365ea592`. All five planned commands ran with exit code 0. Recomputed all five raw byte counts and SHA-256 digests; each agrees with its command entry. The 12 snapshotted inputs match the 12 current files byte-for-byte by SHA-256. The before/after maps also match. The strict targets use the same three Git blobs identified in attempt 04.

| Gate | Exit | Seconds | Raw bytes | Raw-log SHA-256 |
| --- | ---: | ---: | ---: | --- |
| Explicit Lake build of Checks and root (2638 jobs) | 0 | 26.805 | 8064 | `981ee918ba588a0b29634388f47abce0c86c1c7e053e1073dab38cecd8c4ba6e` |
| Default Lake build (2608 jobs) | 0 | 7.322 | 1859 | `150602ae73b55fd9b25eb260c3550c8c1cb9500e5d4d6452bd6ac34638ac6a9d` |
| Fresh strict H2 | 0 | 11.469 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| Fresh strict NT | 0 | 3.857 | 133 | `871a406f899f3043f3e315ab608de0ce4f928a8302b584f737764b9a05972020` |
| Fresh strict Checks | 0 | 4.203 | 3202 | `2d4cffec83b492ec4efd90a842ebce74c871cc3a0878c895fca93fec9d2bfa5a` |

The final strict Checks log prints both theorem types. Its ordered axiom-query results are exactly:

1. `CriticalEmbedding.ThirdBatch02.contracted_horizontal_metric_reserve` — `propext`, `Classical.choice`, `Quot.sound`.
2. `CriticalEmbedding.ThirdBatch02.exists_local_normal_offset_chord_lower` — `propext`, `Classical.choice`, `Quot.sound`.

There is one result for each of those fully qualified names in the final strict Checks log. Neither strict log with axiom output contains sorryAx, a local axiom or an extra dependency. The three complete anonymous examples are present in the exact strict-compiled Checks blob c04aaef7. The uniqueness example recovers x=y from the positive chord lower bound and then v=w by cancellation. The actual compiled producer type requires ‖v‖≤r and gives w only its own normal-space assumption. The H2 producer keeps the same actual scaled P in its smoothness, mfderiv injection, full Gram equality, defect interval and immersion floor.

The two Lake logs include module-migration warnings for pre-existing imported legacy sources; the three submitted source files each passed the explicit strict checks. This is local native validation; it establishes neither post-publication verification nor an unconditional reference or global isometric embedding. No remote action was taken by this reviewer.
