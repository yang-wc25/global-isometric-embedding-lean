# Independent readback of the twenty sampling and multiplier declarations

The published commit is `eba67350ecbc69fc6fc3c4e7a6b63715015ffce9`. GitHub comparison with its parent `7f09751eacbdf986da08e97203586b536aade52b` gives one commit ahead, zero behind, and exactly the 136 allowlisted added or modified paths. Its tree is `7d9351af253d5a104c7d26d890c2d14333a7757f`. For each of the 136 downloaded blobs, I recomputed its byte length, SHA-256 and Git blob hash. Their total is 1,323,344 bytes, including ten Lean sources. The prepublication independent report is unchanged at SHA-256 `0909aef3a309ff57724cbc65891fb65685e7cf84f4bb28594367fbb2b3e7703e`.

The isolated build snapshot contains 1,368 files and 9,013,424 bytes, including 1,045 Lean sources. I checked all source and metadata digests against its manifest. The verifier observed identical digests before and after every command. Its ten package HEADs agree with the pinned commits at both ends. The SHA-256 of the final six-command receipt is `8d9cb9c634bf2d518ca8f6890c6755c8402263879b176ea1e2b6c10c3f6c4d51`.

| Command | Process exit | Seconds | Verified output |
|---|---:|---:|---|
| Pinned Lean version | 0 | 0.037 | Lean 4.35.0 |
| Explicit Lake targets | 0 | 190.585 | 3,887 jobs |
| Default Lake target | 0 | 1.855 | 2,608 jobs |
| Strict multiplier checks | 0 | 3.445 | 12 declarations |
| Strict multiplier family checks | 0 | 2.642 | 8 declarations |
| Strict public entry | 0 | 1.934 | Public source elaborated |

I recomputed the six raw log digests. The two strict query logs match the immutable Lean sources in declaration name and order. Their disjoint sets give exactly 20 results, each depending only on `propext`, `Classical.choice` and `Quot.sound`. The verifier recorded its final zero exit at 19:53:52 UTC on December 5, 2026. These results cover the published sampling and multiplier estimates. The prescribed-metric embedding theorem remains open.
