# Independent verification of the second-packet publication snapshot

The five recorded commands all exited zero on the snapshot for commit `78b81fa5167c954496b28462b5d38e06a164c099`. The verifier checked the published aggregate and repository entry with Lean 4.35.0. Its raw process timestamps were `2026-12-05T18:04:32.761911+00:00` and `2026-12-05T18:06:01.074141+00:00`.

The independent check read the 920 snapshot files and recomputed both SHA-256 and Git's length-prefixed blob SHA-1 for each. All matched the materialization manifest, and all 920 paths and Git blobs matched the separate expected snapshot list. The snapshot contained exactly these files outside Lake's work directory. The materialization records 736 baseline files and 184 files with earlier submitted-content readback. The verification script tested the blob identities both before and after the build. Its receipt records an initially empty local build directory. Dependency checkouts and their caches were shared. A fresh read of each dependency's Git `HEAD` matched all ten revisions in the snapshot's `lake-manifest.json`.

| Recorded operation | Exit | Independently recomputed log SHA-256 |
|---|---:|---|
| Lean version | 0 | `eb22144228dd41cd51a0c84af4f976cd0cef473102dcf99b60be756b11f2b95a` |
| Explicit aggregate and root Lake targets | 0 | `6a9f703679b97102d57954c149bbc2f5ad08f4709384f1364a3dc1d8df44eba2` |
| Default Lake target | 0 | `150602ae73b55fd9b25eb260c3550c8c1cb9500e5d4d6452bd6ac34638ac6a9d` |
| Strict public entry | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| Strict two-packet aggregate | 0 | `13a953056771e391c4da53726884c9435a9ace32f433d02d8caf49b0dc288029` |

Independent parsing of the aggregate log found 88 distinct declarations, exactly matching the two published manifests. All 88 reported exactly `Classical.choice`, `Quot.sound` and `propext`. The parsed results matched `axioms.json` entry for entry. The strict aggregate output was byte-identical to the corresponding prepublication run. The immutably identified snapshot covers the two released packets. The paper's main theorem remains open.

The recomputed SHA-256 values are `ee563784128d9b16f403550dff0585b428d3f19b8c157d20537b5c7ecba3676e` for `summary.json`, `c50ec457cc2470f6ac2c6ea8a54816150b585504799c649bbb64fd9c343300d1` for `materialization.json`, and `09987904ef2062ad9548bd8fb031e0c766260bf63bf7979d22476920a5f9cb83` for `axioms.json`.
