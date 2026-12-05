# AH34 author verification

Lean 4.35.0 checked the one public theorem on the same selected native radial family. Both final commands used `-j1 -DwarningAsError=true` under a single shared lock. The public declaration, from its name through the last bound, matches the registered statement byte for byte.

| Run | Command | Exit | Seconds | Input SHA256 | Raw SHA256 |
|---|---|---:|---:|---|---|
| 01 | Source | 1 | 8.29516 | `9acafa1803fdff4f716478ade6f227db24d585373b501836e75e46cdeeeecba2` | `70a7fb4652fd80d3c58582267e5d1ce7b83b0682b9c47c57e62b902d0b1b19c8` |
| 02 | Source | 1 | 7.81459 | `2018e1ea9480cc5ad13a7c4c04a191e7554d3c2e927221fa7e4fa0e563461fdc` | `ea77683a91a98e7a98e4ea97b0c0900ffa14927287d32f8d04a186e9844b337e` |
| 03 | Source | 0 | 4.79734 | `cca27a511ee8ed5162ee5c126b5de2277ed1e1c4146680ee52643a34ed640581` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| 03 | Query | 0 | 2.28534 | `59454dcf1929cf928ce0576c4b7e61049f6e307be061cf70aa74f5a2f05c13fb` | `b397d8053f078f7025d2180f5c539c993d5c078e633ab89e7ddb3c0f191e273e` |

Run 01 preserved the original broad namespace opening from the plan. That opening activates a two-argument bundle projection notation and the parser rejected the registered local binder `π`. The final prelude opens only `Bundle.ContMDiffRiemannianMetric`. Run 02 reached the final return and rejected two uses of equality substitution that rewrote inside the radius definition. The final proof supplies individually typed facts for positivity and the strict upper bound of the smaller radius. The original source snapshots, diagnostics and command receipts for all three runs are retained under `Logs/author-<run>/`.

Run 03 produced empty source output. Its fresh import ran the exact public `#check @CriticalEmbedding.NewBatch01.exists_native_radial_readout_on_reference_guard` and corresponding `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` appear in the axiom list. The source Git blob is `016a63537b3b75de82c6c964dde6b71677c60930`; the only local output object is `Reference.olean`.

| Artifact | SHA256 |
|---|---|
| `Logs/dependency-intake.json` | `0a83a48f2371cc05e250cd8a777fff9d33a6202da76c963f97f0f3d7f4722974` |
| `Logs/postbuild.json` | `230ec1e823723f4866805537765892b9643814e6df3960f8b05d65f2832a25bc` |
| `Logs/author-01/receipt.json` | `71df4d994eecd0fb55c3177de19d7d4440f94b0a7db6f9502ff346cc845faf30` |
| `Logs/author-02/receipt.json` | `e7f85f847424b6481d3e88571ce33210a733b53cfb00a8dcaa2bbf14c9721a8c` |
| `Logs/author-03/receipt.json` | `fea31056137ed580eaaafcaf2c2c1a78218ee2bcbb0377ceb502ef57180dac34` |
| `Logs/Queries.lean` | `59454dcf1929cf928ce0576c4b7e61049f6e307be061cf70aa74f5a2f05c13fb` |
| `Reference.olean` | `3a28d168f055d58a67db6aa7667979d75b47f265c787f5a2e90bed32c6795d3d` |

The fresh prefix held 161 symlinks to canonical project objects. All 73 project source hashes, linked artifact hashes and 83 external input hashes matched their recorded values after the final query. Each raw command, elapsed time and before/after source hash is present in its receipt. The author gates are separate from canonical integration and independent validation.

## Canonical verification

The explicit All/Checks, default root and fresh strict full-type query all actually exited zero with81 unchanged source/control inputs. The full public type has no depth ellipsis and its native closure contains only propext, Classical.choice and Quot.sound.

| Gate | Jobs | Seconds | Raw SHA256 |
| --- | --- | --- | --- |
| native-radial-immersion | 3180 | 17.610571097 | `593c694c7ae27c95b6a9786ed25efbe9ba4dfcdfb546e450f926659bbced1ec2` |
| default | 2608 | 4.827026984 | `150602ae73b55fd9b25eb260c3550c8c1cb9500e5d4d6452bd6ac34638ac6a9d` |
| canonical-axioms | one fresh query | 3.089251250 | `e48de72cbcf5d9634513f80c3a051c567ea9cc029c900c63e854c2865ad5b2dc` |

[Canonical receipt](../Logs/lake-native-radial-immersion-01/receipt.json), SHA256 `fc3bef89afbc7d4e86125189a3079a3c0b4e02748f5b99571bfd9a6727adbe15`. These scoped cached builds do not prove Theorem1.
