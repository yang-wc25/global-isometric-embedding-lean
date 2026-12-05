# AH36 author verification

Registration `7447379886` preceded source creation at project commit `746db21536118418e2227da96600942a32145377`. The root record is `Logs/phase1.json`. The complete theorem header in `Transport.lean` matches the approved DAG header byte for byte from the public name through its final conclusion.

| Author run | Command | Exit | Seconds | Raw evidence |
|---|---|---:|---:|---|
| 01, production | `lean -j1 -DwarningAsError=true -o <private-prefix>/CriticalEmbedding/NewBatch01/SchurNormalTransport/Transport.olean CriticalEmbedding/NewBatch01/SchurNormalTransport/Transport.lean` | 0 | 5.25701 | `Logs/author-01/Source.log` is empty |
| 01, fresh process | `lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch01/SchurNormalTransport/Logs/Queries.lean` | 0 | 1.96294 | `Logs/author-01/Query.log` includes the full type and exact axiom list |

Both calls used the shared build lock and Lean 4.35.0. The one theorem uses `propext`, `Classical.choice` and `Quot.sound`. The first author attempt succeeded. `Logs/author-01/receipt.json` records exact paths, UTC times, pre/post source hashes, status, query and output. The same directory contains both exact compiler inputs.

| Artifact | SHA256 |
|---|---|
| Registered DAG | `c8e767cb3ed16ff7a0876697a0d6398bc3bac449c8100636cd720a5bd8ba141c` |
| Production source, Git blob `98fe4e68a2f0a81901a898bd909664acf835e396` | `1e3f4ef82110e4211ee413cb29f09e6ad14b5b5276b0c04feed7b8f2ae890f2f` |
| Fresh query input | `82b575ecfb2bc2d606c46f40ff00382bcabfa2ff80d9efa8f4bed7f64def252e` |
| Fresh query output | `8439d8a03c7895fcf1832d03d446d394f6ab5cc3639b79c15971481286c706c8` |
| Dependency intake | `a793fd855ea6eaf283df51d1de9b83e47017e4de9e86ad2d85970ca47c358cb2` |
| Author receipt | `fb526fe06ee9e3b800bbc3f6480eecc3d5f42b6d34fc93038b7de4fd74958b1a` |
| Author legacy object, 581696 bytes | `be488d0126839f12b891f580b7f49cb840ad031b1f88468d280a66c40fd8142a` |

The fresh prefix held four symlinks to the pinned Upgrade objects and one produced legacy object. `Logs/dependency-intake.json` records the source Git blobs, source/object SHA256 hashes and original Lake trace commands for those four imports, plus the five direct Mathlib roots of their sources and the complete package pins. The Upgrade object hashes match the dependency manifest used in the published AH32 scope. Independent and canonical verification are recorded by their respective reviewers.

## Canonical Lake gates

The root controller completed all three actual commands on the registered source.
The explicit All/Checks build completed2501 jobs in17.118471159 seconds;
the public default target completed2608 jobs in5.467600706 seconds; the
fresh strict full-type and axiom query completed in2.656495184 seconds.
Every exit code is zero. The shared lock was acquired after72.872001018
seconds; all commands ran under that lock and its receipt records the
actual queue time. The eight recursively selected project/control inputs
were unchanged before, after, and on root's subsequent hash check.

Receipt SHA256: `8b3a3786a5ee459923b415e551baa62099681b0ff00bbbf9fa8bde5361f76baf`.

| Gate | Raw log SHA256 |
| --- | --- |
| Explicit build | `1c41f39acd9823900ab535dd2368f38412f6007048ba2ee3fb14b84ab5cdf984` |
| Default build | `9bebe61117a28d71bdc6871802f8060ea56aee878b7403f1d85c9b48a5f07fe1` |
| Fresh strict query | `8439d8a03c7895fcf1832d03d446d394f6ab5cc3639b79c15971481286c706c8` |

The fresh query prints the complete single public type, with the registered
finite target dimension and arbitrary normed legal-parameter space. Its
only axioms are `propext`, `Classical.choice` and `Quot.sound`. This proves
the conditional transport lemma; the default build still checks the target
proposition and does not prove the prescribed-metric embedding theorem.
