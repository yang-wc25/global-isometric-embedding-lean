# Author verification of the fixed-material radial comparison

The author compiled `Gram.lean` with Lean 4.35.0, one thread and warnings
as errors. The first source check exited 0 with an empty diagnostic log.
The mathematical source SHA256 is
`03e01b1bd6ce06d23ddc427b56cb1f19f75f0e72a782ae0f44184cd6b836fb15`,
and its Git blob is `d737c8b67b6abd3c2cfb25661a57ae1068894ac9`.

| Author check | Exit | Archived file under `Logs/production/` |
| --- | --- | --- |
| Source | 0 | `first-Gram.log` |
| Exact type and kernel axioms | 0 | `Queries.lean` and `first-AuditRadialArea.log` |

The 2402-byte native query log has SHA256
`33bc215ed521ff9337d30ba861195dea61db4544cc74bcdc7a27b9114ff8d1fe`.
It returned `propext`, `Classical.choice` and `Quot.sound` for the exact
public name `mixedStress_gram_radial_hausdorff_bounds`. The two-command
author receipt has SHA256
`4841e734d3ca5f1cc98dbd23136427939b931c0fea12767fae69d91827b34e53`.
The new object SHA256 is
`000a94adfbb59cc6c5e7802437e17f1231f554e90b2f7bd4e0d4f2b48111b5ec`.

`input-intake.json` records the hashes of all three direct sources and
actually imported objects. For AH20, the strict object with hash prefix
`16bf6db3` has its producer receipt in
`RadialImmersion/Logs/strict-01/receipt.json`, SHA256
`ea6686e3adaf75b6740a7174736de6c6758819e46342866a415ecec116c4917d`.
That receipt records 69 unchanged inputs. The independently retained copy
of its output supplied the author import. The later Lake build produced
another object for the same source and has its own receipt.

From the project root, these inputs and a compiled copy of the new module
allow the source and query commands below.

```sh
lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch01/RadialMeasure/Gram.lean
lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch01/RadialMeasure/Logs/production/Queries.lean
```

## Independent and canonical verification

Independent source compilation and the exact native query both exited 0
in 4.978 seconds together. The independent dependency graph contains 71
project sources and 70 prerequisite objects, with the actual AH20 strict
producer and B07 compact immersed measure producer identified separately.
Its receipt SHA256 is
`787204b2fb885b63799e2fa4b2373a6a2a4bba8939a7756f11dd3631b7855fc4`.

The canonical explicit build completed 2960 jobs in 8.585512320 seconds,
exit 0. The default build completed 2608 jobs in 1.744922838 seconds, exit 0.
The fresh strict exact native query exited 0 in 2.698101243 seconds. All
78 project/control inputs were unchanged before and after. The receipt
`../Logs/lake-radial-measure-01/receipt.json` has SHA256
`1c5e8fe037122c30a82e783cc6461d2c2a5492192f00ea2367c880be1cc516d2`.
The explicit raw output has SHA256
`25a1d7897d3e8700be24f89c0c9fea215c580e457326ffc6bcba3119419cd39c`.

The author, independent and canonical exact native query texts are identical,
SHA256 `33bc215ed521ff9337d30ba861195dea61db4544cc74bcdc7a27b9114ff8d1fe`,
and the sole exported declaration uses exactly `propext`, `Classical.choice`
and `Quot.sound`. The canonical commands used the existing Lake cache and
a fresh strict query; no clean build of the entire dependency tree is claimed.
The default root still only defines the target proposition. NativeGram and
the later radial-sublevel, native-sublevel and readout-restriction sources
are excluded. No physical probability law or full Theorem 1 is proved here.
