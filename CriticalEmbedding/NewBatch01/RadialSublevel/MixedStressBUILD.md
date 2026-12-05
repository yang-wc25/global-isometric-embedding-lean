# Author verification of the produced radial host

The complete registered head appears in `MixedStressDAG.md`. Its proof and its
one public theorem are in `MixedStress.lean`. The source SHA256 is
`149a65184f21181898d518a7eadf1ddabbaf6cd1e936c75e8817beed6e1a9164`
and its Git blob is `1decb8cc89371b7e1877c1df8341c001ff5be73b`.

| Gate | Exit | Elapsed | Native log under `Logs/mixed-stress-production` |
| --- | --- | --- | --- |
| First source elaboration, Lean 4.35.0, one thread, warnings as errors | 0 | 14.74 s | `first-MixedStress.log` (empty) |
| First exact-name type and axiom queries | 0 | 2.62 s | `first-AuditRadialHost.log` (3177 bytes) |

The query names `CriticalEmbedding.NewBatch01.exists_mixedStress_radial_model_and_image_sublevel_host`.
Lean reports `propext`, `Classical.choice` and `Quot.sound`. The production
archive contains the two source snapshots, both raw logs, the outer runner log,
machine-readable receipt, direct import inventory and standalone `Queries.lean`.

| Evidence | SHA256 |
| --- | --- |
| Author receipt | `a4f6c7179f97ea5b5583682bcb4f405968f5f2d6ce4afacd41b43850cd918c90` |
| Direct inputs | `999416fa9f97c868a033cd240aa683092ea006658251c26e55da44190c4dbea5` |
| Raw query output | `971e7674062e377faf2a3c7769169451f9c7279f54f2c233e1c80f53f931db99` |
| Author object | `aa5e7343d348e0092303be6ad4b80a5f82d4e40ae1d6f466b3d2e68f1898a04d` |

The direct import inventory records both the source and the object used for
AH14b and AH24. Both checks recorded unchanged inputs. The verifier used
`lean -j1 -DwarningAsError=true`, with the actual compiled project dependency
closure ahead of the pinned mathlib package directory.
