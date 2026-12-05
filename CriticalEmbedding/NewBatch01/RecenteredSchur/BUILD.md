# Author verification of the recentered physical Schur neighborhood

Lean 4.35.0 checked the declaration on one thread with warnings as errors. A fresh Lean process imported the resulting object and ran `#check @CriticalEmbedding.NewBatch01.exists_mixedStress_recentered_schur_neighborhood` and `#print axioms` on that exact name. The 1460-byte query output includes the full type and the three axioms `propext`, `Classical.choice`, and `Quot.sound`.

| Author gate | Exit | Elapsed time | Recorded result |
| --- | --- | --- | --- |
| First source | 1 | 23.113 s | Definitional equality timed out while inferring the affine derivative. |
| Second source | 1 | 12.381 s | Lean checked the affine derivative using its explicit intermediate type and a local pending-instance search limit of four. It then rejected field notation on a filter preimage. |
| Third source | 0 | 16.325 s | Two typed eventual statements expose their conjunction. The raw log is empty. |
| Third fresh exact-name query | 0 | 2.873 s | The kernel printed the registered argument types, common neighborhood and local equality of coranks. |

Each stage used one acquisition of the shared build lock for its source and, after a successful source, its query. Each had a fresh output prefix with links to the exact project ancestors and companion objects. The [production records](Logs/production) retain the source and raw output of every command that ran, the import inventory before each stage, and that stage’s receipt with before/after fingerprint comparisons.

| Evidence | SHA256 |
| --- | --- |
| Frozen `Physical.lean`, Git blob `d4a1afa25c0f1d35a8651fb790608282e7f7e63a` | `7dd902bbb17209a173bac3124445cd191df2bba433afa0b6f691703338b35554` |
| Author object | `0a1f8a3c0f6afbd5e407393e10294f9284982c3528ac876c59edf202ad490db1` |
| First receipt | `0f1401a50db05e3085990da20aa85bdba8c2495871c31bb9db0f0406f97b47a1` |
| Second receipt | `3d7627755b7e1d3b8f90cfa3a42d0b2d83f95d1b2c65013048d73305b7f9ffb7` |
| Third receipt | `bbee640ff7f957773412df023c6c6d4d8d3c086dea6322773bed27c63ff7499b` |
| Third import inventory | `621d10d7a25520cea249033fcabf27ddaf2deff1222f623c9eebb362353e5d31` |
| Exact query source | `da9bfa922c84acc8d1d42060bdb9eb7e538587f6eb6c8cb324c4fce9b9b7273d` |
| Third source raw log | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| Third fresh query raw log | `3d1b37257595c24d411e0fe8fce672bbd1df08bc7fbde4256e2a8fc99d296961` |

The source, its 23 project ancestors and their 40 direct external imports are fingerprinted together with the Lake manifest and toolchain file. Every completed command recorded identical input fingerprints before and after. The canonical AH36 object has SHA256 `50ed59accf3b86b57cea508ad02ec578a9adba0e393b18bd73213b758dc2cba5`. Its Lake trace has SHA256 `025f8d27ad2f19e7b3c0189ef6fe51c1676e4c0feaecf9d537320b59ec26eb03` and its canonical receipt has SHA256 `8b3a3786a5ee459923b415e551baa62099681b0ff00bbbf9fa8bde5361f76baf`.

The three original Stress dependencies use Lake objects from B05’s existing build. The intake records each producer’s source, object and trace. The producer source bytes match the same files in this checkout.

| Stress module | Lake object SHA256 | Producer trace SHA256 |
| --- | --- | --- |
| `Stress.Phase1.FiberInterface` | `064638f62b2f6a0d37db7892518f43673a096f82e0238fe554deedc28e5bc706` | `7d40ae6894b6c0126d11d74b345bc01a9aa0c09ea1ebaeffbe929377fd1b5ca7` |
| `Stress.KernelSurjectivity` | `b383e936f9b5840da9c439ea7c6b82b2ab1321a36bdefcb5290f76c5374c3d52` | `aec9dc5d11212ae6105208b2cbdbcb93299dfffecce4efbb5f72f24109ad163e` |
| `Stress.KernelSurjectivityPersistence` | `ab66cf42010539c84f47794f9942e728477e937177e772ca869dd30e4e5cec72` | `ff95a66ab33e5a84eedf5963b0d3f907d1724bcad697c78098616b4acdc55493` |

## Canonical Lake verification

The root controller completed the explicit All/Checks build with2660 jobs
in31.226756464 seconds, the public default build with2608 jobs in4.839548016
seconds, and the fresh strict single-name full-type/axiom query in2.832592187
seconds. All three exit codes are zero. The controller released its shared
lock after the first two commands exceeded the35-second batch budget and
reacquired it for the query. All31 project/control inputs matched before,
after, and in root's subsequent byte/hash check. The default target still
defines the requested global embedding proposition and does not prove it.

Receipt SHA256: `8310ff1ee92e72bb21cf540a11f10724d3aee050fed8892ea3234d5d0be8313b`.

| Gate | Actual raw log SHA256 |
| --- | --- |
| Explicit build | `df888ec7609353844386c63b178d5ebfa30d98b68f6badc923bef9a64001a950` |
| Default build | `8f32fc554b263b887c53f6e50de33b102525c29f70ed0e2699d4949c9b23bc07` |
| Fresh strict query | `3befc553933d72cc8da20bc5c2dca28ec0da925098432dc8916edbb97ffc163a` |

The actual canonical query prints the full public head with no added finite
E/Y, complete-space, square, corank-number or ordinary-point hypothesis.
The only axioms are propext, Classical.choice and Quot.sound. The independent
fresh source and query passed separately on their46-source/45-prerequisite
graph; the independent and canonical outputs retain their actual distinct
producer paths and hashes.
