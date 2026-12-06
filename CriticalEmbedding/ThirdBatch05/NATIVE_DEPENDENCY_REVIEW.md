# Native dependencies and cache provenance

Two same-revision cache restorations supplied five missing Mathlib modules to the ThirdBatch05 checkout. The C1/K2/K3 recovery supplied 48 files totaling 5,376,934 bytes. The K4 recovery supplied 30 files totaling 788,545 bytes. Each restoration receipt records zero Lean or Lake executions. The original C1 import failure and the K4 file-copy interruption are separate events. [C1/K2/K3 restoration](verification/k23-cache-restoration.json) · [K4 restoration](verification/k4-cache-restoration.json)

## Source import closures

The audit followed the actual import headers recursively. It removed nested Lean block comments and line comments before interpreting header declarations, including a `module` line with an inline Shake annotation. It followed the imports of the project entry points as well as their package dependencies. The counts below exclude the Lean distribution itself. The 280 modules from other packages comprise 132 Aesop, 72 Batteries, 35 ImportGraph, 14 Qq, 13 Plausible, 10 ProofWidgets and 4 LeanSearchClient modules.

| Sources inspected | Mathlib modules | Other dependency modules | Project modules | Missing Mathlib modules at that point |
|---|---:|---:|---:|---:|
| C1 `ParametricRootSeparation`, K2 `CompactDifferentialRootExceptions`, K3 `ParametrizedRootExceptions`, and the K2/K3 readers | 2,184 | 280 | 7 | 3 |
| K4 `SectionRootExceptions`, candidate Git blob `231762ed211f15c5cf66ec946af22eb0d4c614d6`, and `K4Checks`, after the three-module recovery | 2,230 | 280 | 6 | 2 |

The K4 candidate has eight direct Mathlib imports. The earlier scan of the seven direct imports in the draft found 2,209 Mathlib modules. The candidate additionally imports `Mathlib.Topology.LocalAtTarget` for the open-cover closedness criterion. The 2,230 count also follows the three direct project imports, including B10's section derivative and C1's parameter separation. [K4 plan](K4_BLUEPRINT.md)

## C1 import failure and recovery

In `k2-development-01`, Lean compiled U1 and K1 with strict warnings, both with exit 0. C1 then exited 1 while loading `Mathlib.Analysis.Calculus.ContDiff.RCLike.olean`. This attempt stopped before the K2 producer or reader ran. Checking the transitive closure exposed two additional missing modules. [Native attempt summary](verification/k2-development-01/summary.json) · [C1 import log](verification/k2-development-01/CriticalEmbedding__ThirdBatch01__ParametricRootSeparation.log)

| Module | Source Git blob at the Mathlib pin | Restored files | Bytes |
|---|---|---:|---:|
| `Mathlib.Analysis.Calculus.ContDiff.RCLike` | `3d28085d3bc1ee2b54d19cb0f956f67985aed896` | 16 | 1,522,114 |
| `Mathlib.Analysis.Calculus.MeanValue` | `7004c9f6d2bf12928f02be9ee35a814aed17e254` | 16 | 2,386,479 |
| `Mathlib.Topology.LocallyConstant.Basic` | `536041ba7dad518f8597cf36de33f0b4cf83a8d3` | 16 | 1,468,341 |

The read-only source was `/workspace/shared/critical-lean-runtime-v4.35.0/packages/mathlib/.lake/build`, also used through TB01's package link. For each module its `lib/lean` directory supplied 13 files covering `.olean`, its server and private facets, `.ilean`, `.ir`, `.ir.sig`, their hashes, and the Lake trace. Its `ir` directory supplied the generated C file, its hash, and `.setup.json`. The coordinator copied only the missing files into the ThirdBatch05 Mathlib build directory. Both local copies of the C1 Lean source had SHA-256 `cf6f76879e8a06a098bbb61518b37d6916339a6e760791207f5739b747be95bd`. [48-file receipt and SHA-256 values](verification/k23-cache-restoration.json)

## K4 dependency recovery

| Module | Source Git blob at the Mathlib pin | Restored files | Bytes |
|---|---|---:|---:|
| `Mathlib.Topology.LocalAtTarget` | `91b48d8ac7a0f9e352619fdcaa561a7ec0082c7f` | 15 | 561,762 |
| `Mathlib.Topology.Sets.OpenCover` | `51acfb91548df64043598ed62eacdcd39af0c1f1` | 15 | 226,783 |

The read-only source was `/workspace/shared/critical-mathlib-56a00585/packages/mathlib/.lake/build`. The initial estimate of 32 files assumed that this cache contained both optional `.setup.json` files. It contains 13 `lib/lean` files and the generated C file and hash for each module. The first copy stopped with exit 1 after copying all 15 available files for `LocalAtTarget`, when it reached the absent setup file. The coordinator verified those 15 and completed the other 15 for `Sets.OpenCover`. Lake can regenerate its setup metadata. This exit belonged to the file-copy operation, with zero native executions. The receipt also records the active fresh verification's source inputs as unchanged. [30-file receipt, initial failure and final inventory](verification/k4-cache-restoration.json)

## What was verified

Both sources and the receiving checkout resolve Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`. The audit matched the TB01 and receiving checkout's ten dependency HEADs to their manifest entries, including `globalEmbedding` at `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The restored module sources matched the Git blobs above and the source SHA-256 values in the respective receipts. Each receipt records the source cache as unmodified. This review reread all 78 listed files at both ends and matched their complete byte lengths and SHA-256 values. [Dependency HEADs and runtime comparison](verification/pre-release-environment.json) · [C1/K2/K3 file inventory](verification/k23-cache-restoration.json) · [K4 file inventory](verification/k4-cache-restoration.json)

The declared compiler is `leanprover/lean4:v4.35.0`. The C1/K2/K3 receipt records exact byte comparisons for `bin/lean`, `bin/lake` and `lib/lean/Init.olean`. The K4 receipt records the matching toolchain declaration. The measured runtime-file identities are preserved in the environment record. This documents three runtime files, the specified module sources and the enumerated cache files. Actual acceptance of a producer or reader requires its strict Lean run, the requested axiom checks and the relevant Lake build with their own exit records. [Runtime identities](verification/pre-release-environment.json) · [C1/K2/K3 recovery](verification/k23-cache-restoration.json) · [K4 recovery](verification/k4-cache-restoration.json)

## Q1 covering quotient dependencies

The published Q1 plan at `d6d8aabc2c9bc7f20580e819d5de348a26b1eccf` specifies three Mathlib imports for the producer. The proposed independent reader consumes the native orbit quotient. Its chart instance and the theorem constructing the quotient-covering witness are already in these imports. The reader also needs the Q1 producer's own compiled object. [Q1 blueprint](Q1_BLUEPRINT.md) · [Plan publication receipt](verification/q1-plan-publication.json)

| Direct import | Mathlib modules in its source closure, including itself | Local object at audit |
|---|---:|---|
| `Mathlib.Geometry.Manifold.Instances.Quotient` | 1,210 | Missing |
| `Mathlib.Geometry.Manifold.LocalDiffeomorph` | 2,207 | Readable, 725,568 bytes, SHA-256 `6a2adbc03f03fd455f90b23a07d1f5bcbf0e5bc87c76537dda6464d49064a75d` |
| `Mathlib.Geometry.Manifold.ContMDiff.Atlas` | 2,189 | Readable, 119,952 bytes, SHA-256 `bacbdbcb0d7f509387055c2daf69beec8e58b3135fd0254335462656d434af08` |

The union of the three recursively parsed source import closures contains 2,210 Mathlib modules and 280 modules from the other pinned packages. The audit opened 2,487 of those 2,490 objects and read their `olean` headers. They comprise 2,207 Mathlib objects and all 280 external package objects. It also opened all 204 Lean distribution modules reached directly at the package boundary under `Init`, `Lake`, `Lean` and `Std`. Those 204 objects are counted separately from the package closure. The two readable direct imports have complete local package closures.

| Missing module in dependency order | Source Git blob at Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` | Direct imports |
|---|---|---|
| `Mathlib.Topology.Covering.Basic` | `95d0f58aa8bdb15700f4ddc93c3a274b19dfa22c` | `Mathlib.Topology.FiberBundle.Basic`, `Mathlib.Topology.IsLocalHomeomorph` |
| `Mathlib.Topology.Covering.Quotient` | `62ace00f5476274b72aca3e03a9b160c8ac2e5b1` | `Mathlib.Topology.Algebra.Group.Quotient`, `Mathlib.Topology.Covering.Basic` |
| `Mathlib.Geometry.Manifold.Instances.Quotient` | `ad47eba40579275e63276759b4fc2ff9b1ec00c0` | `Mathlib.Geometry.Manifold.ChartedSpace`, `Mathlib.Topology.Covering.Quotient` |

The published shared roots `/workspace/shared/critical-mathlib-56a00585/packages/mathlib` and `/workspace/shared/critical-lean-runtime-v4.35.0/packages/mathlib` both resolved to the exact Mathlib revision above. The three source blobs matched in both roots and in this checkout. Neither shared build directory held any facet for the three missing modules. A separate check of ten materialized checkouts at that revision also found no matching compiled object.

The archive search read the first trace path in each local archive. The five inventories held 3,624 archives in `~/.cache/mathlib`, 1,427 in `/tmp/critical-tb05-mathlib-cache`, 3,088 in `/workspace/scratch/b1a940cedd9f/cache`, 2,667 in `/workspace/scratch/dfb200beb0f7/cache-downloads` and 2,850 in `/tmp/third06-archive-cache`. None of these inventories contained a trace path for a missing module. The counts describe each directory separately and may include duplicate archives across directories.

A subsequent serialized build can address the three source prerequisites with the single explicit Lake module target `lake --no-cache build +Mathlib.Geometry.Manifold.Instances.Quotient`. The two covering modules enter through its imports. The existing fresh verification session `34458` and its frozen inputs remain under their original run contract. This audit copied zero files into the caches and invoked no Lean, Lake or cache binary. Object-header reads only establish file readability. Proof acceptance requires the separate strict producer and reader runs.

## Private metadata for subsequent Lake builds

The receiving checkout had previously saved disk space by sharing cache leaves with same-pin caches. Inspection of the fixed Lean/Lake source showed that Lake writes `.hash`, `.trace` and `.setup.json` files directly. On 2026-12-06, from 19:29:33 to 19:30:08 UTC, the coordinator replaced all 20,478 shared metadata leaves in the owned checkout with byte-identical private files, using temporary files in the same owned parent directory and atomic replacement. Their combined content was 996,277 bytes. The operation invoked no Lean or Lake process. It preserved the current fresh20 runner and all fifteen frozen inputs. [Operation receipt](verification/cache-metadata-isolation.json)

The independent audit reread every destination and its source alias. It matched bytes, lengths, SHA-256, modes and modification times, checked that every replacement had a private inode with link count one, and verified the source device and inode. The old links comprised 18,156 symbolic links and 2,322 hard links; the replaced leaves comprised 18,009 hash files, 2,466 traces and three setup files. Removing an owned hard link changes the shared inode's link count and change time; those two attributes are expressly not claimed unchanged. The full local manifest has SHA-256 `f392dfc64a94c0a981859b96628dfeda402f896ebd118ebb2bbb2b88d05a5161`, and the ordered path/size/SHA-256 digest is `667e9573ecf520fa15377fec68ee567ed99a15d1b263196cdad6814bcb1e4901`. [Independent review](verification/cache-metadata-isolation-review.json)

The checkout retained 18,009 shared large cache leaves, totaling 2,299,760,020 logical bytes. The inspected Lake implementation removes existing generated module outputs before recompilation. It also removes outputs before its artifact-cache unpacking path. A separate local-module-archive recovery path can unpack without that clearing step; the audit therefore checked all ten local build trees and found zero module `.ltar` archives, zero dangling links and zero directory aliases. The checks describe the observed state and the fixed implementation; they do not establish a general guarantee for arbitrary Lake versions or future cache layouts. [Fixed module build implementation](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/lake/Lake/Build/Module.lean) · [Fixed metadata and artifact handling](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/lake/Lake/Build/Common.lean) · [Fixed setup-file writer](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/lake/Lake/Build/Actions.lean)

The already queued runner remains SHA-256 `8d7d7e14f0c3639ff2af8255fc70819b83e80371b83c7fd7b14efcde812b7e1d`. A separately reviewed, unexecuted 10,055-byte candidate runner, Git blob `1bbcceab2e2ca69ab1837ada13b704208ec1580a`, adds the three named Mathlib preparation sources to its input freeze and runs preparation, strict checks and the final explicit Lake build under the same existing shared lock. It explicitly sets `LAKE_ARTIFACT_CACHE=false` and uses `--no-cache --wfail` for both Lake commands. It remains a temporary candidate until the current session exits. Its static review and Python syntax parse count as zero native proof checks. [Candidate review and unchanged current inputs](verification/cache-metadata-isolation-review.json)
