# Joint verification of the 91 published B10 declarations

## Verification status

Round 1 verified the 91 previously published names in one Lean environment. All four commands returned exit code zero. The shared lock was acquired at 21:42:18.138447 UTC on 5 December 2026 and the runner finished at 21:43:06.107607 UTC. Its receipt records 91 native axiom closures, 91 complete-type queries and unchanged hashes. The mathematical inventory remains 74 theorems and 17 definitions, including four named regression theorems. I1 adds zero declarations. [Round 1 receipt](verification/published-integration-2026-12-05/round-1/receipt.json) · [I1 registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7445791165)

| Gate | Observed result | Raw output |
| --- | --- | --- |
| Lake joint import and default target | Exit 0, 3,281 jobs | [Joint build](verification/published-integration-2026-12-05/round-1/joint-import-build.log) |
| Strict `PublishedAll.lean` | Exit 0 under `-DwarningAsError=true` | [Strict aggregate](verification/published-integration-2026-12-05/round-1/PublishedAll-strict.log) |
| Strict `PublishedChecks.lean` | Exit 0 under the same flag, 91 native axiom reports and 91 types | [Strict observer](verification/published-integration-2026-12-05/round-1/PublishedChecks-strict.log) |
| Lake observer and default target | Exit 0, 3,282 jobs | [Final build](verification/published-integration-2026-12-05/round-1/lake-build.log) |

The strict observer log has one axiom report and one complete type for every name, in manifest order. Each closure consists exactly of `propext`, `Classical.choice` and `Quot.sound`. The closed regression theorem `Checks.oblique_stable_splitting_example` prints its type header without a leading `@`; its qualified name and type match the source query. The ordinary printer abbreviates four already-explicit proof arguments in `contMDiff_cancelledStableLinearEquiv`; this is not a `pp.all` expansion of internal proof terms. Both strict logs have zero warning lines. Each Lake log includes 160 warning lines from existing project and dependency modules, including 121 module-system warnings. The two source snapshots match the verified candidates byte for byte. Final SHA-256 and Git blob checks match the receipt for all 65 inputs and the three verification files.

## Inputs and replay

The mathematical inventory is pinned to commit `68fdb24509ff610194b2356d2b1e81c59b97f8b8`. Registration took place at `6045657af4aab039070d9a3a529b09b1295f27f3`. The different commits have the same 63 existing inputs. The joint entry uses seven published imports, reaching 59 project modules. Its closure together with the five root controls has 63 distinct paths because the public target also belongs to the module graph. The runner adds the two candidates, then hashes itself, its helper and the manifest separately. [Source inventory and hashes](published-integration-manifest.json) · [Import and instance audit](PublishedIntegrationPlan.md) · [Runner](verify_published_integration.py)

| Candidate | Git blob |
| --- | --- |
| [PublishedAll.lean](PublishedAll.lean) | `fc2a2e7690aef6e88e1fde15674109cb9373ac83` |
| [PublishedChecks.lean](PublishedChecks.lean) | `95e9e7dbf10c67a6dd754dc772fdd648d859ba1d` |

All 83 immediate external module names in the project import headers have a source and an existing compiled `.olean` in the registered environment. The 69 Mathlib source files were byte-checked against their Git blobs at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The 13 GlobalEmbedding files passed the same comparison at `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The remaining source is `Lean.lean` from the Lean 4.35.0 distribution. These are immediate external entries. The package graph below them is fixed by the toolchain and Lake manifest. The run used the populated build cache. The job totals include cached dependency work. The four commands establish the joint build with these inputs; a clean rebuild from an empty cache was outside this run. [Lake manifest](../../lake-manifest.json) · [Toolchain](../../lean-toolchain)

For a separate replay from a checkout containing the I1 files, use the pinned toolchain and packages, the repository root as the working directory and a fresh receipt directory. The runner serializes the four commands with the shared build lock and saves the candidates, raw logs, command timestamps, exits, native axiom output and post-gate hash comparisons. The previous anonymous boundary examples remain covered by their individual release receipts. The I1 observer introduces zero declarations. The default entry exposes the original statement of Theorem 1, which remains open. [Observer](PublishedChecks.lean) · [Public target](../Foundations/Target.lean)
