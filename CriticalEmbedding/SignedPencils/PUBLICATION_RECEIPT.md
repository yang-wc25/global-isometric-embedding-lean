# Phase 1 publication and readback receipt

## Published snapshot

The first package was published at `b0aec9fa24b1ce8f80379122e81c621344b351a5`, with parent `022f92c63763a4ef85a7072afd11859d9b9a71bf`. The ref update used that exact parent as `expected_sha` and `force=false`. Comparison of the complete parent and child trees found exactly 32 changed files, all under `CriticalEmbedding/SignedPencils/`. Every one of those 32 files was then fetched from the exact published commit and compared both byte-for-byte and by Git blob hash with the submitted source. All matched. See [complete file receipt](logs/publication-readback.json).

Earlier ref-update attempts returned GitHub API errors. After each, a fresh branch read showed that main had advanced. Each new attempt synchronized the changed files and rebuilt the commit on the observed new parent. No force update, deletion of another window's work, or success claim for an unreferenced commit was made.

The runtime is Lean 4.35.0, release commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib remains `56a005855ea17e0b0958f73ec801ae140b0a1679`, and the parallelizable export remains `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. All ten manifest dependencies had their exact HEAD and clean tracked source content checked. The one copied documentation symlink was restored before the clean-source and postpublication runs.

## Actual postpublication compilation

After the complete remote readback, these commands were executed sequentially in the original repository Lake environment, with `LEAN_NUM_THREADS=1` and no manually supplied `LEAN_PATH`:

| Command | Result |
|---|---|
| `lake build` | Exit 0; 2608 jobs completed with cache reuse. |
| `lake env lean -j1 CriticalEmbedding/SignedPencils/Checks/Pointwise.lean` | Exit 0. |
| `lake env lean -j1 CriticalEmbedding/SignedPencils/Checks/WeakReading.lean` | Exit 0. |
| `lake env lean -j1 CriticalEmbedding/SignedPencils/Checks/WeakReadingLinear.lean` | Exit 0. |
| `lake env lean -j1 CriticalEmbedding/SignedPencils/Checks/Numeric.lean` | Exit 0. |
| `lake env lean -j1 CriticalEmbedding/SignedPencils/Checks/Reuse.lean` | Exit 0. |

The complete diagnostic stream is [postpublication-build.log](logs/postpublication-build.log); the parsed command and axiom results are [postpublication-build.json](logs/postpublication-build.json). There are 16 axiom printouts for 15 different declarations, because the weak-reading existence theorem is deliberately checked twice. Every set is a subset of `propext`, `Classical.choice`, and `Quot.sound`. No successful output contains `sorryAx`. The five standalone sources contain no `sorry`, `admit`, custom `axiom`, or `unsafe` declaration. The two pointwise evaluation identities and radial Schur vanishing are compiled examples in addition to the named declarations audited above.

The remaining diagnostics are module-system migration warnings in the unchanged upstream export/public target and the existing `letI` style suggestion in the weak-reading check. They were not proof failures and were not suppressed to obtain these results.

## Coordination and limits

The source, reuse/license evidence, candidate interfaces, fine dependency graph and first unresolved producer were submitted for coordinator review in [Issue 1, comment 7416628478](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7416628478). The graph has 19 summary nodes and 62 proof leaves, with 101 leaf dependency edges. Graph validation proves no mathematical node.

The root `dag.json` remains unfrozen. The coordinator's `COORDINATOR_REVIEW.md` explicitly retains Phase 1. This window has not changed the root Lake configuration, manifest, public target, public entry or root DAG, and it has not integrated a conditional theorem into their closure. The standalone checks repeat small scratch declarations and are compiled individually, not imported as a common public API.

The default entry still imports only the definition of the target proposition. Consequently the successful root build does not establish Theorem 1. The actual simultaneous parameter family, projected incidence dimensions, real-pencil projective K-theory obstruction, signed group induction, ordinary opening, positive Gaussian construction and downstream full global assembly remain proof obligations. There is no proved global theorem for a final `#print axioms` audit at this checkpoint.
