# T16 verification of the original normal-bundle inclusion

All four checks passed on the first round on 5 December 2026. T16 makes the existing theorem `CriticalEmbedding.NewBatch10.contMDiff_normalTotalInclusion` available to callers. It contributes **one visibility change and zero new named mathematical proofs**. The last confirmed publication was T15 at `746db21536118418e2227da96600942a32145377`, with 95 B10 public names. Publication of this verified package would give **96 public names**, comprising 79 theorems, including four historical named checks, and 17 definitions. [Registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7447543429) · [Round receipt](verification/normal-inclusion-export-2026-12-05/round-1/receipt.json)

## What callers obtain

For a smooth immersion `i : M → E m`, the theorem proves smoothness of the base-preserving inclusion from the original normal bundle of `i` to the trivial bundle with fiber `E m`. It sends the actual vector `⟨x, v⟩` to `⟨x, (v : E m)⟩`. Its three caller typeclasses are `TopologicalSpace M`, `ChartedSpace (E n) M` and `IsManifold 𝓘(ℝ, E n) ∞ M`. The explicit inputs are `i`, its smoothness `hi` and pointwise injectivity `hinj` of its manifold derivative. The type installs the topology, fiber bundle and vector bundle of `Phase1.immersionNormalPrebundle i hi hinj` locally. The proof obtains the inclusion by induction on that prebundle and smooth evaluation of its kernel inclusion. The external observer printed the complete public type, including the original kernel model and the trivial target. [Producer](StabilizedNormalColumns.lean#L91-L113) · [Printed type and native axioms](verification/normal-inclusion-export-2026-12-05/round-1/NormalInclusionExportChecks-strict.log)

The anonymous consumer uses the same `i`, a section `s` of its normal bundle, a zero `x`, and an atlas trivialization `e` containing `x`. It assumes differentiability of the section at that point. Reading the trivial-target fiber component of the inclusion at `⟨x, 0⟩` supplies the differentiability of the actual ambient evaluation. T15 then identifies the derivative of `y ↦ (s y : E m)` at `x` with the normal subtype inclusion composed with `e.symmL ℝ x` and the derivative of the section coordinates. The observer installs the smooth bundle structure from the original immersion's prebundle. This specializes the public API without asking callers to provide the internal cotangent instances. Original Reference retains its bundle splitting, transverse-section construction, push-off and parity arguments. The unrestricted Theorem 1 remains open. [Checked consumer](NormalInclusionExportChecks.lean#L301-L338) · [T15](SectionZeroNaturality.lean#L27-L39) · [Reference obligations](../Reference/LEAF_OBLIGATIONS.md)

## Inputs and evidence

Issue comment 7447543429 registered the change at 23:23:59 UTC against main `789b3743256e1ef3e0a6d149e00bbe61b5d912f5`. The prior T8 source had 7,674 bytes. Deleting the eight ASCII bytes `private ` at zero-based offset 3905 gives the verified 7,666-byte source exactly. The strict producer still issues its six original native axiom queries. The new observer uses four ordinary imports, 96 fully qualified type queries, 96 native axiom queries and one anonymous example. Indices 1–91 follow I1's order. The two T13 projections, the T14 zero-derivative theorem, the T15 ambient-derivative theorem and the promoted inclusion follow in that order. [Registered plan](NormalInclusionExportPlan.md) · [Manifest](normal-inclusion-export-manifest.json) · [Historical T8 source snapshot](verification/stabilized-normal-2026-12-05/round-5/StabilizedNormalColumns.lean.txt)

| Artifact | Git blob |
| --- | --- |
| T8 source at its original verification | `0bff94717e0bf1612ea565fffd7ca52c27c8edd6` |
| T16 producer | `0585d29849669be4cf58865c6a40fbc9e8deae05` |
| T16 external observer | `4799210efd57f7a94518a6db716717a8c7e3d9d1` |
| Registered plan | `440ea2b3c551a5c30abc189e8423c1e9e607ff2a` |
| T16 manifest | `c0eab69fbaab5560aad5cf229e20e196c6ec0f64` |
| Round verifier | `a198183c2200f0823c73e7b929791e897f4bd758` |

The receipt records identical hashes before and after the round for 73 project source/control paths, four verifier/plan/manifest files, 53 historical evidence files and two pinned Mathlib files (`VectorBundle.Basic` and `VectorBundle.MDifferentiable`). The four gates' import closures cover 70 distinct project modules and refer directly to 84 external entries. The two candidate source snapshots and the verifier snapshot identify the exact inputs to this run. Historical I1 retains its 91-name check, and historical T8 retains its eight-name check against the earlier producer blob. [Round receipt and input hashes](verification/normal-inclusion-export-2026-12-05/round-1/receipt.json) · [I1 receipt](verification/published-integration-2026-12-05/round-1/receipt.json) · [T8 receipt](verification/stabilized-normal-2026-12-05/round-5/receipt.json)

## Four successful gates

The shared compiler lock was acquired at 23:28:36.282747 UTC. The runner finished at 23:31:43.460906 UTC. Both strict commands used `lake env lean -j 1 -DwarningAsError=true`.

| Gate | Start UTC | Finish UTC | Seconds | Exit | Raw result |
| --- | --- | --- | ---: | ---: | --- |
| Lake build of five published observers | 23:28:36.318377 | 23:30:25.652252 | 109.333875 | 0 | [3287 jobs, 160 existing warnings](verification/normal-inclusion-export-2026-12-05/round-1/published-observers-build.log) |
| Strict producer | 23:30:25.696631 | 23:30:38.916470 | 13.219839 | 0 | [Six original native observations, zero warnings](verification/normal-inclusion-export-2026-12-05/round-1/StabilizedNormalColumns-strict.log) |
| Strict external observer | 23:30:38.930334 | 23:31:08.862442 | 29.932108 | 0 | [96 complete types, 96 native observations, one anonymous consumer, zero warnings](verification/normal-inclusion-export-2026-12-05/round-1/NormalInclusionExportChecks-strict.log) |
| Lake build of the external observer and `CriticalEmbedding` | 23:31:08.932878 | 23:31:43.414449 | 34.481571 | 0 | [3285 jobs, 160 existing warnings](verification/normal-inclusion-export-2026-12-05/round-1/lake-build.log) |

The first gate built `StabilizedNormalChecks`, `PublishedChecks`, `BundleProductProjectionsChecks`, `SectionZeroDerivativeChecks` and `SectionZeroNaturalityChecks`. The strict observer produced the 96 complete type headers in manifest order. Lean printed all caller binders and the full promoted inclusion type. At the end of the older `contMDiff_cancelledStableLinearEquiv` type, its ordinary printer displayed `⋯ ⋯ ⋯ ⋯` for four proof arguments to `cancelledStableLinearEquiv` in the conclusion. Those arguments already occur in the published source. Every one of its 96 native axiom closures and each of the producer's six original observations was exactly `[propext, Classical.choice, Quot.sound]`. The Lake job counts describe the recorded builds using the existing cache. [Native observer output](verification/normal-inclusion-export-2026-12-05/round-1/NormalInclusionExportChecks-strict.log) · [Native producer output](verification/normal-inclusion-export-2026-12-05/round-1/StabilizedNormalColumns-strict.log)
