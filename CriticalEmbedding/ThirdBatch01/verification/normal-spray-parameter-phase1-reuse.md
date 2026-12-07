# SR1 reuse and scope review

This phase-one report uses the original reuse role's source and claim scan,
the original proof role's matching header review, and the root's fresh
fixed-commit source and historical-log readbacks. It is not a new native run.

## Exact reused family

The sole planned import is
`CriticalEmbedding.Stress.ReferenceNormalSphereSpray`. At target commit
`14eafe9c8df1b9825ab2c647d6be4c1c86dcab16`, unchanged in
`9a24a6cfbce544176b6b477ab74d2a42f83a1ac1`, its source blob is
`7f9eb5e968ed58912105f113c52d174cf4db91ad`; source SHA-256
`12a2c6e1cce9e863e2da4f9f961e1edad6e839fee98cc6c7742bcf1331185bf2`.

Its theorem `referenceNormalSphereSpray_realizes` supplies one a for all
inputs u, using exactly the fixed-y radius, plateau and radial assumptions
shown in the frozen SR1 header. The new consumer only changes which
coordinate of this same defined family is regarded as the varying parameter.
The private aliases `NSAmbient` and `NSCols` are expanded into their actual
Euclidean-space types; no upstream visibility change is needed.

`referenceNormalFourColumns` is an actual continuous linear map in a,
defined by postcomposition with the orthogonal projection of the same
reference normal space. Its source is
`ReferenceNormalVariations.lean`, blob
`35585f171e70c9bcfae88cf4fe19db901a9e2ac4`, SHA-256
`5fd47e6b58c03f9802bc61ced4dd20edb9b45de32fb26a2e60bb27179c5e0eec`.

`supportedCoefficientTangent` subtracts the same radial functional and
multiplies by the same cutoff. The relevant source
`LocalSphereVariations.lean` has blob
`e657d3ca57626fa04b77a4516295b18e0eceacbb`, SHA-256
`525ed04c3df71de2c118d69b19a809870eedacd71e61a0fd5f5b17b0ef80e224`.
`SpherePaths` already provides `columnEnergy_smul` and the actual
`coefficientSpherePath` / `energyRadiusFactor` definitions.

The local model's `chartSphereSpray_line` is a proved normalization pattern,
not a theorem about the reference-normal family. Its source
`LocalSphereSpan.lean` has blob
`46c959389040a66d3b68f07d85d4880934bfb6c0`, SHA-256
`8e36367e4af5980c421ab2a650d8222e72a3ed71316f605fa96bca81dbddb3df`.
SR1 does not add this as a second import or silently identify the two families.

## Historical upstream validation actually read

All four files below were read in full at fixed target commit
`9a24a6cfbce544176b6b477ab74d2a42f83a1ac1`. The root recomputed their
UTF-8/Git/SHA identities and matched the raw-log hashes to the corresponding
JSON receipts. The source hashes also match the current frozen files.

| Existing Stress verification file | Bytes | Git blob |
| --- | ---: | --- |
| `LocalSphereSpan.published-490bbbf.json` | 788 | `c16a0a07e4729377dfb106f884db73e14bbfc855` |
| `LocalSphereSpan.published-490bbbf.log` | 1383 | `3b3ff0a4e11c8ef5ef4d4903c7da7fbc4538f894` |
| `ReferenceNormalSphereSpray.strict06.json` | 809 | `d3d967373c939ec6ffa47f4e8ef8f15e9b9554c8` |
| `ReferenceNormalSphereSpray.strict06.log` | 858 | `81327e1cfd2f17b925bc84ea2a440f774bc6fefb` |

These files are under [Stress/Verification](../../Stress/Verification).
The first receipt records the actual command
`lake env lean -j 1 -DwarningAsError=true CriticalEmbedding/Stress/LocalSphereSpan.lean`,
exit 0 in 20.196 seconds, with the source unchanged, observed at
`2026-12-04T20:50:35.433239+00:00`. Its raw-log SHA-256 is
`5cfc1fce1aa0f5603943a888a1c158ec49b8d0d35ee6a99055f08a75d937e4ad`.

The second source's corresponding strict command exited 0 in 9.474 seconds,
with the source unchanged, observed at
`2026-12-04T21:24:22.140676+00:00`. Its raw-log SHA-256 is
`146cd6ec7ffbedcf23fd7515aa7b8dee80ecedabf836c3509eb3807eed95c382`.
The seven actual normal-spray axiom lines list only
`propext`, `Classical.choice` and `Quot.sound`. The local-spray log includes
the same standard set for `chartSphereSpray_line` and its other named results.
These are accepted upstream records, not evidence that SR1 has been compiled.

## Duplicate and boundary check

The original reuse role read all 47 canonical Stress Lean files and scanned
all 973 unique Issue #1 comments through `7469603807`. The existing
normal-spray producer and checks use the fixed-a time derivative. The
different local model has its own scaling equality. No precise matching
ambient-parameter anonymous consumer or claim was found.

Original Issue comments `7416628478` and `7416865379` reserve the complete
TeX 1567–1579 family with original window #6. Comment `7440981196`
records the original Stress fixed-mark kernel paths and finite supported
sections; `7450704006` reviews a different ordered-kernel Hom interface.
SR1 does not take any of those assignments or assert their remaining
assembly is solved. Its phase-one scope is registered in Issue #1
comment `7469751935`.

Proof and reuse independently computed the same 1023-byte header:
Git `bed6b6f531e5a6d1735c1fb5507a22c05c7697d6`, SHA-256
`e3afc939d26163073e0903c51e929de2bcff54bb008e5d90db6a35ef1ea1080c`.
No Y topology, smoothness, compactness, global normal frame, f immersion,
energy equation, rank premise or positive target-dimension assumption is added.
The same a precedes every u. Both checks are static and contain no proof body.

The target repository's existing dependencies supply every interface.
No package, Lake configuration, shared file, existing declaration or
aggregate import changes. Implementation and its independent validation
wait for both actual full readbacks of the phase-one main publication.

## Project import closure: fixed remote sources

At target main `3f73871b15f190fe67e5619fb5e65da42299e88a` and globalEmbedding pin
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, the original reuse role traced
all project imports from the single entry. The root independently fetched all
18 complete files, recomputed Git/SHA identities and parsed their imports:
69,033 UTF-8 bytes, 5 CriticalEmbedding modules, 13 GlobalEmbedding modules,
20 project-to-project edges plus the consumer-to-entry edge. Every project
import is in the table and every table node is reachable from the entry.

CriticalEmbedding module names map to repository-relative paths by replacing
dots with slashes and appending `.lean`. GlobalEmbedding names use the same
conversion under `src/Foundations/` in the pinned dependency repository.
This list does not include a recursive Mathlib or Lean source inventory.

| Module | Bytes | Git blob |
| --- | ---: | --- |
| `CriticalEmbedding.Stress.ReferenceNormalSphereSpray` | 9736 | `7f9eb5e968ed58912105f113c52d174cf4db91ad` |
| `CriticalEmbedding.Stress.LocalSphereVariations` | 8998 | `e657d3ca57626fa04b77a4516295b18e0eceacbb` |
| `CriticalEmbedding.Stress.ReferenceNormalVariations` | 5409 | `35585f171e70c9bcfae88cf4fe19db901a9e2ac4` |
| `CriticalEmbedding.Stress.SpherePaths` | 7530 | `8686819d0487518e6455513ac1e5c7bfa2229a81` |
| `CriticalEmbedding.Stress.SphereEvaluation` | 10465 | `d82399d384fbb856b52a5a44f4c257ce3f8cc303` |
| `GlobalEmbedding.Paper.ImmersionNormalRank` | 1967 | `b7b94cd40c2c5e8e3f0a9c3d33f9741c75ada1d3` |
| `GlobalEmbedding.Paper.SmoothImmersionNormalProjection` | 1930 | `810ffaf26e495d5b8e9b61b5d02032272a409a42` |
| `GlobalEmbedding.Paper.NormalSpace` | 1312 | `aff5de2978e28c6242b49dc06f9a9988f9b0a9df` |
| `GlobalEmbedding.Paper.FixedChartSmoothNormalProjection` | 2569 | `fa024241bf9f87b1e977b222ed8ab9f7d25e7b34` |
| `GlobalEmbedding.Paper.BoundarylessChartTargetOpen` | 1483 | `9056fd07dc9437b8cffc8c813b5099cac2bff893` |
| `GlobalEmbedding.Paper.FixedChartNormalRange` | 2496 | `05bfe95638563821358eb05b92ac1a71d5f8fae7` |
| `GlobalEmbedding.Paper.FixedChartDerivativeInjective` | 2320 | `a846fe5f64c2d49e593e20ef4e875db28282a5e8` |
| `GlobalEmbedding.Paper.SmoothNormedFrameNormalProjection` | 1914 | `5049aaf37b68c4784c68d2e64213116d468bf0ee` |
| `GlobalEmbedding.Paper.GeneralChartRangeNeighborhood` | 1369 | `7318a04e0656b3685db978ce6f32795577f55335` |
| `GlobalEmbedding.Paper.GeneralChartPushforward` | 3322 | `6ad94d22d93c634b6347e14e6351a48576a598a7` |
| `GlobalEmbedding.Paper.SmoothFrameNormalProjection` | 2021 | `2cbbe9a9394895557b8c18d49a65cfff92252753` |
| `GlobalEmbedding.Paper.NormalProjectionGramFormula` | 2065 | `a1718c2cd78ec883445e3d3e872db82ba52d5846` |
| `GlobalEmbedding.Paper.FrameGramInvertible` | 2127 | `5e204c07b606c0117bbdc5d8d9bd01a7b6718bc1` |

The project import adjacency, omitting empty lists, is:

```text
CriticalEmbedding.Stress.ReferenceNormalSphereSpray -> CriticalEmbedding.Stress.LocalSphereVariations, CriticalEmbedding.Stress.ReferenceNormalVariations
CriticalEmbedding.Stress.LocalSphereVariations -> CriticalEmbedding.Stress.SpherePaths
CriticalEmbedding.Stress.ReferenceNormalVariations -> GlobalEmbedding.Paper.ImmersionNormalRank, GlobalEmbedding.Paper.SmoothImmersionNormalProjection
CriticalEmbedding.Stress.SpherePaths -> CriticalEmbedding.Stress.SphereEvaluation
GlobalEmbedding.Paper.ImmersionNormalRank -> GlobalEmbedding.Paper.NormalSpace
GlobalEmbedding.Paper.SmoothImmersionNormalProjection -> GlobalEmbedding.Paper.FixedChartSmoothNormalProjection
GlobalEmbedding.Paper.FixedChartSmoothNormalProjection -> GlobalEmbedding.Paper.BoundarylessChartTargetOpen, GlobalEmbedding.Paper.FixedChartNormalRange, GlobalEmbedding.Paper.FixedChartDerivativeInjective, GlobalEmbedding.Paper.SmoothNormedFrameNormalProjection
GlobalEmbedding.Paper.BoundarylessChartTargetOpen -> GlobalEmbedding.Paper.GeneralChartRangeNeighborhood
GlobalEmbedding.Paper.FixedChartNormalRange -> GlobalEmbedding.Paper.NormalSpace, GlobalEmbedding.Paper.GeneralChartPushforward
GlobalEmbedding.Paper.FixedChartDerivativeInjective -> GlobalEmbedding.Paper.GeneralChartPushforward
GlobalEmbedding.Paper.SmoothNormedFrameNormalProjection -> GlobalEmbedding.Paper.SmoothFrameNormalProjection
GlobalEmbedding.Paper.GeneralChartPushforward -> GlobalEmbedding.Paper.GeneralChartRangeNeighborhood
GlobalEmbedding.Paper.SmoothFrameNormalProjection -> GlobalEmbedding.Paper.NormalProjectionGramFormula
GlobalEmbedding.Paper.NormalProjectionGramFormula -> GlobalEmbedding.Paper.FrameGramInvertible
```

`LocalSphereSpan` is a proof reference and is absent from this import closure.
The five Stress modules in the table have existing owner strict exit-0
receipts and matching raw logs. Root also read and matched the four additional
receipt/log pairs for LocalSphereVariations, SpherePaths, SphereEvaluation
and ReferenceNormalVariations at the fixed target commit, in addition to the
ReferenceNormalSphereSpray pair recorded above. These historical files are
under the same `Stress/Verification` directory.

The A1 runtime was prepared for its own producer and the old `ThirdBatch01.All`
entry. Its 2,684 complete artifact groups and seven missing groups do not
certify SR1's different import closure, local artifact availability, source
layout or space budget. No local inspection, copied build object, generated
runtime or native command was performed for this source-graph review.
