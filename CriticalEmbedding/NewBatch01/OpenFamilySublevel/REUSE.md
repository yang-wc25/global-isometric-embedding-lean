# AH41 reuse and interface boundary

The earlier inventory below records the original phase-one freeze. The current additive reference consumer is specified in [ReferenceConsumerPlan.md](ReferenceConsumerPlan.md), under supplemental claim 7462560929. It directly reuses AH19's actual `ψ`, closed angular ball, analytic and physical-germ conclusions, then AH41 on `V₀ × W` and AH40 on `Vμ`. No new external dependency, implicit-function theorem or generic compactness proof is introduced. Existing full proof texts and actual author outputs are in [native progress archive 01](Logs/ah41-native-progress-01/README.md); pending canonical/independent/Lake acceptance is explicit there. The supplemental anonymous body is now available as an archival candidate, with unchanged full header and separate native/Lake acceptance pending. See [the candidate checkpoint](Logs/ah41-reference-consumer-candidate-01/README.md), [same-native-family reuse](NativeFamilyReuse.md), and [the material/angle quantifier audit](MaterialQuantifierAudit.md). The original phase-one inventory below is retained as history.

## Original phase-one inventory

The local endpoint is the same Gram-normalized family as AH17, now on a smaller open material neighborhood after fixing its Haar measure. Existing compact-family estimates supply the entire analytic and measure argument. The new proof only uses the metric topology, compactness of a convergent sequence with its limit, and a cofinal choice of quantitative constants.

## Direct inputs

| Source | Immutable identity | Role |
|---|---|---|
| `NewBatch01/FamilySublevel/Gram.lean` | Git `439ab18e1dde5e2729420f3082bea3aaf342bfd1`, 8904B | Published AH17; call once and retain its estimate for every compact material guard. |
| `NewBatch01/BroadQuadratic/Logs/ah40-draft-01/SecondHost.lean.txt` | Git `5a0e012596f66f564919c169462fb74759cc4fd2`, 5217B | Pending, uncompiled AH40 consumer dependency. Its canonical module is not yet present. |
| Mathlib `Topology/Compactness/Compact.lean` | Git `bc10c2cf9ae9bc1ad939d49e94c53238a00f51c1`, 65709B | `Filter.Tendsto.isCompact_insert_range`, source line 639. |
| Mathlib `Analysis/SpecificLimits/Basic.lean` | Git `10f0d97c9257bfe67c6b1d1320e748fd726fafdd`, 37207B | `tendsto_one_div_add_atTop_nhds_zero_nat`, line 70. |
| Mathlib `Analysis/SpecialFunctions/Pow/Real.lean` | Git `97c12aed7085a7fc77727567d87e508064b49a18`, 50402B | `Real.rpow_le_rpow_of_exponent_ge`, line 643. |

All Mathlib files are from `56a005855ea17e0b0958f73ec801ae140b0a1679`. The full source identifiers, byte counts and SHA256 values for these five inputs and seventeen comparison files are in the [fixed proposal](Logs/ah41-phase1-01/proposal-v1.json). Root's targeted source reads preceded that proposal; the reuse reviewer independently fetched and matched all twenty-two bodies, totaling 296571 bytes. This does not mean every repository source was read.

## Why the existing exports do not already have this contract

The inspected AH17, AH19, AH25 and AH38 exports retain a compact material `T` hypothesis before choosing their quantitative constants. AH41's fixed-measure local consequence removes that compact-material premise by shrinking to an open `U`. It does not change the family or add a stronger ambient topology.

AH16's persistent ray menu already works on an open material neighborhood. B07's parametric boxes and finite-menu sum are also available. Assembling those tools around the compact coefficient sphere and angular set is an alternative, but AH41 needs no new derivative, divided-difference, Haar, measurable-localization or finite-cover proof: the published AH17 theorem plus a compact sequence suffices. The stronger ordering with the material neighborhood before every measure is outside this frozen declaration.

AH40 accepts any parameter set and a unit-form estimate on that set. Consequently the anonymous integration uses `T=U`, even though `U` is not asserted compact. It keeps the same `e,G,σ,ν,K,μ,C₀,ε,N` and appends the bounded-direction conclusion for every positive `b,M`. Until AH40's canonical producer passes its real native gates, this integration remains a planned dependency.

## Prior external-asset alignment

The actual [AH40 reuse inventory](../BroadQuadratic/REUSE.md), Git `75858d0e61e2c424581c5be77a9f98b38ee3a3ff`, 5934B, was read again as an explicit input. Its earlier inventory and limitations remain:

| Asset | Retained pin and scope |
|---|---|
| Lean / Mathlib | Lean 4.35.0, compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. |
| Configured parallelizable export | `yang-wc25/global-embedding-lean@3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` remains directly required in Lake. Its parallelizability and `s_n+1` endpoint are not substituted for Theorem 1. |
| Development archive | `yang-wc25/global-embedding@e81c8183cb1d6c7ccd6ef7643fa292ec31afe991`; no duplicate or private implementation is imported. |
| Local critical-dimensional proof | `ivwumupy/JanetCartan@bfbed1e1b5b191c0932f05b597406dc6e9374db1`; earlier licensing and local-endpoint limitations remain. AH41 requires no local PDE endpoint. |
| Sphere eversion | Existing upstream inventory `33ab3d626854a0f0f04ed5772e3102d652e96475`; adapted namespaced sources remain in the old export. No second package is added. |

The actual `lakefile.lean`, `lake-manifest.json`, and `lean-toolchain` were fetched at the reviewed main. Their hashes are in [source-intake.json](Logs/ah41-phase1-01/source-intake.json); none is modified.

## Ownership and acceptance

The full preclaim tree has 12115 entries and 11421 leaves, including 1558 Lean source paths. All 600 existing Issue 1 comments, including the empty seventh pagination result, were read; there was no AH41/path/public-name claim. The new registration is [7460368786](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460368786). The reviewed source-body coverage is limited to the specified files; an earlier incomplete GitHub code index is not presented as exhaustive deduplication.

Original #6 retains full determinant Hessian, physical ambient directions and frames. Original #7 retains actual comparison data and proof that they lie in the returned `U`. Original #8 and B07 retain actual laws, two-label events, densities and generic analytic results. No owner boundary or common source is changed.

AH41 has zero proof bodies or native results at this phase-one release. The exact declarations and dependency graph precede implementation. Acceptance still requires the actual compiler, complete public type, standard-axiom audit, required builds and publication readbacks. Theorem 1 remains open.

## AH41.CO additive reuse decision

Claim [7464278347](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7464278347) registers extraction of the existing AH41 compact-sequence proof into one indexed evaluator theorem, then its use on the original AH17 caller and the particular AH38 family. [Complete source/Mathlib review](CompactToOpenReuse.md) and [phase-one plan](CompactToOpenPlan.md) retain exact source identities. The general helper requires only a pseudometric material space; the separate native consumer retains AH38's original completeness hypothesis and original compact conclusions. No new dependency, Lake change, physical witness or probability law is supplied. Existing source versions and actual receipts retain their original scope. The old inventory and status paragraphs above are historical.


## Registered direct ENNReal import and source inventory

ThirdBatch08 comment 7464487754 identified the deprecated forwarding import in the new helper. The coordinator and original reviewers read the pinned 111-byte forwarding source, 15950-byte defining source and Lean import-warning logic. Registration 7464864291 adopts only Mathlib.Basic.ENNReal.Real, which already defines the used ENNReal.ofReal_le_ofReal. This is a static source finding; no compiler failure for this candidate is asserted.

The separately regenerated v2 input inventory retains all seven project closures, 109 project modules, 107 direct external imports, 36 expanded GlobalEmbedding/Upgrade modules and 106 Mathlib boundary modules. Every root's external set replaces only Data.ENNReal.Real with Basic.ENNReal.Real. The other 108 project records and both public/private query pairs are unchanged. Counts are source dependencies, not compiled outputs.

The latest source/claim check used main 1386d056809d1f390d24b2d00ac59dae75a11b69 and all 860 Issue bodies through 7464841391, then the coordinator's import-revision comment. Original owner trees and NewBatch01 were unchanged from the phase-one publication; no additional canonical Lean source had appeared. The same-host review preserves fixed material during the tested second-angle integration. A material chosen depending on that angle is not covered. Full evidence, historical failure archive, candidate versions and literal inverse checks are in Logs/ah41-compact-open-candidate-01/. No new node was claimed.
