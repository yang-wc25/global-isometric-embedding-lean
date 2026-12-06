# AH41.RC: same-reference anonymous verification

## Current reference-consumer candidate checkpoint

This checkpoint was prepared at 2026-12-06 19:36:57 UTC. The registered reference-consumer proof text was written only after phase-one commit `53776d536f3f47b5194761ee45647e5593457ac9` and both actual full publication readbacks. The [complete candidate](Logs/ah41-reference-consumer-candidate-01/ReferenceConsumer.lean.txt) has 7452 bytes, Git `13369d1756cb87ecb47b072999d15916028fb7c3`. Removing its single 2458-byte proof block restores the entire 4994-byte frozen file. It adds one anonymous example and no public name. Its proof and staging reviews are static; the additional consumer has zero observed native or Lake results and is not a canonical Lean module.

The [same-native-family handoff](NativeFamilyReuse.md) and [material/angle quantifier audit](MaterialQuantifierAudit.md) keep the actual witnesses, reference record, measure and physical event obligations explicit. The latter has independent mathematical review. They establish no new formal geometric or probability result and identify no fatal paper counterexample.

[Candidate checkpoint and attempt05 evidence](Logs/ah41-reference-consumer-candidate-01/README.md) preserves the original eight-source gate contract, the actual independent timeout and both phase-one publication receipts. The original serial recovery batch remains a separate active task; this checkpoint infers no result from a queued script. Earlier phase-one descriptions below are historical. **Theorem 1 remains OPEN.**

## Historical registration and frozen declaration

Registered in [Issue 1 / 7462560929](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7462560929), an additive extension of AH41. It adds zero public names and one anonymous verification file. The current eight source inputs and their gates remain fixed.

The full proposed file is [ReferenceConsumer.lean.header.txt](Logs/ah41-reference-consumer-phase1-01/ReferenceConsumer.lean.header.txt), 4994 bytes, Git `7d5be49c9d39933809400f9c24bcc8c5f9823b94`. It has no proof body. Root read the complete current tree (13072 entries, 12239 leaves) at `8af627fbbff082f9bf6f72f49736efc8788897ed` and 741 Issue comments through 7462538433 before registration. The target was absent and no same-reference consumer claim was found. Root controls, pins and all original B01 sources are unchanged.

# Same reference family on an open material neighborhood

Phase-one proposal for one anonymous consumer at `CriticalEmbedding/NewBatch01/OpenFamilySublevel/ReferenceConsumer.lean`. The accompanying text contains the complete proposed imports, command context and statement. The proposal contains no proof body or new public declaration. It does not modify the eight existing inputs.

## Source identities and direct uses

The recovered published source snapshot is `26ba8dabbf2117d6f66bd659dd1e9c6acc55caca`. AH40 and AH41 source identities below are the exact current native inputs in `sources-v1`; the publication of their archived texts and the status of their canonical modules are distinct.

| Node | Module or input | Bytes | Git blob | SHA-256 |
|---|---|---:|---|---|
| AH19 | `CriticalEmbedding.NewBatch01.ReferenceSublevel.Gram` | 6111 | `38237481664c4bb00410c4d99d8b58e3d2070327` | `54da038c05190e497fe982be6493e5c1bbc6927380845f5429a4491164141ab9` |
| AH41 | `CriticalEmbedding.NewBatch01.OpenFamilySublevel.Gram` | 5491 | `720c92dbdd851b87e82133bd60f07c5c4ef7d14b` | `f7b1791adde3031766e4a9dceab06eab352e003a2deded4d0f4d0432530acc2e` |
| AH40 | `CriticalEmbedding.NewBatch01.BroadQuadratic.SecondHost` | 5185 | `bfc5534d4b0fb60295db236684e50f5c3b5a168f` | `04fe35c2fb5e64e17430f5be371870157bd3cc1fe816ee0a20f6283dba9b3c9e` |

The context and all the caller's hypotheses are those of AH19, lines 11–42. Completeness of `D` belongs to the earlier implicit-function construction. Finite-dimensionality and nontriviality of `Z` and its Borel instances are unchanged. No compactness or finite-dimensionality of the material space is required. The estimate uses the same `j,C,e,G`, the same physical quadratic forms, and the given Haar measure on `Z`.

## Dependency graph

| Step | Incoming data | Output |
|---|---|---|
| RC0 | AH19 hypotheses, once | Apply `exists_reference_family_gram_unit_sublevel_guard` once. Retain its `U,W,X,ψ,δ,K,V₀`. Forward its identities for the original residual `R` and readout `Ψ`, its uniqueness for every `x∈X`, and the reference slice equality on all of `W` (lines 43–57). All these objects precede the measure. |
| RC1 | RC0 | Retain the Gram-unit and true mixed-stress kernel equalities on `V₀ × W` (lines 58–59), and the original compact-material branch on *all* compact `T⊆V₀` (lines 60–67). A compact subset need not be contained in a new smaller measure-specific neighborhood, so this one forwarded conjunct preserves additional information. Its exponent and the later exponent are separately quantified. |
| RC2 | RC0, `V₀⊆U∩P`, `K⊆W` | Work on the open product `O′=V₀×ˢW` in `D×Z`, distinct from the caller's `O⊆D×E`. The singleton guard follows from `p₀∈V₀` and `K⊆W`. Restrict the smoothness of `ψ` from `U×ˢW` via the first projection of `V₀⊆U∩P`. |
| RC3 | RC0, RC2, original `hcoeff,hG` | Compose `hcoeff` with the smooth first projection into `P` using the second projection of `V₀⊆U∩P`; the same inclusion gives pointwise positivity of `G` everywhere on `O′`. Restrict the public `AnalyticOnNhd` on `W` and physical nonzero-germ statements to the very same `K`. AH19 lines 91–98 exhibit these exact composition and germ-restriction APIs on its original domain. |
| RC4 | RC2–3, a now fixed `μ` and Haar evidence | Call `exists_open_gram_unit_mixedStress_sublevel_bound` once with `σ=ψ`, `K=Metric.closedBall z₀ δ`, `O=O′`, and the original `G,e`. Get `V′∋p₀,C₀,ε,N`, a unit estimate and its product guard. Its Gram-unit map unfolds to the very same `ν` as RC0. |
| RC5 | RC0, RC4 | Take `Vμ=V′∩V₀`. Intersection gives openness, center membership, `Vμ⊆V₀` and `Vμ⊆V′`; restrict the unit estimate by the latter inclusion. Also `Vμ×K⊆V₀×W` follows from the former and `K⊆W`. No extraction of material membership from a product inclusion, compact material neighborhood or new choice of angular radius is needed. |
| RC6 | RC5, arbitrary `b,M>0` | Call `second_host_sublevel_of_bounded_directional_witness` once under the universal binder with the literal `e ν μ Vμ K` and the same `C₀,ε,N`. Return both the original unit estimate and the directional-witness estimate with cutoff `m ε`, prefactor `C₀ m^(-1/N)` and exponent `1/N`. No fresh implicit chart, measure, witness menu or threshold exponent is selected. |

## Scope and reuse

The existing anonymous `OpenFamilySublevel/SecondHostConsumer.lean` (3650 bytes, Git `623813b02d3afc0c2ac480830feb42e8eee00101`) accepts a family and its guard as inputs and has no reference residual, readout, selected implicit chart, or same-angular-ball witness. AH19 already supplies every required geometric witness, plus the analytic and germ facts on the entire angular window. AH25 specializes a compact-material output to a tangent cometric. The proposed consumer joins these existing outputs once and adds only the open-neighborhood conclusion for the selected reference family. The restricted restored checkout contains no competing body identified by this review; current complete-tree and full-claim clearance remains with the coordinator.

For one `μ` the witness family, ball and normalized readings remain fixed; `Vμ,C₀,ε,N` may depend on that measure. Either bound applies to original quadratic forms on the physical dual, without choosing a measurable witness direction. The consumer adds no geometric election, installed-record admission, sampling law, global embedding or assertion on the universal dimension threshold. An additive check import for this anonymous module can be handled in a separately approved integration change after the original eight inputs are frozen and cleared. No new result of a compiler, independent batch or Lake build is asserted here.

## Actual status and validation order

The current [progress archive](Logs/ah41-native-progress-01/README.md) preserves AH40's author producer/All/query and AH41's four author targets. The later independent attempt05 completed AH40's producer and timed out on the single-import All entry; remaining targets stayed unrun. A single serial recovery batch is queued under the original locks with all Lean calls at one thread. This supplement does not report a new native success.

After this phase-one packet is actually published and completely read back, the same proof agent may implement only the new anonymous example, with the complete header unchanged. The root coordinator will validate it in separate author and independent stages and inspect actual signatures/axioms of its three named inputs. Explicit Lake builds include the new consumer target; default Lake still has its declared root target. Failure records, exact source inputs and all exit statuses remain in the evidence. No later check import is silently added to the frozen eight inputs.

The published progress archive's root and independent post-publication receipts are copied here verbatim. They certify that earlier archive, not this phase-one packet's future publication. This new consumer has **zero proof bodies and zero native commands** at phase one. Theorem 1 remains OPEN.
