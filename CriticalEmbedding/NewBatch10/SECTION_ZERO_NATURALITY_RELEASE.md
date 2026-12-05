# T15 verification of the ambient derivative at a section zero

The public theorem `CriticalEmbedding.NewBatch10.mvfderiv_bundleMap_apply_at_section_zero` passed all four verification gates on 5 December 2026. Suppose a section `s` is differentiable at `x` and `s x = 0`. Let `J b` be a continuous linear map from the actual fiber `E b` to the fixed normed space `Z`. The regularity assumption on the family is joint differentiability of its evaluation on the total space at the single vector `⟨x, 0⟩`. For the given atlas trivialization `e` containing `x`, the checked equality of maps from `TangentSpace I x` to `Z` is

~~~lean
mvfderiv I (fun b ↦ J b (s b)) x =
  (J x).comp ((e.symmL 𝕜 x).comp
    (mvfderiv I (fun b ↦ (e (TotalSpace.mk' F b (s b))).2) x))
~~~

The proof writes the evaluation in the given chart. Its horizontal slice through the zero vector is identically zero. Its vertical slice at `x` is the linear map `(J x).comp (e.symmL 𝕜 x)`. Applying the chain rule to the graph of the section gives the displayed formula. The field may be any nontrivially normed field and the base may have boundary. The actual fibers carry their given additive commutative monoid, module and topology. [Producer](SectionZeroNaturality.lean) · [Complete type and native axioms](verification/section-zero-naturality-2026-12-05/round-2/SectionZeroNaturalityChecks-strict.log)

The single anonymous example assumes in addition that `J x` is injective. Under that assumption the derivative of the ambient evaluation is injective exactly when the coordinate derivative is injective, because `e.symmL 𝕜 x` agrees with the inverse continuous linear equivalence at this point. For the normal bundle of the original immersion, its actual subtype inclusion supplies this injectivity. Reference retains the transverse-section construction, a common tubular neighborhood, and the intersection and parity arguments. The unrestricted Theorem 1 remains open. [Checked example](SectionZeroNaturalityChecks.lean) · [Normal-section application](ZeroDerivativeReuse.md) · [Reference obligations](../Reference/LEAF_OBLIGATIONS.md)

## Registration and checked inputs

The 13351-byte plan prefix and full header were fixed before registration. Both Lean files were absent when the root registered the work in Issue comment 7447131745 on main `6c92a8c6bca8fa898948870f2af19b1ed4dad5ed`. The registered plan includes the subsequent registration record. [Frozen plan and registration](SectionZeroNaturalityPlan.md) · [Issue comment](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7447131745)

| Item | Git blob |
| --- | --- |
| Pre-registration plan prefix | `6951388d89efc3181a9b1a7edd6c0efeaa52e5fe` |
| Registered plan | `3286f916bf966029bca36a5646e39a8c67f944f1` |
| Verified producer | `dc00dfb06226074bd800fb5e0809fce5a28ac2fe` |
| Verified observer | `f548ec2323c7e8432007b9e9b33db14c58f969ef` |
| T15 verifier | `d5c4781c231c7988862e5a1db4b33aa67ec6b82f` |
| Shared verification helper | `3ea1664555144bf36db5472ea651e23d6d327284` |
| Pinned direct Mathlib source | `6ebd345b1c7c178610256fda863ec6448dead6cf` |

The round-2 receipt records stable SHA-256 and Git blob hashes for seven project and control files, three verifier and plan files, and the pinned Mathlib entry. The seven are the two candidate Lean sources, the default project root, the Foundations target, the Lake manifest, the Lake configuration and the Lean toolchain file. The source and runner snapshots preserve the exact inputs of each round. [Successful receipt](verification/section-zero-naturality-2026-12-05/round-2/receipt.json)

## Successful round

The root acquired the shared compiler lock at 22:59:57.809001 UTC and finished the round at 23:00:32.900964 UTC. The native checks used `-j 1 -DwarningAsError=true`. The Lake job counts describe the cached builds that ran.

| Command or target | Start UTC | End UTC | Seconds | Exit | Output |
| --- | --- | --- | ---: | ---: | --- |
| Lake build of the pinned Mathlib prerequisite | 22:59:57.809435 | 23:00:04.238027 | 6.428592 | 0 | [2504 jobs, zero warnings](verification/section-zero-naturality-2026-12-05/round-2/published-dependencies.log) |
| Strict producer | 23:00:04.252033 | 23:00:15.426936 | 11.174903 | 0 | [One native axiom closure, zero warnings](verification/section-zero-naturality-2026-12-05/round-2/SectionZeroNaturality-strict.log) |
| Strict observer | 23:00:15.430136 | 23:00:22.579076 | 7.148940 | 0 | [Full type, native closure and one anonymous example, zero warnings](verification/section-zero-naturality-2026-12-05/round-2/SectionZeroNaturalityChecks-strict.log) |
| Lake build of `CriticalEmbedding.NewBatch10.SectionZeroNaturalityChecks` and `CriticalEmbedding` | 23:00:22.579921 | 23:00:32.899558 | 10.319637 | 0 | [2610 jobs, seven existing warnings](verification/section-zero-naturality-2026-12-05/round-2/lake-build.log) |

The producer and observer independently printed exactly `[propext, Classical.choice, Quot.sound]` for the same public theorem. The full type occupies 15 lines and has 18 typeclass binders. The final Lake log attributes five module-system warnings to the replayed `GlobalEmbedding.Paper.InducedMetric` and two to `CriticalEmbedding.Foundations.Target`. [Native producer output](verification/section-zero-naturality-2026-12-05/round-2/SectionZeroNaturality-strict.log) · [Observer output](verification/section-zero-naturality-2026-12-05/round-2/SectionZeroNaturalityChecks-strict.log) · [Lake output](verification/section-zero-naturality-2026-12-05/round-2/lake-build.log)

## Retained first attempt

Round 1 passed the 2504-job prerequisite build and exited 1 at the producer. The log identifies four proof steps. Three local rewrites left definitional equalities open, one for each coordinate slice and one for the final projection of the graph derivative. A fourth rewrite could not match the horizontal partial under the dependent product projections. The observer and final Lake build were never invoked in this round. Lean printed the error-recovery axiom `sorryAx` for the failed candidate. Only round 2 supplies proof evidence. [Failed receipt](verification/section-zero-naturality-2026-12-05/round-1/receipt.json) · [Four diagnostics](verification/section-zero-naturality-2026-12-05/round-1/SectionZeroNaturality-strict.log)

The first candidate had blob `2ca51511578867cadc8d4c7c4185900ceccf676e`. The repair added an explicit `rfl` to each of the three definitional equalities and combined the two partial-derivative equations with `congrArg₂` and equality transitivity. Both rounds used the same public signature, observer, plan and verifier. [First producer snapshot](verification/section-zero-naturality-2026-12-05/round-1/SectionZeroNaturality.lean.txt) · [Verified producer snapshot](verification/section-zero-naturality-2026-12-05/round-2/SectionZeroNaturality.lean.txt)

T15 contributes one public theorem and zero definitions. The published B10 inventory through T14 is 94 names. A successful T15 publication would bring it to **95 distinct names, comprising 78 theorems and 17 definitions**. Four historical named checks are included in those 78 theorems. The anonymous T15 example adds no name. The I1 joint-import receipt continues to cover its historical 91 names.
