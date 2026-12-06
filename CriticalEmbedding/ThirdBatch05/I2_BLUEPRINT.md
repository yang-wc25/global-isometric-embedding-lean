# T05-I2: transport actual immersion charts to the original manifolds

Claim: [Issue comment 7464415023](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7464415023). This extends the existing [dag.json](dag.json) by one dependency of the original Stress EmbeddedDiscriminant node. The owned producer is `ManifoldImmersion.lean`; its reader is `I2Checks.lean`. Both Lean files are absent at this phase-one checkpoint. The original Stress owner retains the actual incidence manifold, projection, normal bundle and Thom constructions.

## Exact public declaration

The namespace is `CriticalEmbedding.ThirdBatch05`. The scopes are `ContDiff Manifold Topology`; the universes `uE uF uM uN` are independent. The producer has a single public import, `CriticalEmbedding.ThirdBatch05.EuclideanImmersion`. Its complete public head is frozen verbatim in [i2-declaration.txt](i2-declaration.txt).

```lean
theorem isImmersionAtOfComplement_of_injective_mfderiv
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type uN} [TopologicalSpace N] [ChartedSpace F N]
    (n : ℕ∞ω) (hn : n ≠ 0)
    [IsManifold 𝓘(ℝ, E) n M] [IsManifold 𝓘(ℝ, F) n N]
    (f : M → N) (x : M)
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n f y)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) :
    Manifold.IsImmersionAtOfComplement
      (Fin (Module.finrank ℝ F - Module.finrank ℝ E) → ℝ)
      𝓘(ℝ, E) 𝓘(ℝ, F) n f x
```

The models are explicitly the full real normed spaces E and F themselves. This phase does not generalize to arbitrary models with corners. Only F has a finite-dimensionality premise; the actual injective differential supplies the source finite-dimensionality when I1 is applied. The statement has no additional separation, compactness, nonemptiness, connectedness or orientation assumption on M or N. It keeps the actual manifold differential of the same f.

The order n is a differentiability order, separate from the dimension variable of the manuscript. It ranges over every nonzero finite order, infinity and analytic order. The regularity event supplies one common neighborhood. At infinity it must not be replaced by a single-point `ContMDiffAt` assertion. The precise distinction and its independently reviewed mathematical example are recorded in [I1_BLUEPRINT.md](I1_BLUEPRINT.md).

## Actual upstream state

I1's exact 508-byte head and blueprint were published and independently read back at `5e1f6a23931413bf43c943258433638545f700ea`. Its current local producer is 6,882 bytes, Git `5c694e8b35cfed9439782795c191f22451b1253b`, SHA-256 `e3074ef8440daa4777361a57d6d16c2fd0554b7811ae2626510eca158c59c783`; its reader is 1,871 bytes, Git `db8f6ba8955357cbf7ddc8729611d6686d484344`. Root and the same three direct roles have fully reviewed that candidate.

I1 has no native result at this checkpoint, and its producer body has not been released on main. An I2 import of the local candidate is therefore a pending proof dependency. Future verification must actually compile both I1 and I2 in a fresh prefix, query their named axiom closures, and run the required explicit Lake targets. I2 will not be released as a proved result while I1 remains unverified. This plan introduces no placeholder implementation or hypothesis standing in for I1.

## Fine dependency graph

Fix χ = chartAt E x, ψ = chartAt F (f x), a = χ x, and g = ψ ∘ f ∘ χ.symm. The same χ, ψ, g and a must be used throughout.

| Leaf | Actual obligation | Reused interface |
| --- | --- | --- |
| I2.1 | Obtain a common Cⁿ neighborhood of this fixed g at a from the original hf | OpenPartialHomeomorph.eventually_nhds; contMDiffAt_iff_of_mem_source; the self-model identities; contDiffWithinAt_univ |
| I2.2 | Derive injectivity of fderiv ℝ g a from the given mfderiv of f at x | MDifferentiableAt.mfderiv; tangentSpaceCastModel; fderivWithin_univ; Function.Injective.of_comp and of_comp_right |
| I2.3 | Invoke I1 once for g and a, keeping its fixed complement C = Fin(dim F-dim E) → ℝ | isImmersionAtOfComplement_of_injective_fderiv; native domChart, codChart, equiv and writtenInCharts |
| I2.4 | Show χ.trans α and ψ.trans β are genuine charts in the corresponding maximal atlases | ContMDiffOn.comp with the actual source/target intersections; mem_maximalAtlas_of_contMDiffOn; alternatively existing structure-groupoid compatibility and composition |
| I2.5 | Prove the full standard-form equality and assemble the native property for the original f at x | I1.writtenInCharts; composition and inverse chart formulas; IsImmersionAtOfComplement.mk_of_continuousAt |
| I2.6 | Check two actual consumers, the full public type, named axioms and compilation receipts | I2Checks; strict fresh-prefix checking; explicit Lake |

### I2.1: the common neighborhood uses fixed charts

First obtain hf₀ : ContMDiffAt ... n f x from the neighborhood event, and hence continuity at x. Intersect the following three events in the neighborhood of x: the given hf; membership in χ.source; and membership of f(y) in ψ.source, the last pulled back using hf₀.continuousAt. The source and target chart membership at the center are the ordinary chartAt source facts.

For every y in that one event, `contMDiffAt_iff_of_mem_source` with the fixed chart centers x and f(x) gives the coordinate `ContDiffWithinAt` of g at χ(y). The self-model range is the whole model space, so `contDiffWithinAt_univ` gives `ContDiffAt ℝ n g (χ y)`. The exact existing `χ.eventually_nhds` equivalence transports this event to a neighborhood of χ(x). This argument keeps g fixed as y varies and retains the order n without excluding infinity.

An equivalent source-use route is to first select a common open set V contained in these three events, invoke the existing fixed-chart `contMDiffOn_writtenInExtend_iff`, and use the boundaryless extended-chart neighborhood map. Either route must retain the same g and all chart-domain guards. There is no need for a new public smoothness-transfer wrapper.

### I2.2: preserve the actual tangent maps

Use hf₀.mdifferentiableAt hn and the official `MDifferentiableAt.mfderiv` formula. It reads
$$
D_m f(x)=T_{f(x)}^{-1}\circ D_{\mathrm{within}}g(a)\circ T_x,
$$
where both T maps are the existing continuous linear equivalences `tangentSpaceCastModel`. With these fixed preferred charts and the self models, `writtenInExtChartAt` is exactly g, the coordinate center is a, and `range 𝓘(ℝ,E)=univ`. Thus the middle derivative is `fderiv ℝ g a`.

Injectivity of this composite gives injectivity of the middle map composed with T_x by `Function.Injective.of_comp`. Surjectivity of T_x then gives injectivity of the middle map by `Function.Injective.of_comp_right`. Equivalently, take the T_x.symm preimages of two model vectors and use the given injectivity directly. The proof will use these real linear equivalences; it does not assume an arbitrary identification of tangent vectors or replace the manifold derivative in the input by a different differential.

### I2.3-I2.5: move the two actual charts back

I1 returns the native immersion property for g with the specified C. Let α and β be its selected source and target charts and k its continuous linear equivalence from E × C to F. The identity χ.symm(χ x)=x gives g(a)=ψ(f x). Hence x belongs to (χ.trans α).source and f(x) belongs to (ψ.trans β).source.

Each composite chart must belong to the original manifold's maximal atlas. One direct proof applies `mem_maximalAtlas_of_contMDiffOn` and composes the already established regularity of both factors in both directions. The source of χ.trans α is χ.source intersected with χ⁻¹(α.source); its target is α.target intersected with α.symm⁻¹(χ.target). These are exactly the domain guards for the forward and inverse compositions. The same argument applies to ψ and β. A private helper may package this already available chart composition, using the existing structure-groupoid lemmas instead; it must not become a redundant public node.

For every u in the extended target of the new source chart, u lies in α.target. I1's `writtenInCharts` therefore gives
$$
\beta\bigl(g(\alpha^{-1}(u))\bigr)=k(u,0).
$$
Expanding the new charts and the self-model extensions makes the left side literally the original f expressed in χ.trans α and ψ.trans β. This is an equality on the entire chosen extended chart target, not only a germ or the center point.

Use `mk_of_continuousAt` with the already proved continuity of f at x. Its existing construction shrinks the source chart to enforce that f maps its source into the target chart's source. In particular, the proof need not make a false assertion that all of χ.source maps into ψ.source. The shrinking preserves the full chart equation and the same complement C. The public result remains about f, x, the two original models and the original order n.

## Complete anonymous consumer heads

The reader imports the producer and, separately, `Mathlib.Geometry.Manifold.SmoothEmbedding`. The latter module defines the native smooth-embedding structure and imports Immersion in the forward direction; the structure is not available merely because the producer imports Immersion.

The following context and both complete heads are frozen before their proof bodies.

```lean
module

import CriticalEmbedding.ThirdBatch05.ManifoldImmersion
import Mathlib.Geometry.Manifold.SmoothEmbedding

open scoped ContDiff Manifold Topology

namespace CriticalEmbedding.ThirdBatch05

universe uE uF uM uN

-- Consumer A: the same map is smooth on one specified open set.
example
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type uN} [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f : M → N) (U : Set M) (hU : IsOpen U) (x : M) (hx : x ∈ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f U)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) :
    Manifold.IsImmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x

-- Consumer B: assemble the native smooth-embedding predicate for that same given map.
example
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type uN} [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f : M → N) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x : M, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x))
    (hemb : Topology.IsEmbedding f) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f
```

Consumer A obtains the common event from the actual open set U and its `ContMDiffOn` premise, calls I2 with the same f and x, then uses the existing conversion from a specified complement to `IsImmersionAt`. It does not require smoothness outside U.

Consumer B first constructs
`hAll : Manifold.IsImmersionOfComplement (Fin (finrank ℝ F - finrank ℝ E) → ℝ) ... ∞ f`
by applying I2 at each x using the global smoothness of this same f. It then returns `⟨hAll.isImmersion, hemb⟩`. The existing `IsImmersionOfComplement.isImmersion` explicitly handles an empty source and the universe resizing of the complement. Choosing a possibly different existential complement at each point would not by itself prove this global native predicate.

These are conditional source-use consumers. They neither construct f nor prove its topological embedding, metric identity or derivative injectivity from unrelated inputs. In particular, the topology, differential and smoothness premises in consumer B are all about the same supplied f. The manuscript's actual metric-to-differential and existence obligations remain on their original dependency paths.

The reader will also contain a full-type `#check @` and actual `#print axioms` for the sole public I2 theorem. The anonymous examples are discarded after checking and are recorded by strict and Lake receipts, not represented as separately named axiom queries. Full-type formatting uses actual Lean options such as `pp.universes`, `pp.fullNames`, `pp.deepTerms` and `format.width`; axiom parsing must account for the actual output format and reject every nonstandard axiom.

## Reuse and ownership

The complete target inventory contains 1,661 Lean leaves under `CriticalEmbedding/`, plus `CriticalEmbedding.lean` and `lakefile.lean` at the root. The previous fixed source scan at `82b5f30ce68011f1187ffa254ddda03d51bb34d2`, including the pinned Yang dependency and fixed Mathlib, found no equivalent native chart-immersion producer. The exact comparison from that target baseline to `9dedc0d0a99ab6fcef84d7d57ddb7e3251541b93` comprised seven commits and 54 changed files with no Lean source change. The root independently checked the next commit to `af64a514008c3550ab6013c63aaee3fb0fe3e05b`: 21 changed files, again zero Lean source changes. The complete 829-comment Issue 1 state and subsequent comments through `7464283426` contained no competing I2 claim before registration.

The existing `IsImmersionAtOfComplement.comp_diffeomorph` post-composes with a global diffeomorphism for the same target model. The local-diffeomorphism composition lemmas in ImmersionDiff produce only the differential-left-inverse property. `LocalSourceTargetProperty` supplies source restriction, equal-germ replacement and products, but no cross-carrier chart transfer that already discharges I2. None of these facts justifies reimplementing their existing results; I2 uses the established constructors and the actual I1 output.

Original Stress S03 retains the construction of the actual incidence manifold J′, its tangent kernel identification, the differential and global topology of its projection, codimension, normal quotient and Thom comparisons. Foundations and all other teams' paths remain unchanged. This node supplies a reusable local normal-form implication and the two conditional consumers above. It makes no claim that the actual embedded discriminant or manuscript Theorem 1 has been proved.

## Fixed source interfaces

All Mathlib links below refer to `56a005855ea17e0b0958f73ec801ae140b0a1679`.

| Source | Fixed Git blob | Interfaces used |
| --- | --- | --- |
| [ContMDiff/Defs](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ContMDiff/Defs.lean) | `9bcb5a42381639f0cee183ca0ad9d411821ef04f` | fixed-chart smoothness, open-neighborhood and global-to-point regularity |
| [MFDeriv/Basic](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/MFDeriv/Basic.lean) | `8a285ae0e6cc144af2d92d93b49fc88e9d094fea` | official mfderiv formula retaining both tangent-space casts |
| [IsManifold/ExtChartAt](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/IsManifold/ExtChartAt.lean) | `2e47088d6e8ab0dd0f5acd2e097eb9baafcc2864` | writtenInExtChartAt and boundaryless neighborhood transfer |
| [OpenPartialHomeomorph/Continuity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/OpenPartialHomeomorph/Continuity.lean) | `ae8e5860446e70f0d72fe83f5c72d60092215f7d` | eventually_nhds and local inverse identities |
| [OpenPartialHomeomorph/Composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/OpenPartialHomeomorph/Composition.lean) | `67bb89dd9dc75fe5d81fc2124f8d89769ba9f708` | actual trans source, target, forward and inverse functions |
| [ContMDiff/Atlas](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ContMDiff/Atlas.lean) | `a53e487ac5a111d4b27e8f5dd42d0cb21becb383` | both directions of chart smoothness and maximal-atlas construction |
| [HasGroupoid](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/HasGroupoid.lean) | `62da57ed267bbf0935975cb53f79d2c72f5e9279` | optional private chart-composition proof |
| [Logic/Function/Basic](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Function/Basic.lean) | `946a75697da69df88eb63cc88ab26c7905c013ec` | injectivity after removing composite factors |
| [SmoothEmbedding](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/SmoothEmbedding.lean) | `1691d51b373d628db4964b06f4421c9ea5f9d316` | the actual isImmersion and isEmbedding fields for the same f |
| [Immersion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/Immersion.lean) | `535373e822f5049e9bce389afa334629c395d72a` | native charts, full EqOn, source shrinking and global complement conversion |

## Verification and release gates

The producer adds no Mathlib import root beyond I1. Its two consumers add exactly the SmoothEmbedding module. The source closure is 2,240 Mathlib modules plus 280 other package modules; all source imports were resolved. At intake the local checkout lacks I1's eleven Mathlib object stems plus SmoothEmbedding, for twelve missing stems. SmoothEmbedding has only Immersion as a direct public import. The future preparation targets SmoothEmbedding and InverseFunctionTheorem.ContDiff cover the required external objects; this static inventory is not native verification.

Root and the same independent reviewer must read the complete published plan, head and appended DAG back from the same commit before implementation. Only the owned subtree is changed, with the latest main as sole parent, exact expected_sha and force=false. All unchanged owned entries and the complete sibling trees must remain intact. A previously published plan or another module's build cannot stand in for these gates.

After the proof bodies exist, the root alone performs the actual strict fresh-prefix run of I1, its reader, I2 and its reader, excluding the authored project output from the fresh Lean path. The required named types and axioms are read from actual outputs, followed by explicit Lake targets and any integration gate required by the then-current entrypoint. Only propext, Classical.choice and Quot.sound are permitted in the resulting named axiom closures. The two anonymous consumers must really elaborate; no source review is counted as compilation.

The current native queue 34458 and its fifteen input files and runner remain unchanged. No new concurrent request is started for this plan. As of the actual 20:32:06 UTC poll, that queue still had no native output. The accepted count remains eighteen; later candidates, including I1 and I2, have no new accepted declarations. The exact manuscript Theorem 1 remains open, and this intermediate publication is not a stopping condition.
