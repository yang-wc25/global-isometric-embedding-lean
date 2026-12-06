# T05-I1: an injective Euclidean differential gives actual immersion charts

Claim: [Issue comment 7464087820](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7464087820). This is an additional generic dependency of the existing Stress S03/EmbeddedDiscriminant node, recorded in this window's existing [dag.json](dag.json). The owner paths are `EuclideanImmersion.lean`, `I1Checks.lean`, this blueprint, the exact declaration text and this window's evidence directory. No proof body exists at this phase-one checkpoint.

## Frozen public declaration

The namespace is `CriticalEmbedding.ThirdBatch05`. Open scopes are `ContDiff Manifold Topology`, and `universe uE uF` are independent. The full declaration below is also stored verbatim in [i1-declaration.txt](i1-declaration.txt).

```lean
theorem isImmersionAtOfComplement_of_injective_fderiv
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    (n : ℕ∞ω) (hn : n ≠ 0) (f : E → F) (x : E)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n f y)
    (hinj : Function.Injective (fderiv ℝ f x)) :
    Manifold.IsImmersionAtOfComplement
      (Fin (Module.finrank ℝ F - Module.finrank ℝ E) → ℝ)
      𝓘(ℝ, E) 𝓘(ℝ, F) n f x
```

The producer module will use the existing public imports `Mathlib.Geometry.Manifold.Immersion` and `Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff`. Their fixed public dependency closure includes the finite-dimensional, complemented-map, smooth-calculus and maximal-atlas interfaces used below. An import-closure check is source analysis; it is not a compilation receipt. No dependency pin or root lakefile change is required.

This conclusion is Mathlib's actual local-chart property for the same `f`, with a specified complement. It provides source and target charts in the appropriate maximal atlases, maps the chosen source into the target chart's source, and satisfies the chart equality on the entire chosen source-chart target. It does not take a chart normal form as an input.

## Scope of the input

Only the target real normed space is assumed finite-dimensional. Injectivity of the actual derivative implies that the source is finite-dimensional by the existing `FiniteDimensional.of_injective`, so real completeness follows locally in the proof. No inner-product structures, source-finiteness premise, dimension identity, nonzero dimension or explicit completeness hypotheses are added.

The differentiability order is any nonzero `n : ℕ∞ω`, including positive finite orders, infinity and analytic order. The regularity hypothesis gives one neighborhood on which the map is pointwise `ContDiffAt ℝ n`. Taking an open neighborhood contained in that event gives `ContDiffOn` at the same order throughout that one open set. Conversely, a `ContDiffOn` hypothesis on an open neighborhood supplies the required event.

This neighborhood qualifier is essential at infinity. At the fixed Mathlib version, `ContDiffAt ℝ ∞ f x` permits different neighborhoods for different finite orders. Its `ContDiffAt.eventually` lemma explicitly assumes `n ≠ ∞`; `ContDiffAt.contDiffOn` also prevents retaining infinity from that single-point hypothesis. The conclusion `IsImmersionAt.contMDiffOn` yields smoothness on one actual open chart domain. Accordingly, this plan never promotes a bare single-point infinity hypothesis to a common smooth neighborhood.

As an independently reviewed mathematical illustration, set a_j = 2^(-j) and
f(t) = t + sum over j >= 1 of 2^(-j*j) max(t-a_j,0)^(j+1).
For each fixed m, the finitely many terms j < m vanish near zero. Derivatives up to order m of the remaining terms have a summable bound on every bounded interval, bounded by 2^(-j*j)(j+1)^m(R+1)^(j+1). Thus each finite order holds in its own neighborhood of zero and f'(0)=1. At a_k, the k-th summand has no (k+1)-st derivative, the smaller-index terms vanish nearby, and the larger-index tail is C^(k+1). Every neighborhood of zero therefore contains a point at which f is not smooth. This is an informal, independently reviewed counterexample to an inadmissible strengthening of the proposed interface, not a formalized counterexample and not a defect in the paper. The paper's actual maps are smooth on open sets and satisfy the stated neighborhood input.

The fixed complement is `Fin (finrank ℝ F - finrank ℝ E) → ℝ`, with its ordinary finite-function norm. The proof derives `finrank ℝ E ≤ finrank ℝ F`; natural-number subtraction is not used to conceal a dimension premise. Zero source, zero target and zero codimension are included. A normed additive group has its zero point, so the Euclidean source types in this particular lemma are never empty. This does not introduce any nonemptiness restriction on the later manifold theorem.

## Fine dependency graph

All six entries below refine this one producer; they do not create a competing global DAG or public linear-algebra wrappers.

| Leaf | Inputs | Required output | Existing interface |
| --- | --- | --- | --- |
| I1.1 | Actual L = fderiv ℝ f x; injectivity; finite target | Source finite and complete; a complement G of range L; e : (E × G) ≃L[ℝ] F with e(u,0)=Lu | FiniteDimensional.of_injective; Submodule.exists_isCompl; LinearMap.ker_eq_bot; ContinuousLinearMap.coprodSubtypeLEquivOfIsCompl |
| I1.2 | e and the same f; common Cⁿ germ | Φ : F → F, Φ(w)=f((e.symm w).1)+e(0,(e.symm w).2); DΦ at e(x,0) is id; Φ(e(u,0))=f(u) | Continuous-linear smoothness; chain, sum and product derivative rules |
| I1.3 | Φ; common Cⁿ germ; identity derivative at the center | One open partial homeomorphism b with actual function Φ, center in source, and both b and b.symm Cⁿ on their full domains | ContDiffAt.toOpenPartialHomeomorph; continuousAt_fderiv; IsInvertible.eventually_nhds; restrOpen; OpenPartialHomeomorph.contDiffAt_symm |
| I1.4 | b and the identity Φ(e(u,0))=f(u) | Actual IsImmersionAtOfComplement G of f at x | OpenPartialHomeomorph.ofSet; mem_maximalAtlas_of_contMDiffOn; IsImmersionAtOfComplement.mk_of_charts |
| I1.5 | G complementary to range L; source derivative injective | The fixed Fin(dim F-dim E) complement in the public conclusion | Submodule.finrank_add_eq_of_isCompl; LinearMap.finrank_range_of_inj; Module.finrank_fin_fun; ContinuousLinearEquiv.ofFinrankEq; IsImmersionAtOfComplement.trans_F |
| I1.6 | Actual compiled producer | Full type and named axiom query; open smooth-set and global common-complement consumers; strict fresh and explicit Lake receipts | Existing verification runner and I1Checks |

A private helper may package I1.3 for a general complete real normed space V: given an actual map Φ:V→V, its common Cⁿ neighborhood and identity derivative at a, return b with a in its source, b=Φ as total functions, and both full-domain ContDiffOn assertions. A second private helper may package I1.2-I1.4 with an already supplied continuous linear equivalence e and e(u,0)=Df(x)u. Neither helper assumes the final immersion assertion.

The inverse-function restriction in I1.3 must preserve a single open neighborhood on which the original Φ is Cⁿ and its derivative is invertible. The center's Cⁿ inverse germ alone is insufficient to establish the full inverse-chart regularity when n is infinity. For each point of the restricted target, use its inverse point in the restricted source and the actual invertible derivative there; then apply `OpenPartialHomeomorph.contDiffAt_symm`. This uses the existing inverse function theorem and does not reprove it.

For I1.4 take U = {u | e(u,0) belongs to b.source}. It is open and contains x. The source chart is the identity restricted to U, and the target chart is b.symm. The same actual f maps U into b.target because f(u)=b(e(u,0)). The inverse law of b gives b.symm(f(u))=e(u,0) for every u in U. These are the full source and chart-equality obligations of the native immersion constructor. The trivial self models identify the ordinary charts with their extended charts; no arbitrary boundary model is substituted.

I1.5 changes only the complement label. `IsImmersionAtOfComplement.trans_F` requires an equivalence G ≃L[ℝ] (Fin d → ℝ) in that direction. The source map, point, order and source/target manifold models stay exactly the same. Keeping this one complement for all points is necessary for the future global `IsImmersionOfComplement`, whose definition quantifies one complement before the point.

## Frozen source-use consumers

The following reader context and complete anonymous heads are fixed before implementation. Bodies will be inserted after the two heads, followed by named full-type and `#print axioms` queries for the sole public producer. The reader imports only the producer.

```lean
module

import CriticalEmbedding.ThirdBatch05.EuclideanImmersion

open scoped ContDiff Manifold Topology

namespace CriticalEmbedding.ThirdBatch05

universe uE uF

-- Consumer A: actual smoothness on one open set, with the same map and arbitrary universes.
example
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    (f : E → F) (U : Set E) (hU : IsOpen U) (x : E) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hinj : Function.Injective (fderiv ℝ f x)) :
    Manifold.IsImmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x

-- Consumer B: one fixed complement works at every point.
example
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    (n : ℕ∞ω) (hn : n ≠ 0) (f : E → F)
    (hf : ContDiff ℝ n f)
    (hinj : ∀ x : E, Function.Injective (fderiv ℝ f x)) :
    Manifold.IsImmersionOfComplement
      (Fin (Module.finrank ℝ F - Module.finrank ℝ E) → ℝ)
      𝓘(ℝ, E) 𝓘(ℝ, F) n f
```

Consumer A pays the neighborhood input from the specified open set U and uses the existing conversion from a specified complement to `IsImmersionAt`; the latter conversion must handle independent source and target universes. Consumer B uses one fixed complement at every point, exercising the actual order of quantifiers in the global native definition. Neither consumer substitutes a differential-only immersion definition. Anonymous examples are checked and discarded by Lean; they have no persistent declaration name to query. The actual named producer's axiom closure is queried separately, and strict/Lake receipts record the consumer checking.

## Reuse inventory and ownership boundary

At target baseline `82b5f30ce68011f1187ffa254ddda03d51bb34d2`, the independent reviewer checked all 1,661 Lean source leaves under `CriticalEmbedding/`, matching each fixed Git blob, and found no native `IsImmersionAt`, `IsImmersionAtOfComplement`, `IsImmersion` or `IsDiffImmersionAt` producer. The reuse scan additionally included the root `CriticalEmbedding.lean` and `lakefile.lean`, giving 1,663 repository Lean files with the same result. The pinned Yang dependency `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` likewise contains no equivalent chart-normal-form bridge. Issue 1 was checked through its complete 817-comment state and subsequent comments up to `7464049635` before this claim. The root's latest main read at claim time was `1fa89f9435aa79a0248ed6c41c71debd0d42faff`.

Mathlib's `IsDiffImmersionAt.of_injective_of_finiteDimensional` supplies a continuous linear left inverse to the differential. Its existing chart-immersion results imply this differential property in the forward direction, but do not produce charts in the direction needed here. Sphere Eversion's older `Immersion` structure uses smoothness plus differential injectivity as fields; its formal immersion and h-principle developments do not identify that structure with this native chart definition. Its `OpenSmoothEmbedding` includes an open image and a supplied smooth inverse, which are different hypotheses. These assets remain reusable for their original statements, but do not discharge I1.

The later general-manifold leaf I2 would transport fixed-chart ambient fderiv injectivity from mfderiv and compose the resulting chart with the actual source and target charts, including maximal-atlas membership and all domain guards. I2 is documented as an unclaimed downstream requirement, not included in this claim or this public conclusion.

The original Stress S03 owner retains the actual incidence manifold J′, the identification of its tangent space with ker[P,Q], the derivative of the actual projection, uniqueness/properness and closed embedding, the normal quotient, codimension and Thom comparison. In particular, a Euclidean I1 result alone does not prove the paper's embedded discriminant assertion. The original main theorem already states the same map's smoothness, topological embedding and metric identity; this bridge adds no new premise to that theorem.

## Fixed primary source references

All Mathlib files below are at `56a005855ea17e0b0958f73ec801ae140b0a1679`.

- [Immersion.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/Immersion.lean), Git `535373e822f5049e9bce389afa334629c395d72a`: actual chart property, constructors, complement transport, and global quantifiers.
- [ImmersionDiff.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ImmersionDiff.lean): derivative-left-inverse result and its distinct definition.
- [InverseFunctionTheorem/ContDiff.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/InverseFunctionTheorem/ContDiff.lean), Git `add6679659423f2fa4d6ac3f2150ade77e93d7ae`: the existing Cⁿ inverse function theorem.
- [ContDiff/Operations.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Operations.lean), Git `c36d516222b580b03d899cddcf972f6447575dc9`: regularity of an actual inverse.
- [ContDiff/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Defs.lean), Git `c589e5644a4a5d3317e398c306ec04bea45041fd`: order infinity and the local-to-neighborhood qualifications.
- [Normed/Operator/Banach.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Operator/Banach.lean), Git `61d3c347be5322d7ca36c088af168827f118036b`: coprodSubtypeLEquivOfIsCompl, reused directly.
- [ContMDiff/Atlas.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ContMDiff/Atlas.lean), Git `a53e487ac5a111d4b27e8f5dd42d0cb21becb383`: actual maximal-atlas membership from forward and inverse regularity.
- [FiniteDimensional/Lemmas.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean), Git `df7fee03d9459669352f630d7631741e9f96314c`: complement dimension.
- [Dimension/Finrank.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dimension/Finrank.lean), Git `fd96f2b223c7551d3618da2068b027bd7bc63520`: injective range dimension.
- [FiniteDimensional/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/FiniteDimensional/Defs.lean), Git `5a31310be11d1f1248eb1f8aa9f0959f1ba4e9de`: source finite-dimensionality from an injective linear map.
- Sphere Eversion at `33ab3d626854a0f0f04ed5772e3102d652e96475`: [differential Immersion](https://github.com/leanprover-community/sphere-eversion/blob/33ab3d626854a0f0f04ed5772e3102d652e96475/SphereEversion/ToMathlib/Geometry/Manifold/Immersion.lean), Git `61e649fb` prefix; [Global/Immersion](https://github.com/leanprover-community/sphere-eversion/blob/33ab3d626854a0f0f04ed5772e3102d652e96475/SphereEversion/Global/Immersion.lean), Git `437119c9` prefix; [Global/SmoothEmbedding](https://github.com/leanprover-community/sphere-eversion/blob/33ab3d626854a0f0f04ed5772e3102d652e96475/SphereEversion/Global/SmoothEmbedding.lean), Git `25f6564e` prefix.
- Original [Stress Phase1 nodes](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/82b5f30ce68011f1187ffa254ddda03d51bb34d2/CriticalEmbedding/Stress/Phase1/Nodes.json) preserve EmbeddedDiscriminant ownership; original [target contract](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/82b5f30ce68011f1187ffa254ddda03d51bb34d2/CriticalEmbedding/Foundations/Target.lean) remains unchanged.

## Publication and verification gates

The root and the same independent reviewer must read this full plan, exact head and existing-DAG extension back from one successfully published commit before any body is written. Uploads use the latest main as sole parent, the exact expected_sha and force=false; complete owned-tree and sibling preservation are checked. No branch is created.

After implementation, the source must pass actual strict Lean, full-type and named axiom queries, an explicit Lake target and independent fresh-prefix checking. The axiom closure may contain only propext, Classical.choice and Quot.sound; no placeholder or custom axiom can discharge a leaf. Missing imported objects are recorded as infrastructure blockers and are not reported as theorem failures or successful compilation.

The two planned imports have a source closure of 2,239 Mathlib modules and 280 other package modules. At intake, eleven Mathlib object stems were absent from this checkout: `Geometry.Manifold.Immersion`, `Analysis.Calculus.InverseFunctionTheorem.ContDiff`, `Analysis.Normed.Module.Shrink`, `Geometry.Manifold.ImmersionDiff`, `Geometry.Manifold.LocalSourceTargetProperty`, `Topology.Algebra.Module.TransferInstance`, `Analysis.Normed.Module.TransferInstance`, `Analysis.Normed.Module.ContinuousInverse`, `Topology.Instances.Shrink`, `Topology.MetricSpace.TransferInstance` and `Topology.Homeomorph.TransferInstance` (all under `Mathlib`). This is a read-only object inventory. The future preparation targets `Mathlib.Geometry.Manifold.Immersion` and `Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff` cover these dependencies under the root's existing native lock; no source or object is silently substituted.

The root alone continues native work through the existing single-queue discipline. The active fresh20 run's fifteen frozen inputs and runner remain unchanged. This plan does not add an I1 compile to that already queued run. At this checkpoint the accepted count remains eighteen; K2/K3 are frozen in the pending run, K4/Q1 and the Q1 descent consumer have no native result, and I1 has no proof body or native result. The exact paper Theorem 1 remains open. Neither phase-one publication nor isolated producer success is a stopping condition.
