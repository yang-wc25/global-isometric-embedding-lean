# Q1 downstream consumer: smooth descent of the same map

Registered as an additional consumer of the existing Q1 node in [Issue comment 7463792141](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7463792141).

This extends the existing T05-Q1 node within the BadCover subgraph with one anonymous consumer, `Q1DescentChecks.lean`. It introduces no public theorem, separate quotient construction or projective geometry claim. The complete input and output are frozen before its proof body. The original 670-byte Q1 producer head and the two consumers in `Q1Checks.lean` are unchanged. This is a source-use check of the local diffeomorphism furnished by Q1: it must recover smoothness of an already specified downstairs map from the pullback of that same map. [Q1 contract](Q1_BLUEPRINT.md) · [Actual geometry handoff](GEOMETRIC_HANDOFF.md)

## Complete consumer prefix, without a proof

The exact prefix is also in [q1-descent-declaration.txt](q1-descent-declaration.txt). The implementation will retain these bytes before adding its proof and closing the namespace.

```lean
module

import CriticalEmbedding.ThirdBatch05.SmoothQuotientCovering

open scoped Manifold ContDiff Topology

namespace CriticalEmbedding.ThirdBatch05

universe uK uE uH uM uX uG uF

example {𝕜 : Type uK} [NontriviallyNormedField 𝕜]
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type uH} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
    {X : Type uX} [TopologicalSpace X]
    {G : Type uG} [Group G] [MulAction G M]
    (π : M → X) (hq : IsQuotientCoveringMap π G)
    (hdeck : ∀ u : G, ContMDiff I I n (fun z : M => u • z))
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : X → F) (hpull : ContMDiff I 𝓘(𝕜, F) n (f ∘ π)) :
    letI : ChartedSpace H X :=
      hq.isLocalHomeomorph.chartedSpace (H := H) hq.surjective
    ContMDiff I 𝓘(𝕜, F) n f
```

## Four proof obligations in dependency order

1. Install exactly the covering-induced `ChartedSpace H X` appearing in the conclusion. Invoke `isManifold_and_isLocalDiffeomorph_of_quotientCovering` once with the same `I`, `n`, `π`, `hq` and `hdeck`. Use its second conjunct, `hπ : IsLocalDiffeomorph I I n π`. No smoothness assertion about the downstairs map or atlas is an input.
2. For a given `y : X`, use `hq.surjective y` to choose `x : M` with `π x = y`, then substitute that equality. Put `h := hπ x`. The existing local inverse `σ := h.localInverse` is smooth at `π x`; `h.localInverse_left_inv h.localInverse_mem_target` gives `σ (π x) = x`. A continuous global choice of lifts is neither used nor produced.
3. Apply `ContMDiffAt.comp_of_eq` to `hpull x`, `h.contMDiffAt_localInverse` and that point-value equality. The result is smoothness of `(f ∘ π) ∘ σ` at `π x`.
4. `h.localInverse_eventuallyEq_right` states `π ∘ σ =ᶠ[𝓝 (π x)] id`. Compose this neighborhood equality with the actual `f` and take its symmetric form. `ContMDiffAt.congr_of_eventuallyEq` then changes the composite to that same `f`. It requires the direction `f =ᶠ (...) `; it does not require the inverse identity on the entire space.

## Exact scope and reuse

The seven type universes are independent. The order is an arbitrary `n : ℕ∞ω`, including zero, finite orders, infinity and analytic order. The normed target has no finite-dimensionality or completeness assumption. No `Nonempty`, compactness, separation, boundaryless-model or group-topology hypothesis is added. If `X` is empty there is no target point to treat. Otherwise surjectivity supplies only the lift needed for the selected point. The consumer takes an actual `f : X → F`; it does not claim to construct a well-defined quotient lift from arbitrary upstairs data.

The fixed Mathlib source already supplies every step after Q1. There is no need for a new public smooth-descent wrapper. Its global `Diffeomorph.contMDiff_comp_diffeomorph_iff` requires a global diffeomorphism; a covering projection need only be surjective. Yang's existing planar antipodal descent proves the corresponding special case for its specified real ambient dimension `2C` and smooth order infinity. That specialization remains a direct reuse source for its original callers. This consumer exercises Q1's more general local inverse and the exact induced atlas.

The original Stress/P02 owner still supplies the concrete sign covering, the downstairs projector and its fiber-invariance identity, the actual projective carrier and all bundle and section identifications. The consumer can be instantiated with a continuous-linear-operator target once those data are provided. It assumes no rank, idempotence or relationship to the tautological line, and therefore cannot by itself discharge those original geometric obligations.

Fixed interfaces:

- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, [LocalDiffeomorph.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/LocalDiffeomorph.lean), Git blob `d8762f21a1b59473f4ea216e5f5b563e943112a6`: `IsLocalDiffeomorphAt.localInverse_mem_target`, `localInverse_left_inv`, `contMDiffAt_localInverse` and `localInverse_eventuallyEq_right`.
- [ContMDiff/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ContMDiff/Basic.lean), Git blob `4a3c88a106c5bceef591ae2109fb325e797b4ef4`: `ContMDiffAt.comp_of_eq`.
- [ContMDiff/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ContMDiff/Defs.lean), Git blob `9bcb5a42381639f0cee183ca0ad9d411821ef04f`: `ContMDiffAt.congr_of_eventuallyEq`.
- Pinned Yang `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, [PlanarAntipodalSmoothAtlas.lean](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/PlanarAntipodalSmoothAtlas.lean), Git blob `4de5719f485679bef11b80590d758feddfcbfac7`: `planarAntipodal_contMDiffAt_of_pullback` and `planarAntipodal_contMDiff_iff_pullback`.

The original reuse agent checked 1,663 fixed target Lean sources, all 3,784 tracked sources in the pinned Yang dependency and 9,220 pinned Mathlib sources. The target baseline was `d01c3f7a7a25701f3a7c4bf3c88d04cb76c82484`; subsequent `d534c16cfcc589b123362bd010b7ea0b6c885bc6` changed only this window's reviewed documents and evidence. The independent audit checked the assumptions, neighborhood-equality direction and ownership through Issue comment `7463714527`. No competing generic consumer claim was found. This is an extension of Q1's existing consumer coverage, not a new producer node.

## Publication and native gates

Both root and the original independent reviewer must read this complete prefix and plan back from the same published commit before implementation. The consumer remains absent as a Lean source at this phase-one checkpoint. Its future body will directly use Q1 once and the existing local-inverse interfaces. It must pass strict Lean in the same fresh-prefix environment and an explicit Lake target. Its imports add no package root or missing object beyond the three covering modules already recorded for Q1.

The declaration is an `example`, which Lean checks and then discards. It has no persistent name that can honestly be queried by a later `#print axioms`. Q1's actual named axiom closure and full type remain the separate recorded queries in `Q1Checks.lean`; this additional consumer will be recorded by its exact source and strict/Lake receipts. No consumer-source review or source-use example is counted as an executed axiom query.

Only the root runs Lean/Lake, continuing the original queue. No change is made to the active fresh20 source freeze, runner or command. The published accepted public count remains eighteen at this checkpoint; Q1 and K4 have no native result, and the exact manuscript Theorem 1 remains open.
