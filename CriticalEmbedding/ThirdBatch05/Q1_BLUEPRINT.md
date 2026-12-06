# Q1: smooth structure of the actual quotient covering

**Phase one, registered before proof.** Claim [7463117653](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7463117653) adds one complementary generic leaf to this window's existing BadCover subgraph. The sole producer is `SmoothQuotientCovering.lean`; the independent consumer is `Q1Checks.lean`. This packet contains no Q1 Lean body or native result. Both complete readbacks must precede implementation.

The exact public head is also frozen verbatim in `q1-declaration.txt`: 670 UTF-8 bytes, Git `41d8a1ea5f90b4f262ef607a3f6e8b8d29ca9391`, SHA256 `f791f2ea3b4614efa513258a7c0199e9f6280c2b2a43c319fc2746e48564f5ac`.

## Sole proposed public declaration

```lean
module

public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

public section

namespace CriticalEmbedding.ThirdBatch05

open scoped Manifold ContDiff Topology

theorem isManifold_and_isLocalDiffeomorph_of_quotientCovering
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    {M X : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I n M] [TopologicalSpace X]
    {G : Type*} [Group G] [MulAction G M]
    (π : M → X) (hq : IsQuotientCoveringMap π G)
    (hdeck : ∀ u : G, ContMDiff I I n (fun z : M => u • z)) :
    letI : ChartedSpace H X :=
      hq.isLocalHomeomorph.chartedSpace (H := H) hq.surjective
    IsManifold I n X ∧ IsLocalDiffeomorph I I n π
```

The first conjunct is the existing definition of the smooth atlas property on the specified charts. The second conjunct has `IsLocalDiffeomorph.contMDiff` as an immediate consequence. The chart instance comes entirely from the given `hq`. For the native orbit projection and the covering witness constructed by Mathlib, `MulAction.instChartedSpaceQuotient` uses the same `IsLocalHomeomorph.chartedSpace`. Choice is applied to proofs of the same right-inverse proposition, so proof irrelevance identifies the resulting atlas. The head also accepts a different literal quotient presentation after verifying its covering witness.

## Five private obligations and the final constructor

For these statements put `h := hq.isLocalHomeomorph`, `L a := h.localInverseAt a`, and let `σ := hq.surjective.hasRightInverse.choose`. The proof of the right-inverse property is `hq.surjective.hasRightInverse.choose_spec`. Once the conclusion mentions `X` as a differentiable space, it uses exactly the chart instance in the public head.

1. **A lift of a projected point agrees locally with one deck map.** For each `a z : M` and `hz : π z ∈ (L a).source`, prove `ContMDiffAt I I n (fun w : M => L a (π w)) z`. The equal fibers of `L a (π z)` and `z` give one `u : G` with `u • z = L a (π z)`. By continuity of this one deck map, nearby `u • w` belong to the open target of `L a`. The inverse identity on that target gives `L a (π w) = u • w`. Use `IsQuotientCoveringMap.apply_eq_iff_mem_orbit`, `IsQuotientCoveringMap.map_smul`, `IsLocalHomeomorph.apply_localInverseAt_of_mem`, `IsLocalHomeomorph.localInverseAt_symm`, `OpenPartialHomeomorph.right_inv` and `ContMDiffAt.congr_of_eventuallyEq`. The deck element may depend on the point; no connectedness argument enters.
2. **Two covering sheets give a smooth transition upstairs.** For every `a b : M` put `T := (L a).symm.trans (L b)`. Prove `ContMDiffOn I I n T T.source ∧ ContMDiffOn I I n T.symm T.target`. The forward map equals `fun w => L b (π w)` on its source by `IsLocalHomeomorph.localInverseAt_symm`. Source membership supplies the domain test from Step 1. For the reverse transition exchange `a` and `b`, using `OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm`. Both sides are calculated upstairs.
3. **Compatibility for every pair in the specified atlas.** Prove `IsManifold I n X`. Its atlas has precisely the maps `(L (σ q)).trans (chartAt H (σ q))`, by `IsLocalHomeomorph.chartedSpaceOfRightInverse`. Write `c_a = chartAt H a`. The transition associated to two such members is `c_a.symm.trans (T.trans c_b)`, after `OpenPartialHomeomorph.trans_assoc` and `OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm`. Apply `symm_trans_trans_mem_contDiffGroupoid_of_contMDiffOn` with `IsManifold.chart_mem_maximalAtlas` twice and both results of Step 2. This supplies the `HasGroupoid.compatible` field of `IsManifold`. Use this proven instance locally below.
4. **Smoothness of the projection in the native target chart.** Prove `ContMDiff I I n π`. For each `z : M`, put `q := π z` and `a := σ q`. Then `π a = q` and `L a q = a`. The criterion `contMDiffAt_iff_target` asks for continuity of `π`, already in `hq`, and smoothness of `extChartAt I q ∘ π`. The latter is `I ∘ c_a ∘ (fun w => L a (π w))`. Compose Step 1, `contMDiffAt_of_mem_maximalAtlas` for the upstairs chart, and `ModelWithCorners.contMDiff`. The membership for Step 1 comes from `IsLocalHomeomorph.apply_self_mem_localInverseAt_source` and the right-inverse property.
5. **Smoothness of each actual covering inverse.** Prove `∀ b : M, ContMDiffOn I I n (L b) (L b).source`. For `q ∈ (L b).source` take `a := σ q`. On the open source of `chartAt H q`, the distinguished inverse `L a` agrees with `c_a.symm ∘ chartAt H q` by `c_a.left_inv`. The chart at `q` is smooth by Step 3, and the upstairs inverse chart is smooth by `contMDiffAt_symm_of_mem_maximalAtlas` at the image of `q`. This proves `ContMDiffAt I I n (L a) q`. Compose it with the upstairs germ `fun w => L b (π w)` from Step 1 at `a`. By `π ∘ L a = id` on `(L a).source`, the result agrees with `L b` on a neighborhood of `q`. Use `IsLocalHomeomorph.localInverseAt_apply_self`, `IsLocalHomeomorph.apply_localInverseAt_of_mem` and `ContMDiffAt.congr_of_eventuallyEq`. This argument works for every model with corners without extending a derivative off the model range.

For each `z : M`, construct the `PartialDiffeomorph I I M X n` with partial equivalence `(L z).symm.toPartialEquiv`, its actual open source and target, and the forward and inverse smoothness from Steps 4 and 5. The forward map agrees with `π` by `h.localInverseAt_symm z`; `h.self_mem_localInverseAt_target` places `z` in the source. This is the existential in `IsLocalDiffeomorphAt`. The dependency order is 1 → 2 → 3, 1 and the native chart → 4, 1 and 3 → 5, then 4 and 5 → local diffeomorphism. Smoothness of the projection or of the downstairs inverse is never assumed during Steps 1–3.

## Assumptions, risk and downstream boundary

The smoothness order includes zero, finite orders, infinity and analytic order. The assumption on the action is smoothness of each fixed deck map. The head has no topology on the group, no norm on the actual manifolds, no finite dimensionality, compactness, boundarylessness, nonempty condition or extra separation condition. A concrete call may use local compactness, Hausdorffness and proper discontinuity to construct `hq`; those are upstream hypotheses of that construction. A free smooth action without the given quotient-covering condition does not supply the sheet comparison.

The main elaboration risks are preserving exactly the chosen chart instance when expanding atlas membership, explicitly naming the common right inverse, and keeping `OpenPartialHomeomorph` symmetry and association on their correct source and target. In Step 5, the neighborhood equality for the native chosen inverse uses the source of the *composite* chart, which ensures the upstairs chart inverse is evaluated in its target. No theorem about unrestricted Euclidean derivatives or an inverse function theorem is needed. A reasonable initial implementation estimate is 100–150 Lean lines, subject to actual compilation.

For a P02 application the carrier is literally `Quotient (antipodalSetoid V)`. Its projection can be given the required covering witness by `Topology.IsQuotientMap.isQuotientCoveringMap_of_properlyDiscontinuousSMul` once the owner supplies the genuine sign action and verifies that equality of its projection is the orbit relation. P02 already states algebraic equivalence and continuous local unit lifts. Identifying all actual projective dimensions, the sign model, the torus product, the smooth bundle and the compression section remains with the geometry owner. The existing Yang smooth quotient chain is already complete for its own real ambient dimension twice a complex dimension.

## Fixed source records

- Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. `Geometry/Manifold/Instances/Quotient.lean` blob `ad47eba40579275e63276759b4fc2ff9b1ec00c0`, lines 23–26 and 47–50. `Geometry/Manifold/ChartedSpace.lean` blob `7bfc282a369faf220cc2ee614640eb698d59a4d9`, lines 590–607.
- `Topology/Covering/Quotient.lean` blob `62ace00f5476274b72aca3e03a9b160c8ac2e5b1`, lines 36–39, 70, 241, 264 and 283. `Topology/IsLocalHomeomorph.lean` blob `fd7cd8b2c2a980990288e38ec25c88bae9c2f3af`, lines 285–317.
- `Geometry/Manifold/ContMDiff/Atlas.lean` blob `a53e487ac5a111d4b27e8f5dd42d0cb21becb383`, lines 65–83 and 194–201. `Geometry/Manifold/ContMDiff/Defs.lean` blob `9bcb5a42381639f0cee183ca0ad9d411821ef04f`, lines 288–291. `Geometry/Manifold/LocalDiffeomorph.lean` blob `d8762f21a1b59473f4ea216e5f5b563e943112a6`, lines 81–86, 160–161 and 324–325.
- Pinned Yang dependency `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. `src/Foundations/GlobalEmbedding/Paper/PlanarAntipodalSmoothAtlas.lean` blob `4de5719f485679bef11b80590d758feddfcbfac7`. The existing deck germ `planarAntipodalLocalLift_contMDiffAt` is the concrete model for Step 1, followed there by `planarRealProjectiveIsManifold`, `planarAntipodalProjection_contMDiff`, and `planarAntipodalLocalInverse_contMDiffOn`.

## Ownership and independent intake evidence

Root intake at `7c85327330576c8e638509d8cee4cec5bcf3f434` read the complete root, CriticalEmbedding and owned subtree. All six checked root controls/pins and the owned subtree `7910e6d50e1bf43add7d68c3ad785f74f79494eb` matched the previous publication. There is no root AGENTS or claims directory. The same original audit agent read 15 complete relevant subtrees and checked 466 production-source/claim-plan items (453 local Git-blob matches plus 13 complete fixed-commit reads). The same reuse agent scanned 1,660 target Lean files (1,652 exact local Git blobs plus eight complete fixed-commit blobs), and all 3,784 tracked Lean files of the pinned globalEmbedding dependency. Issue history and increments were checked through 772 comments, last `7463090915`, before this claim. No equivalent generic producer or competing claim was found.

The independent review identified a necessary atlas boundary: an assertion for an arbitrary previously installed target atlas is false. For example, the identity covering of the real line and a target one-chart atlas with coordinate `x ↦ x^3` do not make the projection a local C¹ diffeomorphism at zero. Q1 binds the target to the literal covering-induced atlas and does not assume a smooth structure that is being proved.

The original Stress/P02 ownership includes the actual projective quotient, sign-action covering witness, all-dimensional projective charts, torus product, vector bundle and section. NewBatch05's Real.Angle atlas and diffeomorphism, NewBatch01's actual pencil-host charts, and the other windows' matrix/Gram quotient lemmas are distinct existing nodes. Q1 provides a general library input to those owners and does not change their paths or hypotheses. K4 can consume the resulting geometric smoothness once the original owner supplies its actual section data; no direct K4-to-Q1 implementation dependency is asserted.

Additional fixed Yang checks: the periodic torus manifold, projection, and binary descent source blobs are respectively `952a06467f8ace122d32b9efc58eb4b22b9fd20e`, `bfb6bbe22474f62e9e98b813715837586abc7dce`, and `8f7a7eb740b94b6a775571b519788a0c6e5a5484`. They retain arbitrary smoothness order but fix the periodic lattice action and PeriodOneTorus carrier. They cannot instantiate Q1's arbitrary quotient covering. The PlanarAntipodal chain is already complete on its own model. Its local deck argument is a mathematical reuse reference; the generalized atlas proof will call Mathlib's existing groupoid lemma directly. Mathlib is Apache-2.0. The pinned Yang repository has no blanket root license found and records third-party notices separately, as already recorded in REUSE.md; no Yang implementation is copied into this phase-one packet. No lakefile or manifest change is needed because both dependencies are already directly pinned.

## Verification gates and current queue

The independent reader must check the full universe-polymorphic type, consume both conjuncts with the same projection and exact induced atlas, and exercise compatibility with the existing `MulAction.instChartedSpaceQuotient` in a standard orbit-quotient application. Its actual `#print axioms` must contain only the standard Lean axioms. No reader source, static inspection or cached object is counted as a successful query.

Only the coordinator runs Lean/Lake. The current single session `34458` is the unchanged fresh20-01 queue, with 12 strict modules followed by explicit Lake targets and 15 frozen source/configuration inputs. At the latest real poll before this packet it had no new output after WAITING_FOR_SHARED_LOCK, no strict receipts and no summary. Q1 and K4 are outside those inputs. Q1 follows the existing queue and actual K4 work; no additional native queue is opened. Future source release requires actual strict/fresh/type/axiom and explicit Lake results, preservation of the frozen head, latest-main non-force expected-SHA upload, and two full immutable-commit readbacks.

The published accepted count remains eighteen. K2/K3 are pending in the existing native queue; K4 is a complete statically reviewed local candidate with zero native result. None of these records proves the prescribed-metric endpoint, which remains open.

## Q1 same-map smooth descent consumer

[Q1_DESCENT_BLUEPRINT.md](Q1_DESCENT_BLUEPRINT.md) adds one anonymous downstream
consumer, `Q1DescentChecks.lean`, under this existing node. Its complete frozen
prefix is `q1-descent-declaration.txt` (927 UTF-8 bytes; Git
`82489e3e5b7022e1be6741be6d41ea72383849b6`; SHA-256
`c24eeed4cf21c11bcc5de3871cccb9d1c0b5924c2a4cac647efaa09201008253`).
The same covering and induced chart instance are used to recover smoothness
of an actual `f : X → F` from smoothness of `f ∘ π`, for arbitrary normed
scalar-field target `F` and the existing order `n`. Q1 is invoked once and
its actual local inverse gives the required neighborhood identity. The
producer head and the two original consumers remain unchanged. This adds
zero public names and no concrete projective or Stress ownership. Both
full plan readbacks precede the new anonymous body; strict and explicit Lake
results are still required. An anonymous example has no persistent name for
an axiom query; the Q1 public axiom closure is queried by its existing reader.
