# Smoothness of the sampled slow coefficients in the original bundle

The two coefficients in `sampled_family_frequency_coefficients` are already covered by Mathlib's section operations. Fix a frequency and a sample index. Each entry in the real coefficient table is a scalar **constant in the slow variable**. Apply `ContMDiff.const_smul_section` to the corresponding actual sample section, then `ContMDiff.sum_section` to the finite family. Both operations return maps into the *same original bundle total space*, in its given charted structure. An additional public closure theorem would duplicate these two operations. The complete local consumer below specifies their use with the exact sampled coefficient expressions. This is a source-level reuse review. [Coefficient definitions in the second consumer](TORUS_APPROXIMATION_PACKET_PLAN.md) · [Pinned section operations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.lean#L138)

## Verified source interfaces

| Source declaration or use | Parameters and conclusion |
| --- | --- |
| `ContMDiff.const_smul_section` | For a section `s : (y : Y) → V y` and a fixed field scalar `a`, `hs : CMDiff n (T% s)` gives `CMDiff n (T% (a • s))`. Its scalar parameter is implicit and can be selected with `(a := c)`. The scalar action on the section evaluates to `c • s y` in the original fiber. |
| `ContMDiff.sum_section` | With `t : ι → (y : Y) → V y` and `s : Finset ι`, its only explicit proof argument is `∀ i ∈ s, CMDiff n (T% (t i ·))`. The result is `CMDiff n (T% (fun y ↦ ∑ i ∈ s, t i y))`. The result already sums in `V y`. Its empty-finset proof uses the genuine zero section. |
| `ContMDiffOn.const_smul_section` and `ContMDiffOn.sum_section` | The same constancy-in-the-base and finite-sum argument works on one specified subset if only chart-local input sections are available. The pinned file also provides pointwise and within-at versions. |
| Existing B05 and original consumers | In B05, `HemisphereApproximation.lean` and `TwoLineElection.lean` use precisely the finite sum of real constant multiples of actual sections. The original Installation `FourPartDebit.lean` consumes smooth finite section sums and constant scaling in native tensor fibers. Pinned globalEmbedding constructs `positiveRootFrameSection` by the same finite sum operation on actual tangent sections with even base-varying scalar weights. |

The pinned declarations assume a charted base, a model with corners, a normed model fiber, the total-space and fiber topologies, a fiber bundle, and fiberwise additive and scalar actions making a vector bundle. Their operations section does not introduce a further `ContMDiffVectorBundle`, `IsManifold`, completeness, finite-dimensionality, inner product or compactness premise. Any such assumptions used to *obtain* the individual sample sections are separate inputs at their producer. The arbitrary-order `n : ℕ∞ω` in the source includes `∞`. [Full variable context](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.lean#L27) · [Pinned sum and empty case](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.lean#L151) · [B05 finite section sum](HemisphereApproximation.lean#L65) · [B05 election](TwoLineElection.lean#L132) · [Original Installation](../Installation/FourPartDebit.lean#L157) · [Pinned globalEmbedding](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/SmoothCoframeNormalization.lean#L130)

## Complete candidate consumer type

This anonymous reader type keeps the very `τ` and `p` supplied by the sampling theorem. Its smoothness assumption is only for those actual sections at the selected angles. `P` need not be finite for this algebraic use of a given table. The upstream selection of the tables uses its existing `[Fintype P]`. Each pair of smoothness conclusions holds for every frequency, so it can also be restricted immediately to an upstream common finite support `S`.

```lean
import CriticalEmbedding.Installation.TerminalHaar
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section

open Bundle
open scoped BigOperators ContDiff Manifold
open CriticalEmbedding.Installation.TerminalHaar

example {G H Y W : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
    {I : ModelWithCorners ℝ G H} [TopologicalSpace Y] [ChartedSpace H Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : Y → Type*} [∀ y, TopologicalSpace (V y)]
    [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
    [TopologicalSpace (TotalSpace W V)] [FiberBundle W V] [VectorBundle ℝ W V]
    {P : Type*} {m : ℕ}
    (τ : Fin m → AngularTorus P)
    (p : Fin m → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ))
    (F : (y : Y) → AngularTorus P → V y)
    (hτ : ∀ j, ContMDiff I (I.prod 𝓘(ℝ, W)) ∞
      (fun y => TotalSpace.mk' W (E := V) y (F y (τ j)))) :
    let a : (P → ℤ) → (∀ y, V y) := fun k y =>
      ∑ j, (p j).1 k • F y (τ j)
    let b : (P → ℤ) → (∀ y, V y) := fun k y =>
      ∑ j, (p j).2 k • F y (τ j)
    ∀ k : P → ℤ,
      ContMDiff I (I.prod 𝓘(ℝ, W)) ∞
        (fun y => TotalSpace.mk' W (E := V) y (a k y)) ∧
      ContMDiff I (I.prod 𝓘(ℝ, W)) ∞
        (fun y => TotalSpace.mk' W (E := V) y (b k y))
```

For the first conjunct take `s := (Finset.univ : Finset (Fin m))` and `t := fun (j : Fin m) (y : Y) => (p j).1 k • F y (τ j)` in `ContMDiff.sum_section`. Its pointwise premise is exactly `fun j _ => (hτ j).const_smul_section (a := (p j).1 k)`. For the second conjunct the same application uses `(p j).2 k`. These expressions allow negative or zero scalars and an empty sample index. There is no further selection of samples, coefficients, norms or coordinates.

## Application boundaries

- For a native Hom bundle use its actual model fiber `W₁ →L[ℝ] W₂` and fiber `V y := U₁ y →L[ℝ] U₂ y`. The property in the candidate type then refers to precisely the native Hom total space. If the available input describes the action on a source total space instead, B05 already supplies `contMDiff_bundleHom_iff_totalSpace` under its own finite-dimensional source-model hypothesis. The coefficient-sum step itself adds no finite-dimensionality requirement. [Pinned Hom bundle](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/Hom.lean#L125) · [Existing evaluation criterion](HomEvaluation.lean#L31)
- If a sampler is given as a jointly smooth section of the actual pullback over `Y × Θ`, composition along `y ↦ (y, τ j)` initially still lands in the *pullback* total space. B05's `contMDiff_into_pullback_iff` projects its smooth lift into the original total space; that lift at a constant angle is the `hτ j` used above. Its own hypotheses and the existing charted structures on the parameter product apply to that separate upstream operation. [Actual pullback lifting criterion](PullbackKernelAtlas.lean#L33) · [Material Hom lift identification](MaterialRowPullback.lean)
- The part of the second consumer that gives an unconditional equality of evaluated vectors is fiberwise finite algebra. The norm-error implication needs the two bounds in that consumer. The section regularity here requires the displayed actual sample-section smoothness and supplies only the slow-variable regularity of `a k` and `b k`. It makes no inference of physical bounds, joint regularity from unrelated pointwise information, or an endpoint construction. [Dependency and precise public quantifier order](TORUS_APPROXIMATION_PACKET_PLAN.md)
