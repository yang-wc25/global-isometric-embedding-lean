# Actual inverse charts and Haar measure comparison

Status: auxiliary graph fixed before implementation, 2026-12-05.
Baseline: `3c062c7457e72334ad54216eae6aaa8e7902a554`; claims checked through
Issue #1 comment 7442683587 (228 entries). The actual ordinary hosts, physical
charts and sampling distributions retain their original owners. These files
only supply general measure-theoretic tools in this window's existing path.

## DAG and ownership

| Node | File / owner | Actual conclusion | Reuse |
| --- | --- | --- | --- |
| CH1 | `HaarLipschitz.lean` / definitions-reuse | An image bound between two given Haar measures, with a common normalization factor before the map, set and Lipschitz constant | `LipschitzOnWith.hausdorffMeasure_image_le`; top-dimensional Hausdorff Haar instance; Haar uniqueness |
| CH2 | `InverseChartMeasure.lean` / proof | A restricted pushforward bound from an actual left inverse and its Lipschitz bound; then actual bounded density on the same guard | CH1, `Measure.le_iff`, `map_apply_of_aemeasurable`, `restrict_apply'`, withDensity domination/absolute continuity |
| CH3 | `CompactInverseChart.lean` / root | Produce an inverse Lipschitz bound on a compact actual chart image from its inverse's C¹ regularity; obtain a finite positive domination constant | CH2; `ContDiffAt.exists_lipschitzOnWith`; `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` |

Independent review checks all normalization factors, the direction of each
measure comparison, restricted measurability, empty/zero-dimensional cases,
and the difference between a fixed-chart constant and a uniform scale bound.
No new compiler stream, descendant agent, shared definition or pin change is
part of this graph.

## CH1: normalize once, before quantifying over maps

Let `E,F` have real normed vector space structures, finite dimension, and their
Borel measurable structures. Fix additive Haar measures `μ : Measure E` and
`ν : Measure F`. Require the explicit dimension equality
`Module.finrank ℝ E = Module.finrank ℝ F`; write this dimension as `d`.
The public signature is

```text
∃ κ : ℝ≥0, 0 < κ ∧
  ∀ (L : ℝ≥0) (g : E → F) (S : Set E),
    LipschitzOnWith L g S →
      ν (g '' S) ≤ (κ : ℝ≥0∞) * (L : ℝ≥0∞)^d * μ S.
```

Neither `S` nor its image needs to be measurable: this is an outer-measure
bound. Let `H_E,H_F` be each space's top-dimensional Hausdorff measure. Haar
uniqueness gives `ν=a • H_F` and `H_E=b • μ`, with positive finite `a,b`.
Take `κ=a*b`; no division of extended reals is needed. Apply the existing
Hausdorff image inequality and use the dimension equality to align both
Hausdorff exponents. Rewrite the real exponent as the natural power `d`.

For the same space and same Haar measure, one normalization equality on both
sides gives the exact factor one. Do not assume arbitrary two Haar measures
have equal normalization. Positive multiples of real Lebesgue measure already
show that this would be false.

## CH2: preserve the same source guard and actual map

Fix the same spaces and measures as CH1. Its reverse-space image factor gives
one positive `κ` before choosing any `L,f,g,K`. For a measurable `K : Set E`,
assume

```text
AEMeasurable f (μ.restrict K)
Set.LeftInvOn g f K
LipschitzOnWith L g (f '' K).
```

Prove

```text
(μ.restrict K).map f ≤ ((κ : ℝ≥0∞) * (L : ℝ≥0∞)^d) • ν.
```

For a measurable target set `A`, the same tested preimage is
`(f ⁻¹' A) ∩ K = g '' ((f '' K) ∩ A)`. The inclusion in this direction
suffices. Restrict the inverse Lipschitz bound to the target-side subset,
apply CH1 to that actual image, and use monotonicity into `A`.
`Measure.restrict_apply'` uses measurability of `K`, so it does not demand
global measurability of `f ⁻¹' A`.

For an actual `OpenPartialHomeomorph e`, `K ⊆ e.source` supplies its left
inverse law and continuity of `e` on `K`. These produce restricted
measurability, even if the total extension of `e` is arbitrary outside its
source. Do not silently impose global measurability of this extension.

A density `ρ : E → ℝ≥0∞` bounded almost everywhere by a finite `D` on
`μ.restrict K` gives domination of the actual weighted source by
`D • μ.restrict K`. Its pushforward uses the same `f` and `K`; establish any
required weighted-source measurability via absolute continuity. This is not
a construction of a sampling algorithm or its physical density.

## CH3: derive the inverse bound on a compact image

Fix an actual `e : OpenPartialHomeomorph E F` and compact `K ⊆ e.source`.
Require `ContDiffOn ℝ 1 e.symm e.target`, or the sufficient collection of
actual C¹ germs at every point of `e '' K`. This image is compact by the
forward map's continuity on its source. Its points lie in the open target,
so inverse C¹ gives local inverse Lipschitz bounds. Use the existing compact
local-to-global Lipschitz theorem. Neither the guard nor the target must be
convex or connected.

Apply CH2 to obtain a finite coefficient. To state `∃ C>0`, enlarge a possibly
zero coefficient using `max 1 C` or `1+C`. A nonnegative continuous sampling
density on the compact source guard has a finite upper bound and can then be
included by the same weighted-source result.

## Edge cases and exact limits

- In dimension zero the natural power is `L^0=1`, including `L=0`.
  The Haar normalizations are still genuine positive scalar factors.
- An empty guard gives the zero measure. No nonempty hypothesis is needed.
- In positive dimension, a zero-Lipschitz left inverse forces the guard to
  have at most one point, so the precise coefficient can be zero. The
  positive-existential presentation must enlarge it rather than falsely prove
  that this coefficient is positive.
- A homeomorphism alone is insufficient: `x↦x³` on `[-1,1]` pushes Lebesgue
  mass `2*t^(1/3)` into `[-t,t]`. No fixed finite multiple of its length
  `2*t` bounds this for all small positive `t`.
- Individual smooth inverses do not supply a uniform scale constant:
  `e_h(x)=h*x` has an inverse Lipschitz factor `1/h`. Its measure domination
  cannot be bounded uniformly as positive `h` tends to zero.

Thus a geometric caller still has to construct its actual chart, guard and
regularity, and supply a common inverse bound when a parameter-uniform or
scale-uniform estimate is needed. These are not additional assumptions on
the eventual global embedding theorem; they remain intermediate production
obligations in the original dependency graph.
