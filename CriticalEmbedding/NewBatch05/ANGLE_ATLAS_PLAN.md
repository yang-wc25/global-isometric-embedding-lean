# Smooth charts on the original period-`2π` angle

## Status and physical type

This candidate concerns the existing type `Real.Angle` and the existing map
`Real.Angle.toCircle`. It has no Lean implementation or verification receipt.
The proposed path for later claims review is `NewBatch05/AngleAtlas.lean`.

The manuscript writes the parameter space as `(M × I) × 𝕋^p` at line 1481.
`Installation.TerminalHaar.AngularTorus P` is definitionally `P → Real.Angle`.
Pinned Mathlib defines `Real.Angle := AddCircle (2 * Real.pi)`, with its quotient
topology and normed additive group. `AddCircle.homeomorphCircle'` is a global
homeomorphism from this exact quotient to the complex unit circle. Its forward
function is literally `Real.Angle.toCircle`; its inverse takes the complex
argument, then its class modulo `2π`. Both functions are already continuous.
In particular
`AddCircle.homeomorphCircle'_apply_mk (x : ℝ)` evaluates to `Circle.exp x`.
The equality is in radians on the existing physical quotient.

## Pinned reuse and scope

The inventory checked the ordinary global `Homeomorph` namespace separately
from `OpenPartialHomeomorph` and `PartialHomeomorph`, along with
`ChartedSpace`, `HasGroupoid`, `IsManifold`, `Diffeomorph` and the angle,
circle, locally homeomorphic quotient and finite-product modules. The sources
were the pinned Mathlib and globalEmbedding dependencies and the synchronized
critical-embedding repository.

| Available declaration | Exact role |
| --- | --- |
| Mathlib `AddCircle.homeomorphCircle'`, `Analysis/SpecialFunctions/Complex/Circle.lean:421` | Gives the exact homeomorphism, forward and inverse, with no period rescaling |
| Mathlib `Geometry/Manifold/Instances/Sphere.lean:570–594` | Gives `ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle`, `IsManifold (𝓡 1) ω Circle`, the analytic Lie group, and `contMDiff_circleExp` |
| Mathlib `Homeomorph.chartedSpace`, `Geometry/Manifold/ChartedSpace.lean:611` | Provides a charted space by pushing an atlas through a surjective local homeomorphism with chosen local inverses. Its output type is `ChartedSpace` |
| Mathlib `OpenPartialHomeomorph.singletonChartedSpace`, `Geometry/Manifold/HasGroupoid.lean:217`, and `ChartedSpace.comp`, `Geometry/Manifold/ChartedSpace.lean:293` | Produce the explicit transported one-dimensional atlas from the same global angle homeomorphism and the existing Circle atlas |
| Mathlib `Homeomorph.transOpenPartialHomeomorph_eq_trans` and `Homeomorph.transOpenPartialHomeomorph_symm_trans`, `Topology/OpenPartialHomeomorph/Composition.lean:213,242` | Identify the two concrete presentations of a transported chart and give exact equality of open partial transitions, including source and target |
| Mathlib `StructureGroupoid.compatible`, `HasGroupoid.lean:43`, and `IsManifold.mk'`, `IsManifold/Basic.lean:784` | Transmit existing Circle compatibility to the displayed transported atlas |
| Mathlib `contMDiffAt_of_mem_maximalAtlas` and `contMDiffAt_symm_of_mem_maximalAtlas`, `ContMDiff/Atlas.lean:76,80` | Prove smoothness of a chart and of its inverse where each is defined |
| globalEmbedding `GlobalEmbedding.Paper.freeFiniteProductChartedSpace`, `free_finite_product_model_eq`, `free_finite_product_isManifold`, `FreeFiniteProductManifold.lean` | Supply the literal finite Pi atlas and its manifold proof on the ordinary Pi vector model, including the empty index type |

The search did not locate a general declaration returning smooth compatibility
and a same-function diffeomorphism for `Homeomorph.chartedSpace`, or a
specialized one for `Real.Angle`. Mathlib's `Instances/Quotient.lean` gives a
charted space for a properly discontinuous group action and lists the general
smooth-manifold and smooth-projection assertions as TODOs. The registered
globalEmbedding `periodic_flat_torus_isManifold` and
`periodic_flat_torus_projection_contMDiff` already treat the actual **period-one**
`PiLp 2 (fun _ : Fin a => AddCircle (1 : ℝ))` in their explicit quotient atlas.
The proposed angle proof uses the existing period-`2π` homeomorphism directly.

## Candidate typed interface

The five proposed declarations specialize to the physical angle. The source
keeps its existing topology. Chart instances appear locally in each statement,
so downstream consumers can select the same chart data explicitly. The order
parameter can be any `n : ℕ∞ω`, including analytic and smooth order.

```lean
open Manifold
open scoped ContDiff

noncomputable def realAngleChartedSpace :
  ChartedSpace (EuclideanSpace ℝ (Fin 1)) Real.Angle

theorem realAngle_isManifold (n : ℕ∞ω) :
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Real.Angle := realAngleChartedSpace
  IsManifold (𝓡 1) n Real.Angle

noncomputable def realAngleCircleDiffeomorph (n : ℕ∞ω) :
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Real.Angle := realAngleChartedSpace
  Diffeomorph (𝓡 1) (𝓡 1) Real.Angle Circle n

theorem realAngleCircleDiffeomorph_apply (n : ℕ∞ω) (θ : Real.Angle) :
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Real.Angle := realAngleChartedSpace
  realAngleCircleDiffeomorph n θ = θ.toCircle

theorem realAngleCircleDiffeomorph_symm_apply (n : ℕ∞ω) (u : Circle) :
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Real.Angle := realAngleChartedSpace
  (realAngleCircleDiffeomorph n).symm u = ((Complex.arg (u : ℂ) : ℝ) : Real.Angle)
```

## Proof dependencies

**Local chart data.** Write E for `EuclideanSpace ℝ (Fin 1)` and
e for `(AddCircle.homeomorphCircle' : Real.Angle ≃ₜ Circle)`. First
install the existing singleton chart `e.toOpenPartialHomeomorph`
from the original angle to Circle as an intermediate
`ChartedSpace Circle Real.Angle`. Its source is the entire angle space.
Then `ChartedSpace.comp E Circle Real.Angle` uses the existing
`ChartedSpace E Circle` to give `realAngleChartedSpace`. The singleton
uses this same e at every point. The composite distinguished chart at θ is
`e.toOpenPartialHomeomorph.trans (chartAt E (e θ))`. Its atlas consists of
all `e.toOpenPartialHomeomorph.trans c` for `c ∈ atlas E Circle`, since
the first factor of `ChartedSpace.comp`'s image2 is the singleton {e}.
The imported constructors discharge the source-cover and topology obligations.

**Transition compatibility.** Rewrite the displayed representative of a chart
as `e.transOpenPartialHomeomorph c`. For any two original Circle charts c,d,
Mathlib's `Homeomorph.transOpenPartialHomeomorph_symm_trans e` gives the identity

```lean
(e.transOpenPartialHomeomorph c).symm.trans (e.transOpenPartialHomeomorph d)
  = c.symm.trans d
```

This is equality of the open partial homeomorphisms themselves. In particular it
retains the true overlap, so no chart extensions are asserted smooth globally.
Eliminate membership in the composite atlas via image2 and singleton membership.
Transmit `(contDiffGroupoid n (𝓡 1)).compatible hc hd` using the identity.
The existing `IsManifold (𝓡 1) ω Circle` supplies order n by
`IsManifold.of_le le_top`. The resulting `HasGroupoid` on the angle atlas
gives `realAngle_isManifold n` via `IsManifold.mk'`.

**The same two functions are smooth.** Fix θ, take `c := chartAt E (e θ)`
and `χ := e.transOpenPartialHomeomorph c`. The two charts belong to the
respective atlases. Membership in the maximal atlases follows from
`IsManifold.subset_maximalAtlas`. On the open neighborhood
`e ⁻¹' c.source` the identity `c.symm (χ y) = e y` holds by the original
chart inverse law. Since θ belongs to this neighborhood, χ is smooth at θ
and c.symm is smooth at χ θ. Compose and use
`ContMDiffAt.congr_of_eventuallyEq` to conclude smoothness of e there.

For u in Circle use `c := chartAt E u` and the same transported χ. On
`c.source`, the identity `χ.symm (c v) = e.symm v` follows from the
same inverse law. The point c u lies in the target of χ. Compose the
smoothness of c at u and χ.symm at c u, then use the open neighborhood
again. Package the two proofs with `toEquiv := e.toEquiv`. The requested
evaluation formulas are the two existing functions of e. The global real
representative projection `ℝ → Real.Angle` also has the pointwise factorization
`e.symm ∘ Circle.exp`, by `homeomorphCircle'_apply_mk` and the inverse law.
That observation describes compatibility with the physical quotient and
does not add a sixth public declaration to this candidate.

## Finite products and manuscript boundary

For `[Fintype P]`, select the proved angle chart and its manifold instance for
each coordinate. Apply `free_finite_product_isManifold` with
`E i = EuclideanSpace ℝ (Fin 1)`, `M i = Real.Angle`. The actual base is
`P → Real.Angle`, exactly `TerminalHaar.AngularTorus P`, with its
original product topology. The output model is
`𝓘(ℝ, P → EuclideanSpace ℝ (Fin 1))`.
`Module.finrank_pi_fintype` and `finrank_euclideanSpace_fin` give real
model dimension `Fintype.card P`, including P empty. Existing
`TerminalHaar.compactAngle` and standard Pi compact/Hausdorff instances supply
the topological hypotheses for the later marked-base theorem. No new Pi
manifold theorem is proposed.

Coefficients retains integer character and tangent detection, Installation
retains its angular Haar measure and native character jets, and Stress and
Incidence retain the physical held row, its smoothness and its rank.
This candidate provides the angle chart and the identification of its
existing functions. Fresh Issue ownership review and registration by the root
remain prerequisites to any implementation within this coordinated project.
