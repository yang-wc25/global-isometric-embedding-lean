# AH26 candidate: restrict the same family to a common smooth readout

This is a pre-implementation plan, not a registered or compiled result.
Only `ReferenceImmersion/Chart.lean` and one public declaration are proposed.
It consumes an already selected family; it does not select another implicit
branch or repeat the original P04 implicit-function producer.

## Exact proposed interface

```lean
open Set Filter Topology
open scoped ContDiff

theorem exists_smooth_family_readout_restriction
    {P E Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (σ : P × Z → E) (Ψ : E → Z) (p₀ : P) (z₀ : Z)
    {U : Set P} {W : Set Z} {X : Set E}
    (hU : IsOpen U) (hp : p₀ ∈ U)
    (hW : IsOpen W) (hz : z₀ ∈ W)
    (hX : IsOpen X) (hx : σ (p₀, z₀) ∈ X)
    (hσ : ContDiffOn ℝ ∞ σ (U ×ˢ W))
    (hleft : ∀ p ∈ U, ∀ z ∈ W, Ψ (σ (p, z)) = z)
    (hΨ : AnalyticAt ℝ Ψ (σ (p₀, z₀))) :
    ∃ (U' : Set P) (W' : Set Z) (X' : Set E),
      IsOpen U' ∧ p₀ ∈ U' ∧ U' ⊆ U ∧
      IsOpen W' ∧ z₀ ∈ W' ∧ W' ⊆ W ∧
      IsOpen X' ∧ σ (p₀, z₀) ∈ X' ∧ X' ⊆ X ∧
      AnalyticOnNhd ℝ Ψ X' ∧ MapsTo σ (U' ×ˢ W') X' ∧
      ContDiffOn ℝ ∞ σ (U' ×ˢ W') ∧
      ∀ p ∈ U', ∀ z ∈ W',
        ContDiffAt ℝ ∞ (fun y => σ (p, y)) z ∧
        ContDiffAt ℝ ∞ Ψ (σ (p, z)) ∧
        Ψ ∘ (fun y => σ (p, y)) =ᶠ[𝓝 z] id ∧
        (fderiv ℝ Ψ (σ (p, z))).comp
          (fderiv ℝ (fun y => σ (p, y)) z) = ContinuousLinearMap.id ℝ Z ∧
        Function.Injective (fderiv ℝ (fun y => σ (p, y)) z)
```

The only analytic assumption concerns the one fixed ambient readout at the
reference image. Perturbed slices of σ are merely jointly smooth. No
finite-dimensionality, nontriviality or completeness of P or E is requested.
Completeness of Z is the existing Mathlib hypothesis converting analyticity
of the readout into arbitrary-order smoothness; the actual geometric Z is
finite-dimensional and already supplies it.

## Fine dependency graph and direct reuse

1. Mathlib `AnalyticAt.eventually_analyticAt` and `mem_nhds_iff` give an
   open neighborhood B of the reference image where the same Ψ is analytic.
   Set X'=X∩B. This proves the ambient inclusion and analytic readout.
2. The given joint smoothness on the open product U×W gives continuity
   of the same σ at (p₀,z₀). Pull back X' through this continuity and use
   `mem_nhds_prod_iff'` to obtain an open rectangle around (p₀,z₀).
   Intersect its factors with the original U and W. No function is changed.
3. Restrict the original joint smoothness to this rectangle. At each point,
   compose its `ContDiffAt` statement with y↦(p,y) to get the true slice
   smoothness. The image membership and step 1 give smoothness of Ψ there.
4. The original identity on W' and openness of W' give the actual inverse
   germ at every selected z. Apply the ordinary chain rule, germ equality
   of derivatives and `fderiv_id` to obtain the displayed split derivative.
   Applying that identity to vectors proves injectivity.

No generic inverse-function, constant-rank, analytic identity, finite jet,
measure or Hausdorff theorem is reimplemented. The two calculus imports
are Mathlib Analysis.Analytic.ChangeOrigin and the existing ContDiff
calculus API; an exact import choice will be checked before compilation.

## Concrete consumers and ownership

AH18 and AH19 produce an actual joint family and an original readout with
the displayed identity, but their public conclusions do not assert that Ψ
is smooth at every image point of their returned X. The same hΨ at the
reference image is available from their hypotheses. This restriction keeps
their very same σ (their ψ), so the equation, designated-readout uniqueness,
reference-slice equality and reference quadratic detection all restrict
to U' and W'. There is no attempt to infer that every zero of the original
equation has readout in W'.

For AH19, one may apply the restriction with its already selected material
neighborhood V₀. A later consumer can choose a smaller positive closed
angular ball inside W' and inside the old ball. Its model sublevel estimate
then follows by measure monotonicity on that same original family. This
plan does not itself claim the old whole compact ball survives the shrink.

AH20 can consume the resulting genuine smooth inverse germs at all points
of that smaller guard. B07 retains the parameter-uniform Hausdorff producers
HD5/HD6; the original owners retain the physical equation and its allowed
normal surjectivity, moving kernel identity and actual sampling density.
The latest local published-source search found no declaration with this
same common-readout restriction. A fresh Issue review, independent static
review and explicit registration are required before any source is written.
