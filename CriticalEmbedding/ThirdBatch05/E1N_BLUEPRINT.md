# E1N: naturality of the actual single-sphere formula

This is one algebraic refinement of the already claimed E1 leaf, within
`CriticalEmbedding/ThirdBatch05/`. Both the reuse and independent audit roles
reviewed the exact head before implementation. It does not construct a moving
bundle, transition cocycle, projective quotient or incidence retraction.

Proposed file: `EquatorialNaturality.lean`. Its sole public declaration is:

```lean
namespace CriticalEmbedding.ThirdBatch05

theorem equatorialRetraction_map_linearIsometry
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →ₗᵢ[ℝ] F) (t : ℝ) (u a : E) :
    L (equatorialRetraction t u a) =
      equatorialRetraction t (L u) (L a)

end CriticalEmbedding.ThirdBatch05
```

The hypothesis is an actual real linear isometry, without surjectivity. No unit
axis, nonpolar coefficient, time-interval, dimension or completeness assumption
is needed for this total-function identity. In particular, division by zero in
the total formula is treated identically on both sides.

Dependency graph, using the existing pinned Mathlib:

1. `LinearIsometry.inner_map_map` preserves the height `⟪u,a⟫`.
2. Linearity identifies the image of `a - ⟪u,a⟫ • u` with the corresponding
   perpendicular expression for `L u, L a`.
3. `LinearIsometry.norm_map` preserves its norm, so the real square-root
   coefficient is the same on both sides.
4. Preservation of addition and real scalar multiplication gives the identity.

Direct imports are E1 and `Mathlib.Analysis.InnerProductSpace.LinearMap`.
The underlying norm-isometry API is in
`Mathlib.Analysis.Normed.Operator.LinearIsometry`. No dependency pin changes.

This pays the pointwise orthogonal-frame compatibility needed when adapting
the manuscript's fixed-mark formula (pinned source commit
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX lines 1525–1529).
Actual local frames, overlap data and continuous/smooth bundle descent remain
with the original Stress owner. The new source has zero proof bodies at the
time of this plan. Implementation follows claim registration and publication
with complete readback of this plan.
