# The prescribed metric in the fixed tangent chart

Take the original smooth Riemannian metric `g`, a smooth map `x` of the
material parameter into the manifold, and a tangent chart containing the
image of the specified domain `O`. The coordinate map `A p : V →L[ℝ] V*`
is the matrix of `g.inner (x p)` in both tangent slots of that chart.
Evaluating its inverse on a cotangent vector and applying the vector itself
gives the diagonal cometric `G p ξ = ξ ((A p).inverse ξ)`. The theorem
produces positive definiteness on `O` and smoothness of the functional of
the coefficients of `(G p).comp T` for every fixed linear `T`.

| Existing declaration | Use in the compiled proof |
|---|---|
| `ContMDiffRiemannianMetric.contMDiff` and `Bundle.Trivialization.contMDiffOn_iff` | Pull the actual metric section back along `x` and take the second coordinate in its fixed Hom-bundle chart to prove smoothness of `A` on `O`. |
| `inCoordinates_apply_eq₂` and the chosen tangent `continuousLinearEquivAt` | Identify both arguments of the coordinate pairing with their inverse-chart vectors in the original tangent space. This is the evaluation identity used in the original `compactRiemannianMetric_chart_bounds`. |
| `g.pos`, `Subspace.dual_finrank_eq`, `LinearMap.toContinuousLinearMap` and `linearEquivOfInjective` | The positive diagonal makes `A p` injective. The rank identity for the finite-dimensional model and its strong dual yields its genuine continuous linear equivalence. This is the linear-algebra argument used in the original `bundleMetricFlat`. |
| `CriticalEmbedding.Phase1.dualMetricInCoordinates` | Form the actual coordinate cometric and take its quadratic diagonal. Rewriting its inverse at the proved equivalence proves positivity for every nonzero `ξ`. |
| `ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse` | Prove smoothness of the inverse field on the supplied set by composition within that set. |
| AH21 `contDiffOn_quadraticCoefficientFunctional_comp_iff_basis_readings` | Evaluate the smooth inverse field on each fixed cotangent test vector, apply that covector, and use the finite scalar criterion once. |

The initial plan also described an equality obtained by transporting the
native fiber flat through the tangent and cotangent charts. That approach
encountered incompatible fiber-norm instances during the first compilation.
The verified proof instead establishes the coordinate inverse as above.
The underlying native `bundleMetricFlat`, `contMDiff_bundleMetricFlat`
and `contMDiff_bundleMetricSharp` are available to other consumers.
[Verified proof](Tangent.lean) · [Original metric construction](../../Foundations/Phase1/BundleMetricFlat.lean) ·
[Original coordinate formula](../../Foundations/Phase1/StressMetric.lean) ·
[Original chart evaluations](../../Foundations/Phase1/MetricBounds.lean)

The covectors here belong to the dual of the tangent model `V`. In the
physical pencil, the stress space has separate coordinates
`S ≃ₗ[ℝ] SymmetricSquare V`. The previously published
`stressDualRiemannianMetric` concerns the dual of that stress space.
The supplied material map and chosen tangent chart determine exactly
which native cometric the new theorem describes. Identifying this
particular radius with the normalization elected for a physical pencil
requires its geometric producer's choice of material point and frame.
[Physical pencil](../../Foundations/Phase1/PhysicalReading.lean) ·
[Stress dual metric](../../Foundations/Phase1/StressDual.lean)
