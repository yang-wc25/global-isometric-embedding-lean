# AH23 candidate · the prescribed tangent cometric in one material chart

This graph proposes one production source, `NativeGram/Tangent.lean`, and
one public declaration in `CriticalEmbedding.NewBatch01`. It is a
pre-implementation contract for the original prescribed smooth metric.

## Proposed Lean statement

```lean
open Bundle Manifold Set
open scoped ContDiff

theorem tangentChart_cometric_posDef_and_contDiffOn_coefficients
    {P V M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V
      (TangentSpace 𝓘(ℝ, V) : M → Type _))
    (i : M) (x : P → M) {O : Set P}
    (hx : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, V) ∞ x O)
    (hchart : MapsTo x O
      (trivializationAt V (TangentSpace 𝓘(ℝ, V) : M → Type _) i).baseSet)
    {m : ℕ} (T : (Fin m → ℝ) →ₗ[ℝ] StrongDual ℝ V) :
    let F := (TangentSpace 𝓘(ℝ, V) : M → Type _)
    let A := fun p : P => ContinuousLinearMap.inCoordinates V F
      (StrongDual ℝ V) (fun y => StrongDual ℝ (F y))
      i (x p) i (x p) (g.inner (x p))
    let G := fun p : P =>
      (CriticalEmbedding.Phase1.dualMetricInCoordinates (A p)).toLinearMap₁₂.toQuadraticMap
    (∀ p ∈ O, (G p).PosDef ∧ ∀ ξ : StrongDual ℝ V, G p ξ = ξ ((A p).inverse ξ)) ∧
      ContDiffOn ℝ ∞ (fun p => quadraticCoefficientFunctional ((G p).comp T)) O
```

The parameter space has its real model-with-corners structure. The
manifold has its ordinary smooth atlas modelled on `V`. Its tangent bundle
and the two continuous-linear Hom bundles use the existing topology, vector
bundle, chart and smooth vector-bundle instances. The real scalar target
uses its trivial bundle. The theorem requests no independently supplied
fiber norm or inner product. During the proof, evaluating the native Riesz
equivalence can use the local instance
`RiemannianBundle F := ⟨g.toRiemannianMetric⟩`, as in the original
`Foundations/Phase1/StressMetric.lean`. This instance gives the supplied
fiber metric with the original topology. Finite-dimensionality over ℝ
also supplies completeness of the fixed model `V`.

## Which space carries the form

At `p` in `O`, the preferred tangent trivialization based at `i` identifies
`T_(x p) M` with `V`. The dual trivialization represents its cotangent
vectors by `StrongDual ℝ V`. The displayed `G p` is the cotangent
cometric of the prescribed `g` in that very chart. Its value has the
explicit inverse-flat formula in the statement. Both `A` and `G` are total
functions, and all conclusions are restricted to the specified chart
domain. The smooth material-point map `x` may depend on every parameter.
The coefficient pullback `T` can be any fixed linear map, including zero.

The original physical pencil takes `ξ : StrongDual ℝ V` and a separate
stress-coordinate identification `j : S ≃ₗ[ℝ] SymmetricSquare V`.
The stress Riesz results `stressDualMetricForm_pos` and
`stressDualRiemannianMetric` concern covectors on the symmetric-square
stress fiber. Their fiber is different from the cotangent fiber required
here. The original owner supplies the relation between the chosen material
map and the actual normalized physical low data, including any assertion
that the elected radius is the one constructed from this cometric.

## Direct reuse and proof obligations

1. Pull the metric's own smooth Hom section `g.contMDiff` back along
   `hx`. Apply `Bundle.Trivialization.contMDiffOn_iff` for the preferred
   Hom trivialization at `i`. Membership in its source follows from
   `hchart` for both tangent slots and membership in `Set.univ` for
   the scalar slot. Its second coordinate gives the literal `A` by
   `hom_trivializationAt_apply`. Convert to `ContDiffOn` using the
   normed-space model theorem `contMDiffOn_iff_contDiffOn`.
2. Fix `p ∈ O` and let `e` be the actual tangent continuous linear
   equivalence at `x p` from the preferred chart based at `i`. The
   standard `inCoordinates_apply_eq₂` identifies
   `A p u v = g.inner (x p) (e.symm u) (e.symm v)`. The original
   `MetricBounds.lean` uses exactly this identity on the diagonal. Positive
   definiteness of the original metric gives strict positivity of
   `A p u u` for each nonzero `u`.
3. The existing `bundleMetricFlat g (x p)` is the native Riesz equivalence,
   with its evaluation theorem `bundleMetricFlat_apply`. Transport it
   through `e` on the vector side and
   `e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)` on the covector side.
   Extensionality and the previous coordinate identity give `A p` as
   exactly that transported equivalence, hence `(A p).IsInvertible`.
   The original `dualMetricInCoordinates_change` verifies naturality of
   this cometric under such a frame change. For `ξ ≠ 0`, the inverse
   vector is nonzero and its quadratic evaluation is positive by step 2.
   Unfolding the actual coordinate cometric and its diagonal gives the
   stated formula for every `ξ`.
4. Use `ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse` at
   points of `O` to obtain smoothness of the fixed-chart inverse field.
   For a fixed covector `η`, smooth evaluation at that covector and
   application of `η` give smoothness of `p ↦ G p η`. Apply the reverse
   implication of AH21 once with the supplied `T`, on its individual
   axes and distinct unordered pairs. This yields the exact coefficient
   functional appearing in AH19, including the case `m = 0`.

The original `contMDiff_bundleMetricFlat` and `contMDiff_bundleMetricSharp`
already provide smoothness of both native Hom sections. The fixed-chart
inverse calculus above uses the same flat field after coordinate
transport. All inputs to the proposed theorem are the actual metric,
the material map and its regularity, the chart membership and `T`.

## Ownership and adjacent results

Original Foundations supplied the smooth tangent/stress bundle,
Riesz and dual-metric machinery. Its Issue updates include 7422984856
and 7423536071. B05's registered UT8/UT9 scalar-row splitting consumes
the generic Riesz maps (7442195655). The Issue inventory through
7445101322 contained 387 comments. B01 AH21 supplies finite scalar
tests; AH16, AH17 and AH19 consume the resulting coefficient regularity.
The proposed theorem connects the prescribed tangent metric to those
coefficient tests in its original chart. At this draft stage a fresh
claim check, registration and implementation are pending.
