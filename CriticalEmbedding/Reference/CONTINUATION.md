# Window 2: actual reference leaves, first continuation

This is a proof increment from the previously published packet, not a new
inventory exercise. The synchronized publication base is
`2734904cf1c66bfe4403bc1f542aadd75517e29f`. The fixed paper remains
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, file
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`.
Only `CriticalEmbedding/Reference/` is written. The public DAG is unfrozen;
these actual proofs are compiled explicitly without changing its entry point.

## Actual proved content

| File | Exact reusable conclusions | Fixed TeX |
| --- | --- | --- |
| `HeightCharts.lean` | `exists_heightMargins_of_injective_immersion` derives both margins from the same C¹ injective immersion and the independently supplied smooth metric. Distance is `riemannianEDist.toReal` on a component; its strict positivity is proved. `verticalHeightInclusion` is a real linear isometry into the first coordinates, with a coordinate evaluation theorem. `exists_scaled_vertical_heightMargins` supplies the actual scaled, padded height. | 223–231, 235–238, 327–336 |
| `HeightStability.lean` | `heightMargins_add` spends arbitrary strict budgets `L < cb` and `2*η < db`, returning `cb-L` and `db-2*η`. Projection, pointwise limits and summable actual increments preserve the same height. `retained_height_of_converging_maps` concludes a closed embedding of the specified physical limit F. | 327–336; global dependency 3688–3715 |
| `HeightPathControl.lean` | `height_edist_le_path_integral` integrates the actual manifold differential. Finite intrinsic distance includes zero derivative budget. `height_norm_sub_le_intrinsic` uses the original g. `retained_height_of_converging_maps_of_mfderiv_bound` removes the previously assumed chord-Lipschitz estimate: actual differential and supremum budgets give it. | 327–336; 3688–3715 |
| `MetricReserve.lean` | `exists_smooth_height_gram` constructs the genuine smooth symmetric Hom-bundle section. `exists_reserved_height_metric` chooses one δ>0 and a real metric g′ with g′=g−δ²Γ(b) on all tangent pairs and g′≥g/2. `exists_scaled_short_immersion` preserves the actual injective differential and keeps half of g′ unpaid. `exists_uniform_immersion_gram_lower` derives a positive uniform minimum for a selected immersion. | 217–239, 282–288 |
| `GraphSeed.lean` | `graphConcat` uses the Euclidean sum-of-squares inner product, with two contractive coordinate readouts and isometric block inclusions. `referenceGraph` is the actual map (u,δb). `mvfderiv_referenceGraph` and `inducedMetric_referenceGraph` prove its derivative and Γ(u,δb)=Γ(u)+δ²Γ(b), including mixed tangent pairs. `isClosedEmbedding_referenceGraph` uses this same graph. | 316–336 |
| `GraphEstimates.lean` | Every finite derivative of the same graph is bounded by the horizontal derivative plus |δ| times the height derivative. Horizontal differences with unchanged height preserve the norm exactly. `exists_height_scale_with_finite_jet_reserve` chooses one positive δ below a supplied positive cap and meets all orders i≤r uniformly on a compact material chart set, deriving the finite bounds from differentiability and compactness. | 235–239, 290–336; finite-grade consumers later in the paper |

The component-height theorem does not assume a nonempty, connected,
orientable, globally metrized or parallelizable source. Compactness and the
original smooth g yield the extended intrinsic metric. The proof handles
near-diagonal pairs in a common convex chart, far pairs by compactness, and
different connected components by the finite discrete component quotient.
When the set of intercomponent pairs is empty it chooses a harmless positive
separation constant. The map b is never reselected in those arguments.

The zero derivative-budget case is restricted to finite intrinsic distance:
across components a locally constant function can have different values, so
the invalid expression `0 * ∞` cannot supply a bound. The positive-budget
extended-distance theorem and the componentwise real-distance theorem cover
the two legitimate uses explicitly.

`h2_witness_for_smooth_debit` is an application theorem with the still-unproved
`Draft.approximationContract` as an explicit premise. It constructs the real
comparison metric for a smooth symmetric debit and preserves one common u
in its defect, C⁰/C¹ and differential lower bounds. It does **not** prove H2.
Likewise, the short-immersion and graph lemmas consume actual initial maps;
they do not assert that those maps already exist in the required dimensions.

## Verification and exact dependency pins

The actual runtime is Lean 4.35.0, compiler
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Dependency pins are unchanged:
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.

Each of the six modules has a successful actual build. The combined
`Checks/ContinuationAxioms.lean` compiles all six imports and prints the
transitive axioms of every new declared theorem and data construction:
**75 declarations, comprising 65 theorems and 10 definitions**. Every printed
set is exactly `{propext, Classical.choice, Quot.sound}`. This is a check of
these proved leaves; it is not a main-theorem axiom check. Exact source Git
blobs and full axiom names are in `continuation-validation.json` and the raw
successful logs are in `logs/continuation/`. Diagnostic attempts are retained
there with their nonzero exit codes, separate from successful builds.

The new uses of Mathlib are at the same pinned SHA and Apache-2.0 license as
the existing reuse audit. The chart-to-path estimate adapts the actual proof
of `eventually_riemannianEDist_le_edist_extChartAt` in
`Geometry/Manifold/Riemannian/Basic.lean`; the smooth tensor bound adapts
local-coordinate recovery in `Topology/VectorBundle/Riemannian.lean`.
Both adaptations are attributed in the source. The graph norm uses
`PiLp.sumPiLpEquivProdLpPiLp`, `LinearIsometryEquiv.piLpCongrLeft` and
`Analysis/InnerProductSpace/ProdL2.lean`; it does not identify the ordinary
maximum product norm with the Euclidean norm. Finite jets use the actual
`iteratedFDeriv_add_apply`, `iteratedFDeriv_const_smul_apply`, and
`LinearIsometry.norm_iteratedFDeriv_comp_left` declarations.

Reproduce from the repository with its pinned toolchain:

```sh
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake build CriticalEmbedding.Reference.Checks.ContinuationAxioms
LEAN_NUM_THREADS=1 lake env lean -j 1 CriticalEmbedding/Reference/Checks/ContinuationAxioms.lean
```

For a forced source recheck of any individual module, use
`lake env lean -j 1 CriticalEmbedding/Reference/<Module>.lean`.
The default root currently imports only the target definition; its successful
build is recorded independently and is never treated as a proof of Theorem 1.
Publication uses the actual synchronized parent, `expected_sha`, and
`force=false`. Full file readback and source compilation follow publication;
that later receipt is recorded in Issue #1 to avoid a circular log commit.

## First open declarations and active continuation

The first remaining geometric statement in the source order is the
controlled projection of the compact high-dimensional Whitney embedding
(TeX 81–93). Its height consequence has the precise existing target
`Draft.heightExists n M`: the same smooth map into E(2*n+1) must be an
embedding and have injective derivative everywhere. The unresolved proof
step is constructing one matrix outside both actual secant and tangent
incidence projections. The pinned `finite_parameter_avoidance` theorem is
available, but its rank and incidence hypotheses must be proved for these
specific maps. Mathlib's `exists_embedding_euclidean_of_compact` constructs
only an unspecified high target dimension. Neither result is substituted for
the missing controlled-dimensional conclusion.

For horizontal dimension `2*n-1`, `Draft.horizontalStart n M` remains open:
the controlled 2n projection, equal-dimensional regular double-point
argument, componentwise normal-index adjustment and holonomic immersion
construction still require actual proofs. The generic `2n+1` secant nullity
argument cannot be used in dimension 2n.

The next analytic missing declarations remain the full local primitive
construction in H1, the finite positive-square decomposition, the actual
C¹ convergent sequence realizing `Draft.c1Realizes`, and the proof of
`Draft.approximationContract`. The smooth H5 tensor is a later dependency,
applied only after the fixed reference and finite choices; it is not an
additional assumption of Theorem 1. The actual graph normal projector and
its polar orthonormalization also remain to be connected to the reference
bundle. New work proceeds in `HeightExistence`, `PrimitiveMetricIdentity`
and `NormalGraphBounds` while the frozen six-module batch is preserved.

The full theorem is still unproved. Its absolute dimension threshold, all
closed smooth manifolds, independently prescribed g, same physical map and
exact critical target are unchanged. This publication is a recoverable
checkpoint during continued proofs, not a stopping condition.
