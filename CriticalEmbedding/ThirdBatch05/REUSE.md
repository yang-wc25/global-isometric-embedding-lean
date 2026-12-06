# Reuse audit for ThirdBatch05

This adds exact leaf-level findings to root REUSE.md and Stress/Phase1/Reuse.md.
No external source implementation is vendored.

| Asset / immutable pin | Evidence and decision |
|---|---|
| Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` | Apache-2.0; exact root dependency. `Analysis/Calculus/InverseFunctionTheorem/FDeriv` has `HasStrictFDerivAt.approximates_deriv_on_nhds`. `Analysis/Normed/Module/FiniteDimension` has `LinearMap.injective_iff_antilipschitz`. `Topology/Constructions/SumProd` provides product neighborhoods. Inner-product and square-root identities pay E1. |
| Parallelizable export `global-embedding-lean@3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` | Already a direct Lake dependency with the same Lean/Mathlib pins. `src/Foundations/GlobalEmbedding/Offline/UniformDiagonalSeparation.lean` proves projected displacement bounds and `exists_uniform_injective_closedBall`; that theorem assumes finite-dimensional target and derivative control/differentiability throughout a fixed ball. U1 assumes only joint strict differentiability at one center and need not satisfy those premises. Its proof is not copied. No root blanket license found; the repository records third-party licenses separately. |
| Other global archive `global-embedding@e81c8183cb1d6c7ccd6ef7643fa292ec31afe991` | Prior inventory and root directory/toolchain reviewed. Same toolchain; not added as a second dependency and not mirrored. No new declaration from it is required for these leaves. |
| Local critical-dimension project `ivwumupy/JanetCartan@bfbed1e1b5b191c0932f05b597406dc6e9374db1` | Actual `exists_local_isometric_embedding` and `exists_local_isometric_embedding_on` have proof bodies; their local/dimension hypotheses are not the global endpoint. Same Lean/Mathlib pins observed. Root license unresolved and no full local endpoint native build performed here. No direct dependency or copied implementation needed for these leaves. |
| Sphere eversion `33ab3d626854a0f0f04ed5772e3102d652e96475` | Existing root audit records Lean4.35.0 and the adapted namespaced subtree in the global export. Do not introduce a second overlapping implementation. Neither a relative Thom theorem nor the new endpoint is claimed available. |
| Original Stress packets | Independent reviewer read 40 source/check entries against the two published manifests. Historical 104+116 axiom queries are not this window's native builds. Fixed-mark `NonpolarIncidenceGraph`, `SpherePaths`, and `SphereHemisphereChart` do not give the common-parameter chord estimate or the equatorial formula. |
| NewBatch05 | Keeps ownership of cancellation, actual metric/kernel comparisons, smoothing and torus approximation. The present equatorial homotopy is not the slow-variable positive-pairing smoothing in its `HemisphereApproximation`. |
| NewBatch10 / LocalImmersionCoercivity | Existing chord results assume the whole derivative injective and have different geometric output. U1 concerns only the vertical derivative and permits arbitrary parameter directions. |

All 10 dependency revisions remain as in the current lake-manifest.json.
No edits to root Lake files or the shared theorem entry are needed.

Search limitation: GitHub code search returned zero even for a known existing
identifier; its negative results were not used as nonduplication evidence.
Nonduplication is supported by the nontruncated tree, the complete 601-comment
ledger, source inspection, and independent cross-checking of the nearby modules.

The initial 601-comment snapshot was superseded by the explicit simultaneous-claim
split in Issue comment 7460570369. See BLUEPRINT.md: this window implements only
U1; ThirdBatch01 receives the finite-dimensional and filter consumers. K1 is a
new generic compact-mark topological bridge, not ownership of geometric T.

## Proper projection of the surviving incidence at TeX line 1531

Let `P` and `K` be topological spaces with `[CompactSpace K]`, and let
`hR : IsClosed R` for `R : Set (P × K)`. The first projection on `R` is
proper even when a parameter has multiple roots. The pinned Mathlib proof
combines `isProperMap_fst_of_compactSpace` with `IsProperMap.restrict`.
Its closed image follows from `IsProperMap.isClosed_range`.
[Proper-map declarations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Maps/Proper/Basic.lean#L278-L286) · [First projection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Maps/Proper/Basic.lean#L322-L325)

When each parameter has at most one root, equality of the first coordinates
forces equality of the marks. `Prod.ext` and `Subtype.ext` then give
`hinj : Function.Injective (fun x : R ↦ x.val.1)`. The anonymous use at the
geometric call site has the following form.

```lean
have hp : IsProperMap (fun x : R ↦ x.val.1) :=
  isProperMap_fst_of_compactSpace.restrict hR
have he : Topology.IsClosedEmbedding (fun x : R ↦ x.val.1) :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hp.continuous hinj hp.isClosedMap
have hΔ : IsClosed (Set.range (fun x : R ↦ x.val.1)) := hp.isClosed_range
```

This argument allows empty fibers and an empty mark space. It uses neither
a Hausdorff assumption on the spaces nor compactness of the parameter space.
The original Stress application must identify the given topology of its
surviving incidence `J′` with the subtype topology on the actual closed zero
locus in `H′ × B`, verify unique marks there, and prove that the projection
is a smooth immersion. The normal quotient and transversality of the small
slice remain geometric inputs as well. This is a source-level reuse note with
no additional Lean declaration or build.
[Closed embedding criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Maps/Basic.lean#L847-L857) · [Fixed manuscript](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1531)

## Projective marks and sign descent, reviewed after the 18-declaration release

The 18-declaration release is `eec8e0561ac6299fbdd98d447f60ca8b032091f7`. The
following source review was handed to the original Stress team afterwards. It
adds no Lean declaration or compilation result to that release. All three
P02 source blobs below were compared with the immutable target tree.
[Issue handoff](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7461612688)

| Existing producer | What the fixed-mark application can use |
|---|---|
| `CriticalEmbedding.SignedPencils.P02.ProjectiveGapCover`, blob `fa13442940172cbd640a234775e8479f300b0f45` | `antipodalSetoid` identifies unit vectors differing by sign. `ProjectiveTestPlane V` is the resulting quotient for an arbitrary real normed space. `projectiveTestPlaneEquiv` identifies its points with `Projectivization ℝ V` as an algebraic equivalence. `projectiveQuotientOpen` proves the sphere projection is an open quotient map and `projectiveTestPlaneT2` supplies the Hausdorff instance. [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/SignedPencils/P02/ProjectiveGapCover.lean#L13-L100) |
| `CriticalEmbedding.SignedPencils.P02.ProjectiveUnitSection`, blob `3204b3194d5265b387a59b9b38beb9f90792f05c` | `projectiveLineVector` projects a fixed vector onto the marked line. Its nonzero locus `projectiveUnitChart` is open. `continuous_projectiveUnitSection`, `projectiveUnitSection_represents` and `exists_local_projectiveUnitSection` supply a continuous unit lift on a neighborhood of every line in a real inner product space. [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/SignedPencils/P02/ProjectiveUnitSection.lean#L12-L69) |
| `CriticalEmbedding.SignedPencils.P02.TautologicalProjector`, blob `3789e5e38d05db68514db71472a66e1af2322c54` | `projectiveTensorProjector` uses `Quotient.lift` with an antipodal identity. `continuous_projectiveTensorProjector` proves joint continuity with a further variable by applying `projectiveQuotientOpen.prodMap IsOpenQuotientMap.id` and `.isQuotientMap.continuous_iff`. [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/SignedPencils/P02/TautologicalProjector.lean#L75-L91) |

At a fixed mark, the real Riesz isometry `(InnerProductSpace.toDual ℝ E).symm`
turns a physical covector into its vector representative.
`InnerProductSpace.toDual_symm_apply` recovers its evaluation. The first
conclusion of `Stress.fourHarmonic_energy_coordinates` supplies the nonzero
transformed angular column. For their four-column Riesz tensor `U`, use the
unit axis `u = ‖U‖⁻¹ • U` after verifying its actual norm is nonzero.
`Stress.inner_heightRieszColumns` gives the original reading. Multiplying
the unit-axis height by `‖U‖` restores that reading at the same mark.
[Riesz isometry](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Dual.lean#L133-L179) · [Energy coordinates](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Stress/FourHarmonicReadings.lean#L97-L115) · [Physical reading](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Stress/NonpolarHeights.lean#L35-L56)

Changing the unit lift of the left line flips its Riesz axis while holding
the coefficient fixed. `equatorialRetraction_neg_axis` gives exactly that
identity. For topological descent on the nonpolar locus, keep time and
coefficient in the product quotient map. The nonpolar condition is invariant
under sign, so `IsOpenQuotientMap.restrictPreimage` gives the quotient map
on the restricted domain. Apply the existing joint continuity there.
`equatorialRetraction_map_linearIsometry` separately transports both axis
and coefficient across orthogonal changes of coordinates. The full incidence
still requires the true moving fibers, all named coefficients and the same
time scaling on the auxiliary polynomial.
[Restriction of open quotient maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/LocalAtTarget.lean#L92-L100) · [Single-sphere source](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1525-L1529)

For the differential argument at line 1531, P02's lifts supply continuity.
Mathlib's `MulAction.instChartedSpaceQuotient` gives a charted space for a
free, properly discontinuous action under its stated hypotheses. That module
leaves existence of a smooth quotient atlas and smooth projection as further
work. The Yang export proves an actual smooth example through
`planarRealProjectiveIsManifold` and `planarAntipodal_contMDiff_iff_pullback`
for spheres in `EuclideanSpace ℂ (Fin C)` with `0 < C`, whose real ambient
dimension is `2*C`. Applying it to general physical real covector fibers
requires a suitable model and smooth identifications for each dimension
used. The original Stress group retains the geometric atlas and immersion.
[Mathlib quotient chart construction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/Instances/Quotient.lean) · [Yang smooth quotient](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/PlanarAntipodalSmoothAtlas.lean)

## Further exact reuse checks while the existing native queue waits

These reviews add no Lean declarations and claim no new native executions.
They narrow the remaining input obligations by reading the actual public
contracts and their fixed-source dependencies.

- `CANCELLATION_REUSE_REVIEW.md` records the actual single-step rotation,
  unit-homotopy transport, finite cancellation and smooth original-order
  material-kernel comparison already supplied by Installation and NewBatch05.
  A caller of `exists_original_material_kernel_comparison` provides the real
  held-row family, its joint smoothness and all-mark surjectivity, the metric,
  fixed mark and dimension inequality. That caller need not separately
  reconstruct the unit homotopies, finite rotations, cancellation or final
  smoothing. The subsequent onto map from the fixed material kernel to the
  residual bundle is a distinct geometric input.
- `EMBEDDING_REUSE_REVIEW.md` records the existing Reference height margins,
  perturbation budgets and Endpoint assembly for the same physical limiting
  map. The remaining work is to construct the actual correction history and
  pay its value, Riemannian derivative and original-metric residual budgets;
  no new generic embedding-openness wrapper is needed.
- `TARGET_CONTRACT_REVIEW.md` compares the actual target definitions with
  manuscript Theorem 1, including disconnected, nonorientable and empty
  sources, exact target dimension, the same map and prescribed metric, and
  the universe-parametric threshold witness. The target remains a Prop
  definition, not a proved endpoint theorem.


## K4 compact manifold marks: existing zero-derivative machinery

The additional abstract section consumer is registered at
[7462519288](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7462519288).
Its full reuse and five-step proof map are in `K4_BLUEPRINT.md`. The fixed
B10 `SectionZeroDerivative.lean` blob `7fb2a520115f6e639464caeda1707d614b0155ca`
proves equality of the actual-fiber derivatives in two atlas frames at a zero.
It does not define a separate public vertical-derivative operator. K4 expands
that same expression with `trivializationAt` in a local `let`. The sibling
`SectionZeroNaturality.lean` blob `dc00dfb06226074bd800fb5e0809fce5a28ac2fe`
provides zero-derivative naturality for a varying fiberwise map; it is useful
for geometric identification but is not a required duplicate proof.

At the fixed B10 release `b6e73956045684e95eb39f74583c9d17338d6565`, the root and
independent reviewer each read the original round-2 receipt and both strict
logs in full: four real zero exits, the complete public type, and only the
standard three Lean axioms. K4 itself has no native result in this packet.
The canonical frame is not assumed continuous: a single fixed chart and frame
are used around each mark, then B10 identifies the result at all nearby zeros.
K1 handles the actual compact mark space globally, including cross-chart pairs.
No new projective atlas, global bundle frame or geometric Stress section is
claimed by this window.


## Q1 generic smooth covering quotient

The complementary library leaf registered at
[7463117653](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7463117653)
is specified in `Q1_BLUEPRINT.md`. Fixed Mathlib `56a00585` constructs the
covering-induced ChartedSpace but still lists its IsManifold and smooth
projection as TODOs in `Instances/Quotient.lean`, blob
`ad47eba40579275e63276759b4fc2ff9b1ec00c0`. Its existing
`symm_trans_trans_mem_contDiffGroupoid_of_contMDiffOn`, in Atlas blob
`a53e487ac5a111d4b27e8f5dd42d0cb21becb383`, pays the general model-with-corners
chart calculation once the actual upstairs sheet transitions are smooth.

The same original reuse agent inspected all 3,784 tracked Lean sources of
globalEmbedding `3f5c2a6b` and 1,660 matching current target Lean sources.
Yang's existing `PlanarAntipodalSmoothAtlas` blob
`4de5719f485679bef11b80590d758feddfcbfac7` and PeriodOneTorus chains are complete
special cases, not arbitrary-covering producers. Q1 retains their scope,
uses the same elementary fixed-deck germ argument, and calls Mathlib's
abstract groupoid lemma without reproducing their coordinate calculations.
The complete fixed source map, licenses, ownership boundary and independent
review are in the blueprint. No dependency/pin change or geometric projective
atlas claim is made; this packet adds no proof body or native result.

## Actual compression handoff and dependency evidence

[GEOMETRIC_HANDOFF.md](GEOMETRIC_HANDOFF.md) maps the Q1 and K4 contracts to the
same projective mark, literal line and held kernel, Hom target, ambient joint
section and exceptional locus in the fixed manuscript. In particular, the
existing Foundations constant-rank kernel prebundle applies to `1 - P` for a
smooth fixed-rank idempotent `P`, without surjectivity. Equality of the two
submodule families transports its atlas and literal smooth inclusions to the
range family. The original Stress/P02 owner still supplies its actual smooth
projector and section. No new image-bundle node or public wrapper is claimed.

[NATIVE_DEPENDENCY_REVIEW.md](NATIVE_DEPENDENCY_REVIEW.md) preserves the actual
C1 import failure, same-pin cache restoration and writable-metadata isolation
with their raw evidence. It also identifies the three still missing Mathlib
covering objects for Q1. These are dependency and filesystem records, with
their stated zero native execution counts; the queued fresh20 batch and later
K4/Q1 proof gates require their own actual exits and axiom output. At this
handoff checkpoint the accepted public count remains eighteen and the exact
Theorem 1 remains open.
