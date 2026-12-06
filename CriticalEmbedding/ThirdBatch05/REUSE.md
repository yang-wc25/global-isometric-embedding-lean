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
