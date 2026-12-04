# Installation reuse, I01–I04

## Same-repository interfaces received before publication

The prepublication synchronization reached `88a480c880f0e77c33557b1231b2a0d4f98f9d0a`.
It added the Foundations phase-one package while leaving the target, public
entry, Lake configuration and draft DAG unchanged. In
`CriticalEmbedding/Foundations/Phase1/Interfaces.lean`, blob
`521440384e63d2e3a293a0243aa90bd47596174c`,
`CriticalEmbedding.Phase1.inducedMetric_add_apply` gives the actual full
Gram expansion for two maps differentiable at a point, with both mixed
terms. This is the narrow same-repository candidate for the linear-plus-
quadratic metric interface. In `Phase1/TensorInterfaces.lean`, blob
`5ec5f4138b381435e822964de9e32b009596fbf7`,
`CovariantTwoTensorField`, `IsSmoothSymmetricTensor`,
`givenMetric_isSmoothSymmetricTensor`, and `symmetric_contraction_natural`
offer actual Hom-bundle and symmetric-square types for F04. These are
source-checked candidates pending coordinator freeze; no new import into
the public theorem is made here, and their complete separate compile is
the Foundations owner's receipt. The unchanged public entry was rebuilt
locally at this synchronized main, exit 0; see
`logs/lake-build-prepublish-main.log`.

The source packet occupies TeX 1968–2507 in paper commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The review started from target main `349ac48fa159f454cdab696d10c332cbfcc2e09e`. The local-existence citation in TeX 27 has been traced to Lean source. Its output domain depends on the selected point. Section 7 needs a single global physical position with compatible chart representatives. [Pinned manuscript](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex)

## Upstream checks at fixed commits

| Source | Source and licensing evidence | Build evidence at the indicated revision |
|---|---|---|
| [JanetCartan](https://github.com/ivwumupy/JanetCartan/tree/bfbed1e1b5b191c0932f05b597406dc6e9374db1) | `bfbed1e1b5b191c0932f05b597406dc6e9374db1`. Lean `v4.35.0`, manifest pins Mathlib `56a00585` below. No top-level LICENSE found. GitHub repository license field is null. | GitHub Actions returned zero runs for this head SHA. Source inspected through the connector and locally with `git rev-parse HEAD` equal to this SHA. No build of the local endpoint or its axiom report reproduced here. No Lake dependency added. |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) | `56a005855ea17e0b0958f73ec801ae140b0a1679`, Apache-2.0 per root LICENSE. | [Run 38419929125](https://github.com/leanprover-community/mathlib4/actions/runs/38419929125), `ci / Build` job, `build mathlib` step succeeded at that SHA. |
| [Published parallelizable project](https://github.com/yang-wc25/global-embedding-lean/tree/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b) | `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, same Lean and Mathlib. GitHub license field is null and there is no top-level LICENSE in the pinned tree. `THIRD_PARTY/README.md` and component licenses identify covered upstream files. | [Run 41445467545](https://github.com/yang-wc25/global-embedding-lean/actions/runs/41445467545), explicitly dispatched on this SHA. The `verify` job and its `Compile and verify theorem` step succeeded. Its [workflow](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/.github/workflows/lean-check.yml) runs `lake build --fail-fast` and `lake env lean MainTheorem.lean`. |
| [Development archive](https://github.com/yang-wc25/global-embedding/tree/e81c8183cb1d6c7ccd6ef7643fa292ec31afe991) | `e81c8183cb1d6c7ccd6ef7643fa292ec31afe991`. Private, repository license field null, no top-level LICENSE. Four matching source blobs listed below. | [Archived acceptance JSON](https://github.com/yang-wc25/global-embedding/blob/e81c8183cb1d6c7ccd6ef7643fa292ec31afe991/coord/reviews/thm-main-acceptance.json) records acceptance of `GlobalEmbedding.Main.endpoint_main` on earlier source commit `6b2819525e73dfd61c12223ca742c22c655de530`, 1,115 modules compiled, 3,088 verified from prior builds, `cold_build=false`. No second dependency needed for the matching files. |
| [Sphere Eversion](https://github.com/leanprover-community/sphere-eversion/tree/33ab3d626854a0f0f04ed5772e3102d652e96475) | `33ab3d626854a0f0f04ed5772e3102d652e96475`, root Apache-2.0, mathlib manifest rev `56a00585`. The adapted tree in the published project includes the upstream Apache-2.0 license. | [Run 39580360127](https://github.com/leanprover-community/sphere-eversion/actions/runs/39580360127) shows a successful `Build project` step and a later failure at `Check declarations`. Overall workflow failed. |

## Installation declarations and limits

The following module names refer to the pins above. The four identical archive/export blob IDs are `e400be1d6a55ae45ca2fcb341842f470d1cb16c5` for `GlobalEmbedding.Paper.InducedMetric`, `810ffaf26e495d5b8e9b61b5d02032272a409a42` for `GlobalEmbedding.Paper.SmoothImmersionNormalProjection`, `af6bd725cd28152a922cd2cd21810c659b854c6d` for `Initialization.Assembly.AtlasCjNorm`, and `26d860cbf28fa2c5a6ebb5f139f4c4a358786642` for `Initialization.Geometry.RescaledTransitionJets`. Module names and imports can be reused through the target's existing export dependency, without copying archive sources.

| TeX and use | Exact module and declarations | Domain of applicability and remaining proof |
|---|---|---|
| 1995–2022, H3 | `Mathlib.Analysis.SpecificLimits.Normed`, `IsUnit.one_sub_of_norm_lt_one`. `Mathlib.Analysis.Calculus.ContDiff.Operations`, `ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`. | On the finite receiving-index Euclidean space put the operator norm on the endomorphism. The first lemma receives `‖ε • L x‖ < 1`. The second gives smooth inversion at the invertible operator. Differentiate the equation `(1 - ε • L) Φ = Φ₀` to get H3, then identify each actual selected target on its buffer. Uniform bounds through the selected finite grades require controlling the family on the relevant compact sets. |
| 2034–2041, 2162–2169, 2229–2237, 2443–2455 | `GlobalEmbedding.Paper.SmoothImmersionNormalProjection`, `GlobalEmbedding.Paper.smooth_immersion_normal_projection` (line 16). `GlobalEmbedding.Paper.ManifoldFiniteOperatorSmoothness`, `GlobalEmbedding.Paper.manifold_finite_operator_smooth_iff` (line 15). | For a finite dimensional model, smooth boundaryless source, smooth actual Euclidean map, and injective `mfderiv` at every point, the first proves smoothness of `fun x ↦ (normalSpace f x).starProjection`. It requires no global tangent frame. The second tests smoothness of an operator field `M → V →L[ℝ] W` by every fixed vector in the finite dimensional domain. The quantitative polar on two nearby complements, including its divided difference, uses additional singular-value and jet bounds. |
| 2026–2027, 2145–2178, 2291–2307 | `Initialization.Assembly.AtlasCjNorm`, `GlobalEmbedding.Initialization.finiteAtlasCjNorm_le_sum_of_jet_bounds` (line 62) and `finiteAtlasCjNorm_empty` (70). `GlobalEmbedding.Paper.InducedMetric`, `GlobalEmbedding.Paper.inducedMetric` (40) and `inducedMetric_apply` (53). | The atlas norm is a maximum over charts of a **sum** of unweighted jet suprema, with an inserted zero for the empty atlas. TeX instead takes a maximum over orders of weighted suprema. For estimates one may bound each weighted order, allowing a factor `J+1` when using the sum. The induced metric evaluates the actual `mfderiv` at both tangent vectors. A positive normalized error must refer to the actual independently prescribed `g` and the same `F`; H6/H7 require physical estimates. |
| 2268–2271, 2298–2304, 2319–2336, 2481–2503 | `Initialization.Geometry.RescaledCharts`, `GlobalEmbedding.Initialization.rescaledChart` and `rescaledChart_mem_maximalAtlas`. `Initialization.Geometry.RescaledTransitionJets`, `GlobalEmbedding.Initialization.iteratedFDeriv_rescaled_transition` (22) and `exists_compact_uniform_bounded_scale_atlases` (114). | For `j ≠ 0`, `T ≠ 0`, and `f` of class `Cʲ` at `p + T⁻¹ • y`, the derivative of `T • (f (p + T⁻¹ • y) - q)` is `T • ((T⁻¹)^j • iteratedFDeriv ℝ j f (p + T⁻¹ • y))`. Taking `T = s⁻¹` gives the exact positive-order factor `s^(j-1)`. The atlas existence theorem for compact Hausdorff smooth manifolds supplies a support-degree bound and all transition jet bounds chosen before `T ≥ 1`. Matching the sign boxes, material chart radius, and normalized physical graph to this atlas is a separate obligation. |
| 2080–2097, 2122–2141, 2291–2299 | `JanetCartan.Geometry.IsometricEmbedding.Basic`, `JanetCartan.inducedMetric_add` (103). `JanetCartan.Geometry.IsometricEmbedding.CoordinateTransfer.Dilation`, `JanetCartan.fderiv_undoDilation` (24), `JanetCartan.inducedMetric_undoDilation` (37). | Actual Euclidean maps differentiable at the point have the exact matrix expansion `γ(F+Y)=γ(F)+linearizedMetric F Y+γ(Y)`; the coordinate matrices are built from standard basis derivatives. The dilation identity applies to `x ↦ r • F (r⁻¹ • x)` for `r ≠ 0`. An adapter would evaluate the manifold bilinear form on both actual chart tangent vectors and account for the baseline translation. Neither the local Gram identity nor dilation supplies H5 zero-mode cancellations or global estimates. |
| 2491–2505, buffer refinement | Adapted import `GlobalEmbedding.External.SphereEversion.ToMathlib.Geometry.Manifold.IsManifold.ExtChartAt`; its counterpart in Sphere Eversion exposes `ChartedSpace.nhds_hasBasis_balls_of_open_cov`. The corresponding `Global.SmoothEmbedding` modules both declare `OpenSmoothEmbedding.fderiv` and `OpenSmoothEmbedding.isOpenEmbedding`. | The ball lemma refines neighborhoods using chart balls on a boundaryless model. The smooth embedding object here has **open** image. The changed module paths of the adapted files still introduce overlapping Lean declaration names. Use one import tree. The atlas results above supply stronger scale-sensitive geometry for this packet. |

### Endpoint and framed declarations

- `JanetCartan.exists_local_isometric_embedding` and `JanetCartan.exists_local_isometric_embedding_on` occur at lines 40 and 60 of [the local main module](https://github.com/ivwumupy/JanetCartan/blob/bfbed1e1b5b191c0932f05b597406dc6e9374db1/JanetCartan/Geometry/IsometricEmbedding/Main.lean), blob `65a7122bbd18075a81f8c292bb2e9ef627206822`. With `hn : 5 ≤ Module.finrank ℝ E`, `g`, and `p : M`, the former returns an open `U ∋ p` and a map on `U` with target dimension `embeddingDimension (Module.finrank ℝ E)`, both smooth embedding and metric preservation on that `U`. Its body applies a coordinate-transfer lemma and `JanetCartan.RevisedUniform.OriginalUniformCorrection.exists_local_metric`. No agreement on intersections or common global map is exported by that statement.
- `GlobalEmbedding.small_image_isometric_embedding` in [MainTheorem.lean](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/MainTheorem.lean) explicitly assumes `IsParallelizable` and returns a map in dimension `n*(n+1)/2+1`. Similarly `GlobalEmbedding.Paper.smooth_coframe_normalization`, `GlobalEmbedding.Initialization.chartOrthonormalCoframeEquiv`, `exists_actual_frozenPhase_rescaled_bounds`, and `exists_initializationMetric_error_norm_bounds` in the corresponding `SmoothCoframeNormalization`, `ChartCoframeEquiv`, `ActualPhaseJets`, and `RescaledNorms` modules consume a full tangent frame in their geometric construction. Applying them globally would add an assumption on the source. Local frame calculations may be used on chart domains with their own transition proof.

## Inputs passed to the next nodes

`Bridges.lean` records three candidate definitions in the installation namespace. `WeightedJetBound` expresses every weighted, pointwise derivative bound through a finite grade on a chart window; applications must provide smoothness on an open neighborhood. `nativePosition` rescales the chart representative of the single fixed baseline at a positive scale. `originalResidual` evaluates `g - inducedMetric F` on the original tangent spaces at the exact critical dimension. The finite packet must *produce* the maps, H5 means, H6/H7 inequalities, and the bounds on this residual. The proposed definitions supply no witnesses or estimates.

For 2218–2249 the correction analysis must first quantify over **all** comparison graphs in a low class with the specified finite upper jet bounds and strict floors. Its constants may depend on that class and the purchased grades and depths. The estimates at this step must be uniform in the later `C,rᵢ,μᵢ`. After choosing the tolerance `h₀`, the installation picks those parameters, realizes one member, and invokes the estimate on it. An estimate assuming I04 for an already-chosen `F_phys` gives the wrong dependency for choosing `h₀`. No upstream receipt above establishes this uniformity or the physical H6/H7 inequalities.

Minimal independent candidate-file check from an assembled, pinned checkout:

```sh
lake env lean CriticalEmbedding/Installation/Bridges.lean
```

A direct independent elaboration of `Bridges.lean` (blob `b167aff72aa62aafe6e96b0430229a7e6eaa5da5`) succeeded with exit **0** and no diagnostics using this Bash command from the target snapshot. The shared compiled `Foundations.Target` source was first compared byte-for-byte to the snapshot, blob `ed0881b479ad7be23df395174b1b3fe962363e71`. The upstream mathlib and parallelizable package checkouts reported the full pinned SHAs in the table. No compiler artifacts were written to the shared dependency directories by this check.

```bash
cache_root=/workspace/scratch/17c4b3643eda/repo
compiler_root=/workspace/scratch/17c4b3643eda/toolchain/lean-4.35.0-linux
search_paths=("$cache_root/.lake/build/lib/lean" "$cache_root"/.lake/packages/*/.lake/build/lib/lean)
LEAN_PATH=$(IFS=:; echo "${search_paths[*]}") \
  "$compiler_root/bin/lean" CriticalEmbedding/Installation/Bridges.lean
```

The compiler reported Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Lake 5.0.0-src+eb6cafb. The candidate-file check elaborates three definitions. The build receipts in the table belong to the respective upstream revisions. They establish no target-repository proof or final-theorem axiom closure.


With the same search path, a separate `lean --stdin` run importing `CriticalEmbedding.Foundations.Target`, `Mathlib.Analysis.SpecificLimits.Normed` and `Mathlib.Analysis.Calculus.ContDiff.Operations` elaborated `#check IsUnit.one_sub_of_norm_lt_one`, `#check ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`, and `#check GlobalEmbedding.Paper.inducedMetric_apply` with exit **0**. `#print axioms GlobalEmbedding.Paper.inducedMetric_apply` returned `[propext, Classical.choice, Quot.sound]` for this evaluation lemma.

Two direct source elaborations with that subset of the cache initially exited **1** before checking declarations. `JanetCartan/Geometry/IsometricEmbedding/Basic.lean` lacked `Mathlib.Analysis.Matrix.Normed.olean`; `src/Foundations/GlobalEmbedding/Paper/ManifoldFiniteOperatorSmoothness.lean` lacked `Mathlib.Analysis.Calculus.ContDiff.FiniteDimension.olean`. These outcomes identify the dependencies missing from the local probe. The full upstream CI statuses are recorded separately above.

## Independent semantic check of the scalar audits

**Fourth difference and formal donors, TeX 25, 800–823, 2114–2119.** In `AlgebraAudit.fourthDifferencePair` choose the two sets of inputs by evaluating the *same* four covectors on an arbitrary ordered pair of tangent vectors. Over ℝ the five weights are `(1,-4,6,-4,1)/24`. With `E = ε v`, `K = β`, the verified pair formula divided by 24 evaluates the symmetric tensor

\[
  \epsilon^2v^2+\beta\odot(2D+20\epsilon v+65\beta).
\]

Here the symmetrized product contains the factor one half as at TeX 25. The normalized moments of orders five and six are 10 and 65. Extensionality on *both* input vectors identifies the tensor; the diagonal identity alone would require polarization. The proof takes the H4 inputs as scalar evaluations. Constructing their shared differential from H3 at an actual buffered site remains an upstream obligation.

For `donorDeterminant`, take the quotient on *formal* covectors by `a u + b v` with `a b ≠ 0`. In the basis `(e², u⊙e, u²)` the third column used in the audit is the coefficient column of `(a u + b d e)²`. This is **b² times** the column of the manuscript's third donor `(v - d e)²` after substitution `v = -(a/b)u`. The unscaled three-column determinant is consequently `-2 a (a c + b d) / b²`. Over ℝ it is nonzero under the elected wall exclusion `a c + b d ≠ 0`. The scalar proof checks the scaled cofactor equality over a commutative ring. A spanning theorem must still build the actual three columns, use invertibility over ℝ in the formal quotient, and only then pull the identity back along the material covectors. Its numerical coefficient division never needs the norm of a material frequency.

**Telescoping the same map, TeX 237, 297–300, 317, 2252–2263, 2291–2299.** For `MetricAudit.weighted_original_residual` take real coefficients at a fixed point `x` and fixed vectors `v,w : TₓM`. Use `gram i = γ(Fᵢ)ₓ(v,w)` for one sequence of global stage maps `F₀,…,Fₘ`. Index `i : Nat` in `debit i`, `scale i`, `err i` refers to the transition `Fᵢ → Fᵢ₊₁`, hence manuscript stage `i+1`. The final debit must combine both terminal means in H5. The identity in Lean has the deficit sign `target - gram m` and clears the common terminal square. To divide back, one needs `μ > 0`, all stage slopes positive, `μ = μⱼ Pⱼ`, and `Pₘ = 1` (empty tail product). This gives precisely `weight (j-1) = Pⱼ⁻²`, with terminal weight one. The initial horizontal/height split must supply `γ(F₀) = γ(u) + δ_b² γ(b)` and `g' = g - δ_b² γ(b)`. A scalar equality with arbitrary `gram` inputs implies no compatibility across charts, smoothness of stage maps, H6/H7 bound, or height separation. To differentiate the identity, first prove it as equality of the actual coefficient *functions* on an open window; point evaluation at a single point is insufficient. The radii and slopes remain fixed when differentiating in material coordinates.

## Chart and norm signatures for review

The residual has fiber `LinearMap.BilinForm ℝ (TangentSpace I x)`, so an upper bound on jets of a map into a fixed normed space needs a coordinate calculation. Let `e : OpenPartialHomeomorph M (E n)` be a smooth maximal-atlas chart. On a native open window `U`, require `z(y) = c + s • y ∈ e.target`, with `s > 0`. Set `Dₑ(z)` to the differential of `e.symm` at `z`, using the canonical identification of the vector model with its tangent space at `z`. For each actual `F : M → E (criticalDim n)` smooth there, the identity to prove for every `y ∈ U` and `v,w : E n` is

\[
 g_{e^{-1}(z)}(D_e(z)v,D_e(z)w)
 -\langle d[\operatorname{nativePosition}(F\circ e^{-1},c,s)]_y v,
              d[\operatorname{nativePosition}(F\circ e^{-1},c,s)]_y w\rangle
 =\operatorname{originalResidual}(g,F)_{e^{-1}(z)}(D_e(z)v,D_e(z)w).
\]

Equivalently, with the *scaled* source chart `χ(y) = e.symm (c + s • y)`, the right-hand tensor in native units is `s⁻² χ* (originalResidual g F)`. Pulling back by `χ` alone adds an erroneous factor `s²`. The positive defect normalization contributes the separate factor `μ⁻²`. The chart translation in `nativePosition` belongs only to the fixed baseline. Derivative comparisons on overlapping chart domains must use the same global `F` and their chart transition. For a scalar coefficient take two fixed model basis vectors throughout the open window and apply `WeightedJetBound` to its resulting *function*. Reconstructing an operator norm from the components incurs a dimensional constant; it need not grow with chart count, the stage index, or a later scale.

The following signatures specify the norm conversion without treating a derivative-valued field as scalar.

- With `B ≥ 0`, finite index type `ι`, and `∀ i, WeightedJetBound J ⟨1, zero_lt_one⟩ (U i) (f i) B`, prove `GlobalEmbedding.Initialization.finiteAtlasCjNorm J f U ≤ ((J + 1 : ℕ) : ℝ) * B` via `finiteAtlasCjNorm_le_sum_of_jet_bounds`. For physical radius `r`, use the native coefficient function `y ↦ f i (cᵢ + r • y)` and transport the window by the same affine map. The factor is `rʲ` for coefficients, whereas a rescaled and translated **position** has factor `r^(j-1)` at positive orders.
- A converse from an upper bound on the atlas supremum sum to each actual jet requires boundedness of the derivative norm ranges on the window for every chart and order, to use `le_csSup`. Smoothness on an open neighborhood of each compact window supplies this boundedness. Smoothness on the neighborhood also ensures `iteratedFDeriv` measures the actual germ there. A total arbitrary extension evaluated outside the coordinate target cannot justify an estimate.
- For an empty index type avoid choosing any chart or basepoint. The atlas norm is zero by `finiteAtlasCjNorm_empty`. The global hypothesis `0 ≤ B` is still needed in a lemma quantifying only `∀ i`: that quantification is vacuous when the atlas is empty. For a chart whose window itself is empty the predicate `WeightedJetBound` reduces to precisely `0 ≤ B`. The empty-manifold endpoint takes its unique map and needs no nonempty atlas, stress fiber or chart center.

For coordinator review, the proposed coordinate equality has the following Lean expression (in the installation namespace with the same chart and smooth metric parameters as in `Bridges.lean`). The quantified producer should assume `e ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M`, `ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F`, and `c + (s : ℝ) • y ∈ e.target`.

```lean
def nativeResidualIdentityAt
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
        (TangentSpace 𝓘(ℝ, E n) : M → Type _))
    (F : M → E (criticalDim n)) (e : OpenPartialHomeomorph M (E n))
    (c : E n) (s : {r : ℝ // 0 < r}) (y v w : E n) : Prop :=
  let z := c + (s : ℝ) • y
  let D := (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z).comp
    (tangentSpaceCastModel 𝓘(ℝ, E n) z).symm.toContinuousLinearMap
  let DF := fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s) y
  g.inner (e.symm z) (D v) (D w) - inner ℝ (DF v) (DF w) =
    originalResidual g F (e.symm z) (D v) (D w)
```

The displayed proposition was appended in memory to the checked `Bridges.lean` source under the installation namespace and elaborated by the same pinned compiler with `lean --stdin`. It exited **0** with no diagnostics. Its producer remains open. In a separate read-only run with the previously documented three imports and search path, `#print axioms` on each of `IsUnit.one_sub_of_norm_lt_one`, `ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`, `iteratedFDerivWithin_of_isOpen`, and `mfderiv_comp` returned exactly `[propext, Classical.choice, Quot.sound]` and the command exited **0**. The first two support inverse calculus; the last two support agreement on open charts and the derivative chain rule. The audit did not run an axiom check on the full local or global isometric-embedding endpoint.

## Global Gram and projected Hessian on the actual manifold

The pinned export has a direct manifold-level route for the quadratic expansion and transfer to the original graph. This avoids introducing an independent linearized metric or first converting the Euclidean matrix identity from JanetCartan. The local checkout at `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` had clean tracked versions of the following three sources. This supplemental check inspected their declarations, definitions and proof bodies. No new compilation or axiom run of these three modules was performed.

| Source, exact declarations and blob | Inputs and reusable conclusion |
|---|---|
| [`GlobalEmbedding.Offline.RepairMetricIdentity`](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Offline/RepairMetricIdentity.lean), blob `77e2516134c64d0caa5f6d6f1cc7d3d30081c84d`. Imports `GlobalEmbedding.Offline.ImmersionRescaling` and `Mathlib.Analysis.SpecialFunctions.Pow.Real`. The source calls itself an isolated offline candidate. | `GlobalEmbedding.Offline.metricCrossTerm` uses the actual two `mfderiv` maps and their canonical target tangent casts. At `v,w` its value is `⟪dF v,dU w⟫ + ⟪dU v,dF w⟫`. On a real charted source with `ModelWithCorners`, for smooth Euclidean-valued maps and every `x`, `GlobalEmbedding.Offline.inducedMetric_add` (92–104) gives `γ(F+U) = γ(F) + metricCrossTerm F U + γ(U)` at `x` as an equality of tangent bilinear forms. `GlobalEmbedding.Offline.inducedMetric_actual_update` (129–140) gives `[γ(G+U)-γ(G)] - [γ(S+U)-γ(S)] = metricCrossTerm (G-S) U` at `x`. Both updates use the identical increment `U`. No compactness, parallelizability, injective differential, or frame premise occurs in either declaration. |
| [`GlobalEmbedding.Paper.TrueSecondFormProjectedJet`](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/TrueSecondFormProjectedJet.lean), blob `3362eef6df049f018134664368588a89ddba00e1`. Imports `GlobalEmbedding.Paper.TrueSecondFormEvaluation`. | `GlobalEmbedding.Paper.trueSecondForm_eq_projected_coordinate_jet` (19 ff.) takes `[IsManifold I ∞ M]`, `[BoundarylessManifold I M]`, a smooth Euclidean-valued map `f`, a point `x`, and `Q : SymmetricSquare (TangentSpace I x) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)`. For every `v,w`, the supplied `hQ` must identify `Q (symmetricSquareProduct _ v w)` with the coordinate second derivative of `f ∘ (extChartAt I x).symm` at the chart center, on the actual tangent model casts. The conclusion is equality of linear maps on the **whole** symmetric-square quotient: the ambient inclusion of `trueSecondForm f hf x` equals `(normalSpace f x).starProjection.toLinearMap.comp Q`. Its proof applies quotient and tensor extensionality and `trueSecondForm_product`. The declaration itself needs neither a global frame nor an immersion hypothesis. |
| [`GlobalEmbedding.Offline.ActualHessianJet`](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Offline/ActualHessianJet.lean), blob `33ff32a1fedaf7043484c74f1431a6a04d538438`. | Under its finite dimensional inner product source model, finite dimensional normed target and `[RiemannianBundle (TangentSpace I : M → Type _)]`, `GlobalEmbedding.Offline.actualCoordinateSecondJet` (174) supplies a continuous linear `Q`; `GlobalEmbedding.Offline.actualCoordinateSecondJet_product` (181) gives the required value on **every** product from the actual chartwise `ContDiffAt ℝ 2` hypothesis. To use it, exhibit a compatible auxiliary Riemannian bundle and chart regularity, then use `Q.toLinearMap`. The separately prescribed input metric `g` must retain its identity throughout the construction. |

For TeX 2122–2141 and 2173–2178, apply the Gram identity to the actual update `Fᵢ₊₁ = Fᵢ + Zᵢ`; the normal strain formula still requires that `Zᵢ` lies in the normal bundle along `Fᵢ` and a derivative of its tangential orthogonality. For TeX 2230–2237 and 2443–2455, connect the centered chart Hessian to the installation's fixed native chart, including its tangent change of variables and scaling. This leaves the anchored polar, its divided difference, the weighted estimates and the choice of uniform constants to be proved. For transfer to the unsmoothed graph, the second Gram lemma identifies *exactly* which bilinear cross term must be bounded. The comparison estimate for the smoothed graph still has to be constructed.
