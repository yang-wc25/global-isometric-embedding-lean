# Signed pencils · Phase 1 reuse audit

The manuscript is `yang-wc25/global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 1564–1967. The assignment and Lake pins were first read at target commit `349ac48fa159f454cdab696d10c332cbfcc2e09e`. The source inventory below distinguishes declarations verified in the target Lake environment from source-only candidates. The native probe checked 15 Mathlib and parallelizable-export declarations and printed the axioms of five theorems. [Native compilation receipt](logs/reuse-checked.log)

## Imports and exact signatures for the three direct bridges

**Moving the real kernel, 1579.** Import `GlobalEmbedding.Paper.SupportedRankKernelGraphVariation`. Within `GlobalEmbedding.Paper` the two source signatures (lines 81 and 103) use the actual continuously linear measurement. Write `B = C` with source the held space and codomain the residual space. The chart identifies the tangent with maps from the actual kernel to its orthogonal complement. The derivative takes every such map once variation of the actual operator is onto, by extending across the complementary subspace. Establishing that the sphere coefficients give all variations of the actual operator remains a separate step.

```lean
variable {S W : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

-- GlobalEmbedding.Paper.supportedRankKernelGraph_hasFDerivAt
∀ (B : S →L[ℝ] W) (hB : Function.Surjective B) →
  HasFDerivAt (supportedRankKernelGraph B hB)
    (supportedRankKernelGraphDerivative B hB) B

-- GlobalEmbedding.Paper.supportedRankKernelGraph_fderiv_rankOne
∀ (B : S →L[ℝ] W) (hB : Function.Surjective B)
(l : S →L[ℝ] ℝ) (ν : W) (q : B.ker) →
  (fderiv ℝ (supportedRankKernelGraph B hB) B) (l.smulRight ν) q =
    -(l q • (supportedRankKernelComplementEquiv B hB).symm ν)
```

The module imports `GlobalEmbedding.Paper.SupportedKernelBlockChart` and `GlobalEmbedding.Paper.SupportedRankKernelComplementInverse`. These real hypotheses apply at the material mark. The complex projective incidences in 1588–1617 require a separate scalar-extension argument. [Pinned source](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/SupportedRankKernelGraphVariation.lean#L17-L108)

**Physical weak readings, 1923.** Import `Mathlib.LinearAlgebra.Dual.Lemmas`. The signature at line 728 has only commutative ring and module hypotheses. Apply it to the functional on the held space sending a stress to its reading at the pair. Membership in the right kernel says that this functional annihilates the residual kernel. Its preimage by the dual measurement is unique because the measurement is onto. This gives the actual weak functional used in 1941. [Pinned source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dual/Lemmas.lean#L725-L731)

```lean
variable {R M M' : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

-- LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective
∀ (f : M →ₗ[R] M') (hf : Function.Surjective f) →
  LinearMap.range f.dualMap = (LinearMap.ker f).dualAnnihilator
```

**Nullity of a chart image, 1617 and 1950.** Import `GlobalEmbedding.Paper.AvoidanceDifferentiableImageNull`; its only import is `Mathlib.Topology.MetricSpace.HausdorffDimension`. This applies after the actual pullback has been covered by lower-dimensional charts with differentiable parameter projections. The countable cover, the rank strata and their dimension bounds must be constructed. Alternatively `GlobalEmbedding.Targets.FiniteParameterAvoidance` contains `GlobalEmbedding.Paper.finite_parameter_avoidance` for a smooth map on an open parameter set times a second-countable manifold of dimension `a`, with joint derivative rank at least `k > a` at the selected zeros. [Image theorem](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/AvoidanceDifferentiableImageNull.lean#L22-L26) · [Incidence theorem](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Targets/FiniteParameterAvoidance.lean#L48-L68)

```lean
open MeasureTheory

-- GlobalEmbedding.Paper.avoidance_differentiable_image_null
∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
{p : ℕ} (hdp : Module.finrank ℝ E < p) (s : Set E) (f : E → Fin p → ℝ)
(hf : DifferentiableOn ℝ f s) → volume (f '' s) = 0
```

## Source inventory and import boundaries

| Source and revision | Window 6 applicability | Licensing and build evidence |
|---|---|---|
| Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` | Bilinear forms, dual spaces, field extension, matrix Schur blocks, real chart avoidance machinery, ordinary Fredholm index. Exact names below. | Root LICENSE is Apache-2.0. The ordinary continuous-integration workflow succeeded at this pin. [CI](https://github.com/leanprover-community/mathlib4/actions/runs/38419929125) |
| Parallelizable export `yang-wc25/global-embedding-lean@3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` | Kernel graph and incidence tools above do not assume a manifold framing. The published endpoint uses a globally parallelizable source and an extra target dimension. | Root tree has no project-wide license file. `THIRD_PARTY/README.md` assigns Apache-2.0 to designated external sources. The exact-revision verification ran `lake build --fail-fast` and `lake env lean MainTheorem.lean` successfully in the export. [CI](https://github.com/yang-wc25/global-embedding-lean/actions/runs/41445467545) |
| Parallelizable private archive `yang-wc25/global-embedding@e81c8183cb1d6c7ccd6ef7643fa292ec31afe991` | The files under `lean/GlobalEmbedding/` for the three export modules `Paper/SupportedRankKernelGraphVariation`, `Paper/AvoidanceDifferentiableImageNull`, and `Targets/FiniteParameterAvoidance` were read at the pin. Each file's entire returned source matched the export. Use the one export Lake dependency. | No root project-wide license file found. Exact-pin Actions job reports successful compilation step, followed by failed declaration/type audit. [CI](https://github.com/yang-wc25/global-embedding/actions/runs/41425113162) |
| Local critical-dimension project `ivwumupy/JanetCartan@bfbed1e1b5b191c0932f05b597406dc6e9374db1` | `JanetCartan.Geometry.IsometricEmbedding.Main`, `JanetCartan.exists_local_isometric_embedding` (line 40) and `…_on` (60). For real finite-dimensional model dimension ≥5, a smooth Riemannian metric and a point, they return a smooth isometric embedding on a neighborhood, in the critical Euclidean dimension. Concrete pointwise candidates below. | Root contents contain two Lake files, a toolchain, an aggregator and the source directory. No root LICENSE. Exact-pin Actions query returned zero runs. Toolchain v4.35.0 and manifest Mathlib pin match target. The target has no JanetCartan dependency. No source adoption or package change is proposed here. [Endpoint](https://github.com/ivwumupy/JanetCartan/blob/bfbed1e1b5b191c0932f05b597406dc6e9374db1/JanetCartan/Geometry/IsometricEmbedding/Main.lean#L40-L70) |
| `leanprover-community/sphere-eversion@33ab3d626854a0f0f04ed5772e3102d652e96475` | `SphereEversion.ToMathlib.Geometry.Manifold.Immersion` defines `Immersion I I' f n` using `ContMDiff` and injective `mfderiv`, and `InjImmersion` adds injectivity. No specific signed-pencil or projective K-theory provider located in the 139-entry upstream tree. Existing export includes its adapted, namespaced subtree. | Root Apache-2.0. Manifest has the same Mathlib SHA. Exact-pin workflow step “Build project” succeeded and “Check declarations” failed. Separate direct import would need a coordinator decision. [Source](https://github.com/leanprover-community/sphere-eversion/blob/33ab3d626854a0f0f04ed5772e3102d652e96475/SphereEversion/ToMathlib/Geometry/Manifold/Immersion.lean#L48-L66) · [CI](https://github.com/leanprover-community/sphere-eversion/actions/runs/39580360127) |

## Additional pointwise declarations

| TeX | Actual declaration and its limitation |
|---|---|
| 1567–1575 | Mathlib `LinearMap.BilinForm` in `Mathlib.LinearAlgebra.BilinearMap`, `LinearMap.BilinForm.IsSymm` in `Mathlib.LinearAlgebra.BilinearForm.Properties`, `Module.Dual` in `Mathlib.LinearAlgebra.Dual.Defs`. The bilinear form is linear in both slots, including over ℂ. `LinearMap.BilinForm.baseChange` and `baseChange_tmul` in `Mathlib.LinearAlgebra.BilinearForm.TensorProduct` give the scalar extension on elementary tensors. `LinearMap.finrank_range_add_finrank_ker` in `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas` gives square size from surjectivity and the two dimension equalities. |
| 1575, 1954, 1963 | `Matrix.fromBlocks_eq_of_invertible₁₁` and `Matrix.det_fromBlocks₁₁`, in `Mathlib.LinearAlgebra.Matrix.SchurComplement`, factor a block matrix and its determinant given an invertible pivot. They leave the actual choice of row/column changes, the derivative on kernels and restricted angular surjectivity to the pencil construction. |
| 1575, 1603 | `JanetCartan.ActualCarriers.pencil`, `pencilContinuousLinearMap`, `pencil_mulVec_self`, `hasFDerivAt_determinant`, all in `JanetCartan.Geometry.IsometricEmbedding.Reference.ActualCarriers.Pencil`, use an arbitrary real Euclidean frame of `n` stress matrices. An adapter must choose a basis of the *actual* kernel and identify its dual coordinates. Symmetry identifies the transposed argument order. The framed determinant calculation is portable across real charts. [Source](https://github.com/ivwumupy/JanetCartan/blob/bfbed1e1b5b191c0932f05b597406dc6e9374db1/JanetCartan/Geometry/IsometricEmbedding/Reference/ActualCarriers/Pencil.lean#L21-L100) |
| 1622–1634 | `JanetCartan.cubePencil_rank_add_two_le_iff` in `JanetCartan.Geometry.IsometricEmbedding.Reference.Corank` requires `5 ≤ n` and a nonzero direction, and characterizes corank ≥2 of the specific cube pencil by zero coordinates and their sum. The arbitrary linear pencil, the chosen definite plane and corank 96 require a new argument. [Source](https://github.com/ivwumupy/JanetCartan/blob/bfbed1e1b5b191c0932f05b597406dc6e9374db1/JanetCartan/Geometry/IsometricEmbedding/Reference/Corank.lean#L240-L251) |
| 1710–1738 | Mathlib `ContinuousLinearMap.IsFredholm`, `ContinuousLinearMap.IsFredholm.index_comp` (ordinary integer index), in `Mathlib.Analysis.Normed.Operator.Fredholm.Basic`; `ContinuousLinearMap.IsFredholm.eventually_nhds_index_eq` in `Mathlib.Analysis.Normed.Operator.Fredholm.Open`. The quasi-inverse API in Basic uses equivalence modulo **finite-range** operators. The continuous-symbol Toeplitz calculation first yields compact errors. It must supply the analytical passage from compact errors and both equivariant eigenspace indices. [Basic](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Operator/Fredholm/Basic.lean#L333-L374) · [Open](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Operator/Fredholm/Open.lean#L87-L98) |
| 1938–1941 | `JanetCartan.NormalInverse.rightInverse`, `apply_rightInverse` and `kernelProjection_formula` in `JanetCartan.LinearAlgebra.NormalInverse` implement the real finite-dimensional, onto operator's adjoint Gram right inverse and projection formula. They can support the two real solves in 1941 after proving actual ranks. The derivative of the complete divided shape operator and the physical lift continue to be required. [Source](https://github.com/ivwumupy/JanetCartan/blob/bfbed1e1b5b191c0932f05b597406dc6e9374db1/JanetCartan/LinearAlgebra/NormalInverse.lean#L79-L131) |

## Remaining import gaps

The checked pinned families did not yield a declaration for the projective dimension bounds of the two exceptional sets after electing a common real parameter (1586–1617), the tautological-line order on odd real projective space (1642–1648), the equivariant Toeplitz–Koszul computation (1675 onward), or the exterior-power/patching obstruction yielding the high-corank direction (through 1907). A search for these named constructions in Mathlib's and the parallelizable export's Lean sources found ordinary Fredholm theory and linear algebra, without the required combined conclusions. In particular, a module Grothendieck group does not identify stable isomorphism classes of topological complex vector bundles on these projective spaces. The actual simultaneous cubic election, positive Lagrangian extension for the selected physical rows, and the analytic host sublevel estimate (1941–1965) have no verified matching imported declaration in this audit.

## Native target build and declaration checks

The baseline target package built with its original `lakefile.lean`; `lake build` exited 0 at baseline `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed`. The baseline public entry then imported the proposition definition. The manifest and dependency HEADs used for the run are recorded separately. [Build receipt](logs/main-lake-build.log) · [Dependency revisions](logs/build-dependency-provenance.json)

For the additional reuse check, Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) ran with `LEAN_NUM_THREADS=1` in the original Lake workspace, with no manually supplied `LEAN_PATH`. Four of the eight imported module roots initially lacked native objects in both the target and the Foundations caches. Each row below was built in sequence with `lake build --fail-fast +<module>:olean`. Lake reused existing dependencies. The parallelizable export emitted module-system compatibility warnings during these builds. [Commands and output](logs/reuse-checked.log)

| Initially missing module | Lake exit |
|---|---:|
| `Mathlib.LinearAlgebra.BilinearForm.TensorProduct` | 0 |
| `GlobalEmbedding.Paper.SupportedRankKernelGraphVariation` | 0 |
| `GlobalEmbedding.Paper.AvoidanceDifferentiableImageNull` | 0 |
| `GlobalEmbedding.Targets.FiniteParameterAvoidance` | 0 |

The final `lake env lean -j1 ReuseProbe.lean` command exited 0 for probe SHA-256 `3fa210b590e2d17d6273f4ca7eba8560e983dd098c842e95ed4444af086e4082`. All 15 `#check` statements elaborated. Each of the five `#print axioms` commands returned exactly `[propext, Classical.choice, Quot.sound]`. [Full signatures and axiom output](logs/reuse-checked.log)

| Axiom-audited theorem | Use in this window |
|---|---|
| `LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective` | Descend a bilinear reading through an onto residual measurement |
| `GlobalEmbedding.Paper.supportedRankKernelGraph_hasFDerivAt` | Differentiate the actual kernel graph |
| `GlobalEmbedding.Paper.supportedRankKernelGraph_fderiv_rankOne` | Evaluate its derivative on a single rank-one variation |
| `GlobalEmbedding.Paper.avoidance_differentiable_image_null` | Exclude a lower-dimensional differentiable parameter image |
| `GlobalEmbedding.Paper.finite_parameter_avoidance` | Exclude the projected relevant zero set under the joint rank inequality |

These checks establish availability of the stated imports and theorem signatures in this workspace. The election, high-corank obstruction, physical Gaussian and global embedding still require their own proofs. JanetCartan and upstream SphereEversion were inspected at their pinned revisions and were outside the target dependency graph used for this run.

## Reuse of Endpoint's numerical bounds

Window 6 compiled `CriticalEmbedding.Endpoint.LogarithmicChecks` in its native Lake environment with one Lean thread. The module and its sole project import `CriticalEmbedding.Endpoint.DimensionChecks` both built. A separate importing probe checked nine declarations and printed the axioms of seven theorems. Both commands exited 0. The five logarithm and square-root theorems reported `[propext, Classical.choice, Quot.sound]`. The two integer Schur charge theorems reported `[propext, Quot.sound]`. The compiler issued module-system compatibility warnings for the Mathlib imports. The local file blobs matched the recursive tree of remote main `e7f7a1e51b8e610cd378ba5a087f6c7deb6ecb23`. [Complete build, signatures, source blob IDs and axiom output](logs/endpoint-numeric-reuse.log)

Let `d = CriticalEmbedding.Endpoint.pencilTestDimension n` and `S = CriticalEmbedding.Endpoint.ceilSqrt n`. The first definition uses the actual natural ceiling of the real logarithmic expression of TeX 1583 and 1625 at `r = c = 96`, including the final addition of 20. It uses `Real.log x / Real.log 2` for base-two logarithms. The second is `⌈Real.sqrt (n : ℝ)⌉₊`. The following are the checked statements available to P01 and to the P02 application in P03.

| Declaration in `CriticalEmbedding.Endpoint` | Hypotheses and consequence |
|---|---|
| `pencilTestDimension_le_dyadic` | For `0 < n` and `n < 2^(k+1)`, `d ≤ 8*96³*(k+3) + 56*96² + 20`. The proof includes the real logarithms and natural ceiling. |
| `pencilTestDimension_fits` | For `2^40 ≤ n`, `d + 2 ≤ n / 9`, hence there is sufficient dimension to fit a `d+1`-plane in a given `n/9`-plane. Choosing a definite slice requires the real inertia hypotheses. |
| `pencilTestDimension_small` | For `2^40 ≤ n`, `100*d ≤ n`. |
| `sqrtLossBudget` | From `(200*(C+128))² ≤ n` and `J ≤ C*S`, infer `100*(J+128*S) ≤ n`. The same absolute constant `C` must already control all required marks. |
| `schurBudget_of_corankBound` | Adding `2^40 ≤ n` to the two square-root hypotheses gives `50*(J+128*S+d) ≤ n`. This is the budget used by `restrictedSchurCharge_of_budget` and `fullSchurCharge_of_budget` for TeX 1592–1603. The restricted version also requires the terminal span dimension inequality `n / 20 ≤ l + 1`. |

The `2^40` threshold is a checked bound for the manuscript's real-ceiling formula for the specified numerical tests. Window 6 separately checked its integer dyadic estimate starting at `2^32` in `SignedPencilsScratch.dyadic_test_plane_budget`. Its blueprint explains the sharper plane-size derivation. This run did not compile a theorem combining the logarithm comparison with that integer estimate to give an exact-`d` conclusion on the `2^32` tail. Neither threshold supplies the incidence estimates, the existence of a high-corank direction or a final embedding threshold. [Window 6 integer check](Checks/Numeric.lean) · [Endpoint's real-ceiling proof](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e7f7a1e51b8e610cd378ba5a087f6c7deb6ecb23/CriticalEmbedding/Endpoint/LogarithmicChecks.lean#L21-L105)

The import chain ends at `Lean.Elab.Tactic.Omega` through `DimensionChecks`, with the additional Mathlib imports listed in the receipt. The proofs use integer dyadic bounds, logarithms, square roots and order inequalities. There is no import of SignedPencils or hypothesis supplying E01's geometric existence or P02's high-corank result. A coordinator can place these numerical declarations in a shared arithmetic module at interface freeze, allowing P01, P03 and E01 to consume them without a geometric dependency cycle. [Dimension checks](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e7f7a1e51b8e610cd378ba5a087f6c7deb6ecb23/CriticalEmbedding/Endpoint/DimensionChecks.lean)
