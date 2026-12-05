# AH30 candidate · the physical mixed-stress pencil in its central kernel

The proposed source is `CriticalEmbedding/NewBatch01/MovingPencil/Family.lean`, with one public theorem. This handoff was written before creating that source. It concerns a local smooth family of prescribed shape rows in fixed coordinates. It keeps the entire angular pencil on one fixed target, including at the actual central row. It requires only that the row be onto at the central mark. A theorem constructing that row from the marked physical geometry would sit upstream.

## Full proposed header

```lean
import CriticalEmbedding.Foundations.Phase1.CoordinatePencil
import CriticalEmbedding.NewBatch01.Continuation.PhysicalPencil

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Set
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D S V W : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem exists_smooth_central_kernel_mixedStress_family
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] W)
    (p₀ : D) {O : Set D} (hO : IsOpen O) (hp₀ : p₀ ∈ O)
    (hB : ContDiffOn ℝ ∞ B O) (honto : Function.Surjective (B p₀)) :
    ∃ (c : KernelAtlasChart B (B p₀).ker p₀)
      (L : D → StrongDual ℝ V →L[ℝ] StrongDual ℝ V →L[ℝ] (B p₀).ker),
      c.domain ⊆ O ∧ c.inclusion p₀ = (B p₀).ker.subtypeL ∧
      c.coordinates = (B p₀).ker.orthogonalProjectionOnto ∧
      ContDiffOn ℝ ∞ L c.domain ∧ L p₀ = mixedStressRieszPencil j (B p₀) ∧
      ∀ p ∈ c.domain, ∀ ξ : StrongDual ℝ V,
        L p ξ = (InnerProductSpace.toDual ℝ (B p₀).ker).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (coordinatePencilOperator j ξ (c.inclusion p)) ∧
        (L p ξ).ker = (mixedStressPencil j (B p) ξ).ker

end CriticalEmbedding.NewBatch01
```

Here `A p := c.inclusion p`. The structure itself retains the open domain, membership of `p₀`, smoothness of `A`, the actual `c.fiberEquiv p hp : (B p₀).ker ≃L[ℝ] (B p).ker`, its exact ambient inclusion, and the equation for its inverse. The third field in the theorem specifies the single ambient readout of that inverse. Thus for `v : (B p).ker` the identity is `(c.fiberEquiv p hp).symm v = (B p₀).ker.orthogonalProjectionOnto (v : S)`. The fixed projection is the readout from the *moving* fiber to the *central* model. The forward map from the central to the moving kernel is generally a graph over that model. This distinction matters even for two different lines in the plane.

## Proof dependencies

| Step | Reused public proof | New use at the physical pencil |
| --- | --- | --- |
| 1. Choose the existing kernel chart once | Phase1 `exists_local_kernel_chart` in `KernelBundle.lean` | Apply to the local row `B`, `O`, `p₀`, and its actual central surjectivity. Use its `U,A,φ`, smoothness on `U`, and exact inverse projection to fill `KernelAtlasChart B (B p₀).ker p₀`. Its `domain` is `U` and its coordinates are the central projection. At `p₀`, the projection on a member of the central kernel is itself. Hence `φ₀.symm v=v`, `φ₀ u=u`, and `A p₀=(B p₀).ker.subtypeL`. |
| 2. Bundle all angles | Phase1 `coordinatePencilOperator` and `coordinatePencilOperator_apply`, pinned contraction operator and Mathlib continuous linear postcomposition | For fixed `ξ`, `J ↦ coordinatePencilOperator j ξ J` is already a continuous linear map. The dependence of this map itself on `ξ` is linear by evaluating at `J,b,u`: the value is `ξ(contractionKernelCovectorEval (j (J u)) b)`. Bundle this dependence using finite dimensionality of `StrongDual ℝ V`, flip the resulting continuous bilinear operator, and postcompose by the fixed inverse Riesz isomorphism twice at operator level. This constructs one continuous linear assignment from `J` to the complete angular pencil. Compose it with the one smooth `A`. This proves smoothness in the operator norm for *all* angles together. No pointwise-to-norm regularity assumption is necessary. |
| 3. Identify central and moving kernels | Phase1 `KernelAtlasChart.coordinatePencil_ker`, `normedMixedStressPencil_eq_mixedStressPencil`, and B01 `mixedStressRieszPencil` | At the center, evaluate the two angular operators at `ξ,b` and use `A p₀=subtypeL`. The full ambient coordinate reading is definitionally the original mixed-stress reading on that subtype. Postcomposition uses exactly the Riesz isomorphism in B01. At each `p`, its injectivity preserves the kernel, and Phase1 identifies the coordinate kernel with the actual `(B p).ker` reading. The returned kernel equality is an equality of submodules of the original angular dual. |

The theorem allows zero-dimensional fibers, zero angular covectors, disconnected or unbounded local domains, and an infinite-dimensional parameter domain. No sample probability, positivity of a symbol, chosen row frame, high corank, angle transversality, global surjectivity of the row family, or user-supplied kernel-coordinate family enters this local result. The Riesz map in the output acts only on the central *row kernel*. The prescribed tangent cometric used to set radial length in AH23/AH29 is a different object.

## Inputs to the native radial theorem

**The given metric.** `Foundations/Target.lean:28` quantifies `g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)`. This is exactly the metric argument of AH23 and AH29 with `V := E n`. The closed/boundaryless hypotheses of the final target play no role in this local identification. `NativeMetricBounds` gives chartwise tangent bounds, `NativeGram/Tangent` gives the positive tangent cometric and smooth coefficients, and `Phase1/StressMetric` constructs the different metric on the dual stress fiber. A second conversion of the target metric is unnecessary. The prescribed metric alone cannot produce a shape row or elect an ordinary point.

**Actual operator and equation.** Given the material shape row in one fixed coordinate model, the proposed result constructs `L`. For an affine projective chart `e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V`, put `M(p,θ) := L p (e (1,θ))`. Operator evaluation and the new joint operator regularity give smoothness near the central material, while at `p₀` this is exactly the existing physical pencil in the original angles. Its right kernel at each material is the kernel of the original mixed-stress pencil of `B p`, including when those kernels have different representations as output spaces.

At a marked ordinary pair with `M₀=M(p₀,θ₀)` of corank two, one can take `R(p,θ) := rankQSchur M₀ (M(p,θ))`. The output space is `M₀.ker →L[ℝ] M₀.rangeᗮ`. B01 `analyticAt_rankQSchur` on the invertible reference pivot gives smoothness there. Pinned `rankQSchur_eq_zero_iff_rank`, rank-nullity on the fixed domain, and the new physical kernel equality identify its zero set with true physical corank two on that pivot. The pivot is invertible at the reference operator and remains so near it. A square shape budget and true corank two give output dimension four. At a specified ordinary point, the vertical differential of this literal equation is the original normal block of `M₀` applied to the actual angular variation. The pinned derivative formula supplies that identity. **The corank-two hypothesis alone does not imply that this angular normal map is onto.**

**How the four independent normal directions can be supplied.** If the selected high node comes with the required true angular surjection, B01 `actual_pencil_schur_data` and `exists_analytic_submersion_openChart` give its high-node matrix `S₀(θ)` as first component of an actual analytic coordinate change with analytic inverse. On its whole source, the derivative of the forward chart is surjective by differentiating its right-inverse germ at the image point. Postcomposing with the first projection makes `D S₀` onto there. Pick at the ordinary point a genuine rank-`r-2` minor, using B01 `exists_ordinaryPivotChart` with independent row and column choices. On that pivot one may choose the residual in the *existing high-node matrix* to be `R = rectangularNormal ∘ splitBlocks ∘ reindex ∘ S`, where `S(p,θ)` is the high reference Schur matrix of the very same moving `M(p,θ)`. The split into four blocks and the two index permutations are linear isomorphisms. `rectangularNormalChartSpec` proves surjectivity of the differential on these blocks by its bottom-right two-by-two block; composing onto maps produces four actual angular directions for this chosen `R`. Its zero set is the original rank stratum by `rectangularRankIffSchurZero`, the invertible minor, and B01 `original_corank_two_iff_schur_rank`. This is a downstream assembly route. The existing APIs do not identify the derivative of a separately chosen ordinary residual with that of this iterated residual. The caller should select the stated residual, or provide its own justified normal-equivalence proof. AH30 does not claim that assembly.

**Reference graph and all original quadratics.** At `p₀`, AH13b can be used on its original `j,B p₀,e` with the shape/dimension/high-node hypotheses. It returns one `H,Ψ,z₀,δ` at every actual ordinary point in its neighborhood. Set `σ₀(y)=(H y).val` and take the open `Metric.ball z₀ δ`. The chart supplies the analytic reference map, analytic ambient readout and exact left-inverse germ. Every `H y` lies in the physical corank-two subtype. Shrinking the neighborhood of `z₀` to the chosen Schur pivot gives the required `R(p₀,σ₀ y)=0` germ. For the requested affine quadratic `q` on `ℝ × P`, use the same sphere normalization and push `q` through `e.symm`; the original normalized jet floor on the closed ball gives a nonzero jet on its open ball. `original_quadratic_germ_of_unit_directional_jets` removes normalization for every original nonzero `q`. The already written B01 `HostRefinements/MixedStressSublevel.lean` performs that exact coordinate change. No second election of `H,Ψ` or of a physical frame is required. The affine chart, actual high corank and its permitted angular surjection remain original data; `L p₀` agrees on every angle precisely so that those data can be reused.

**Original physical ownership.** The native `chartSecondFormArray` and `nativeSecondFormArray_eq_scaled` in Installation apply to a supplied actual immersion and its coordinate chart. They control the second-form arrays and their jets. Their conclusions do not supply an elected onto stress row in the prescribed local target coordinates, a high angular mark, or a normal surjection. The original P01.05.c/P04.03.b/P05.01.a owners control the true high-node normal and the signed ordinary opening, and P05.02.a/d controls the determinant Hessian and common persistence with the physical signs, speeds and ratio. `P04.exists_smooth_schur_family_lift` uses an already supplied analytic chart to lift a chosen matrix family. B06's H15/H31 family readings concern the actual elected left/right tables and still require identification of those material data. B05 `exists_fixed_material_kernel_comparison` compares entire kernel bundles for given onto held rows; latest B05 UT29 extends a supplied kernel map to the ambient bundle by the prescribed metric projection. Neither is a moving physical pencil statement. AH29's angular unit/kernel identity takes fixed `j,C`. Instantiating `R` with the moving pencil identifies the actual moving zero set. To make AH29's *separate kernel clause* refer to every `B p`, an explicit per-material downstream specialization of physical normalization is still necessary; the fixed `C` in that clause may not silently be replaced by `B p`.

## Read-only checks and pins

Issue 1 contained 435 comments through `7446128860` at review, including AH29 `7446025945`, the B05 UT29 claim `7446104081`, the B06 frame handoff `7444055973`, and the original signed-pencil public interface `7416865379`. Neither the issued contracts nor the target source tree supplied the all-angular, operator-norm smooth, centrally anchored family above. At `5f3ad6f8a66ccf00af2ca094022773e965c37192` the seven specific original P04 working-tree modules listed in B06's handoff still return 404, including `ElectedOperatorOpening`. Their declarations cannot serve as published dependencies. The proposed AH30 production path also returned 404. These checks authorize no claim or source creation.

| Public target source at the reviewed commit | Git blob |
| --- | --- |
| `Foundations/Target.lean` | `ed0881b479ad7be23df395174b1b3fe962363e71` |
| `Foundations/Phase1/KernelBundle.lean` | `089fca0832145085e4617dcdebb9692f289c364a` |
| `Foundations/Phase1/KernelAtlas.lean` | `3ffdf6ab22ee760bb98f2c0e4446fccd39aa2aa6` |
| `Foundations/Phase1/CoordinatePencil.lean` | `8ffd33470106d253cfb7f9b9bbbc8385c2cda119` |
| `Foundations/Phase1/WeightedPhysicalReading.lean` | `4cc1b2894d95a495adfc2bb0dfd855fe1091189c` |
| `Foundations/Phase1/PhysicalReading.lean` | `f753aa2070d9316f2ee05919d99865fa80a644df` |
| `Foundations/Phase1/StressMetric.lean` | `d8fdd18890d0381fc4a3fd78653589f21ecd34f5` |
| `Installation/InitialShapeRadius.lean` | `cf0ceb413ae3766f8d357873b901fb4c843efab4` |
| `Installation/NativeMetricBounds.lean` | `f0d8cc24c358341583f28ab52aa6965e2243ab0c` |
| `NewBatch05/FixedMaterialKernelComparison.lean` | `e2aeba8b9d0f6a94ef9c17fa2bc9ca556398c225` |
| `NewBatch01/Continuation/PhysicalPencil.lean` | `2d9bb07c1d77c1c5a618f1af993ea20fecd93c24` |
| `NewBatch01/Continuation/PencilSchurBlock.lean` | `520fb3027630c6a309309be178dd6fb69904c5bb` |
| `NewBatch01/ImmersedPencils/MixedStress.lean` | `2d91966d7da24f381206be4fab73c52b37342730` |
| `NewBatch01/HostRefinements/QuadraticNormalization.lean` | `e200c136ec0f7cb6410ce63351e8cdfb1f60aeea` |
| `SignedPencils/P04/SchurFamilyLift.lean` | `c97da427b6498c0c133daf85acb68171c6abf949` |

External mathematical code uses the repository's pinned `globalEmbedding` commit `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The manuscript revision is `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The physical mixed pencil is defined at line 1575 and its Schur host and persistence are used at lines 1959–1965.
