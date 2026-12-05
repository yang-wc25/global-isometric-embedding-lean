# Original forcing inside the covector cutoff plateau

TeX 2575–2589 reconstructs the normal coefficient from the lifted tangential strain and the original forcing. TeX 2722–2729 cuts the final covector at a larger radius, places the incoming forcing inside the buffered region, and uses that same forcing in the subsequent solve. TeX 2962–2966 returns to this projection identity during chart transport. The reference is `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex` at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`.

The choice of nested radii enters through `hplateau`. The support of the original forcing is contained in the set where the cutoff takes the exact value one. Mere containment in the final cutoff ball does not imply this. The argument allows zero forcing, empty support, zero covector and vanishing cutoff derivative. It needs no derivative of the forcing.

## Exact interface

The reuse agent owns `CriticalEmbedding/NewBatch08/ForcingSupportedCutoff.lean`. Its single project import is `CriticalEmbedding.NewBatch08.ProjectedCovectorCutoff`. Both results are in `CriticalEmbedding.NewBatch08`, with `CriticalEmbedding.Phase1` and `GlobalEmbedding.Paper` open.

```lean
variable {S E V W : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem projectedCovectorCoefficient_cutoff_of_forcing_support
    (H : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W)
    (j : S ≃ₗ[ℝ] SymmetricSquare E) (P : E → V) (c : E → StrongDual ℝ E)
    (T : E → StrongDual ℝ S) (χ : E → ℝ) (x : E)
    (hP : ContDiffAt ℝ 2 P x) (hc : DifferentiableAt ℝ c x)
    (hχ : DifferentiableAt ℝ χ x) (hinj : Function.Injective (fderiv ℝ P x))
    (hplateau : ∀ y ∈ tsupport T, χ y = 1) :
    projectedCovectorCoefficient H B j P (fun y ↦ χ y • c y) (T x) x -
        χ x • projectedCovectorCoefficient H B j P c (T x) x =
      metricRowCoefficient H B (mixedStressCovector j (fderiv ℝ χ x) (c x))

theorem norm_projectedCovectorCoefficient_cutoff_le_of_forcing_support
    (H : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W)
    (j : S ≃ₗ[ℝ] SymmetricSquare E) (P : E → V) (c : E → StrongDual ℝ E)
    (T : E → StrongDual ℝ S) (χ : E → ℝ) (x : E)
    (hP : ContDiffAt ℝ 2 P x) (hc : DifferentiableAt ℝ c x)
    (hχ : DifferentiableAt ℝ χ x) (hinj : Function.Injective (fderiv ℝ P x))
    (hplateau : ∀ y ∈ tsupport T, χ y = 1) :
    ‖projectedCovectorCoefficient H B j P (fun y ↦ χ y • c y) (T x) x -
        χ x • projectedCovectorCoefficient H B j P c (T x) x‖ ≤
      ‖metricRowRightInverse H B‖ * ‖contractionKernelCovectorOperator j.toLinearMap‖ *
        ‖fderiv ℝ χ x‖ * ‖c x‖
```

## Dependencies and scope

The first result specializes `projectedCovectorCoefficient_cutoff` with the original `T x` on both sides. If `T x ≠ 0`, `subset_tsupport` gives `x ∈ tsupport T`, hence `χ x = 1`. If `T x = 0`, its scalar multiple vanishes directly. Thus `((χ x - 1)/2) • T x = 0` in both cases.

For the second result let `R = metricRowRightInverse H B : W →L[ℝ] S`, `K = contractionKernelCovectorOperator j.toLinearMap : StrongDual ℝ E →L[ℝ] (S →L[ℝ] E)`, and `ξ = fderiv ℝ χ x : StrongDual ℝ E`. The actual row coefficient is `(ξ.comp (K (c x))).comp R`, acting first by `R`, then by `K (c x)`, and finally by `ξ`. Two applications of `ContinuousLinearMap.opNorm_comp_le` and one of `ContinuousLinearMap.le_opNorm` give the four factors in the frozen order. Every operator norm refers to that same `H`, `B` and `j`. All four factors are nonnegative. The statement assumes no bound on the coefficient commutator.

`Foundations/Phase1/CovectorReading.lean` gives the row coefficient, `WeightedPhysicalReading.lean` gives the mixed stress covector, and the pinned export `ContractionCovectorFamily.lean` provides the contraction operator. `KernelUniform.lean` provides compact-family row inverse bounds upstream. The distinct outer scalar cutoff at TeX 3022–3024 acts in an observation integral. Main `221eb7596850b2416b6cf672b6581335b1846b23` has been compared with the locally checked `f4314ecd4a9bc2d461dcf3fb2d6040f71d27ec9a`. All 43 changed Lean sources or Markdown documents in the three intervening commits were read for overlap.

The result prices a single pointwise row-target covector. The original owner of Q01.02 retains the physical identification of `B` with `A Eᵀ II(F̄)/μ`, the matching metric and normal Riesz map, multiplication by the same `EA`, and their chart transitions. Estimates for varying row inverses, higher derivatives, scale gains on the cutoff annulus, and the resulting physical placement need their original inputs. This leaf assumes no annihilation of the kernel of `B` and makes no physical displacement identification.

The first strict parent-module run, `20261205T191137.634429Z-ProjectedCovectorCutoff`, identified the unused auxiliary hypothesis `[FiniteDimensional ℝ W]`. The two W8s headers above follow the corrected W8b typeclass list. The coefficient, its norm and the exact composition need only a normed space `W`. The initially registered plan had SHA256 `c4ea16382a86b5b0867eebf67c9dd0e8a3ebea911f770f3875b9dec0e643b214`, and the prior source with that redundant hypothesis had SHA256 `ec8a454ce136eb789dc9a4337fae0fc6af88e8f0748b6683c1864d4c9f5adfc9`.
