# Finite jets of the same supported forcing commutator in a moving chart

This proposal concerns the covector-cutoff coefficient in TeX 2575–2589 and 2722–2736, as recalled at lines 2962–2966. The manuscript measures finite derivatives at a common positive width on a buffered chart (2511–2517). Its source is `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex` at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`.

The proposed file is `CriticalEmbedding/NewBatch08/ForcingSupportedCutoffJets.lean`. It imports our strictly checked `ForcingSupportedCutoff` and the original `CriticalEmbedding.Installation.NativeAccelerationJets`. No Lean implementation has been started. The following three names would be public if the refinement is registered.

## Moving stress coordinates

Keep the W8s spaces `S,E,V,W` and its typeclasses. All displayed operators are real. Let `j₀ : S ≃ₗ[ℝ] SymmetricSquare E` be one fixed identification, and allow `j : E → S ≃ₗ[ℝ] SymmetricSquare E` to vary throughout the chart. The abstract symmetric-square quotient has an algebraic model. Take the jet table in the normed space of actual continuous operators on `S`, using the relative chart map defined unconditionally from `j₀` and `j`.

```lean
def relativeStressChart (j₀ j : S ≃ₗ[ℝ] SymmetricSquare E) : S →L[ℝ] S :=
  LinearMap.toContinuousLinearMap (j₀.symm.toLinearMap.comp j.toLinearMap)

theorem contractionKernelCovectorOperator_relativeStressChart
    (j₀ j : S ≃ₗ[ℝ] SymmetricSquare E) (b : StrongDual ℝ E) :
    contractionKernelCovectorOperator j.toLinearMap b =
      (contractionKernelCovectorOperator j₀.toLinearMap b).comp (relativeStressChart j₀ j)
```

At every `q : S` the latter identity is the existing `contractionKernelCovectorOperator_apply` with `j₀ (j₀.symm (j q)) = j q`. Thus `J(x) = relativeStressChart j₀ (j x)` is a literal function of the supplied geometric chart identification. In the smoothness and price hypotheses below, every derivative of this field through the specified order is included. `j₀` alone is fixed.

## Finite-jet contract

Use `CriticalEmbedding.Installation.NativeAccelerationJets.JetBudget`. It means `ContDiffOn` through order `k` on the open buffer `O`, a nonnegative numerical cap, and all inequalities `r^i * ‖iteratedFDeriv ℝ i f x‖ ≤ C` for `i ≤ k`, `x ∈ U`. `U` can be any subset of `O`, including an arbitrary annulus or the empty set. The equality identifying the actual commutator is proved on **all** of `O`, so ordinary Fréchet jets on `U` can be transferred through germs.

```lean
theorem projectedCovectorCoefficient_cutoff_jetBudget_of_forcing_support
    (H : E → S ≃L[ℝ] StrongDual ℝ S) (B : E → S →L[ℝ] W)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare E) (j : E → S ≃ₗ[ℝ] SymmetricSquare E)
    (P : E → V) (c : E → StrongDual ℝ E) (T : E → StrongDual ℝ S) (χ : E → ℝ)
    (k : ℕ) (r : {t : ℝ // 0 < t}) {O U : Set E} (hO : IsOpen O) (hU : U ⊆ O)
    (hP : ∀ x ∈ O, ContDiffAt ℝ 2 P x)
    (hinj : ∀ x ∈ O, Function.Injective (fderiv ℝ P x))
    (hc₁ : ∀ x ∈ O, DifferentiableAt ℝ c x)
    (hplateau : ∀ x ∈ tsupport T, χ x = 1)
    {AR AJ Ac Aχ : ℝ}
    (hR : JetBudget k r O U (fun x ↦ metricRowRightInverse (H x) (B x)) AR)
    (hJ : JetBudget k r O U (fun x ↦ relativeStressChart j₀ (j x)) AJ)
    (hc : JetBudget k r O U c Ac) (hχ : JetBudget (k+1) r O U χ Aχ) :
    JetBudget k r O U
      (fun x ↦ projectedCovectorCoefficient (H x) (B x) (j x) P
          (fun y ↦ χ y • c y) (T x) x -
        χ x • projectedCovectorCoefficient (H x) (B x) (j x) P c (T x) x)
      ((8 : ℝ)^k * ‖contractionKernelCovectorOperator j₀.toLinearMap‖ *
        AR * AJ * Ac * (Aχ / (r : ℝ)))
```

`hR` is the jet-and-regularity table for exactly the row inverse occurring in both coefficients. In particular, neither `H x` nor `B x` has been replaced by its value at a center. `hJ` similarly carries the jets of the moving chart through its actual transition from `j₀`. No regularity of `T` enters. The positive-width derivative cost is `Aχ/r`. The explicit derivative assumption `hc₁` ensures the pointwise exact product rule even for `k=0`.

## Proof dependencies and constants

1. Set `R(x) = metricRowRightInverse (H x) (B x)`, `K₀ = contractionKernelCovectorOperator j₀.toLinearMap`, `J(x) = relativeStressChart j₀ (j x)` and `ξ(x) = fderiv ℝ χ x`. Apply the already checked W8s supported-forcing identity pointwise on `O`, with the actual fixed-at-that-point `H x, B x, j x`. The functorial identity above rewrites its value as `((ξ(x).comp (K₀ (c x))).comp (J(x).comp (R x)))`. The right-to-left order of this map on `W` is `R(x)`, `J(x)`, `K₀(c(x))`, `ξ(x)`.
2. From the `(k+1)` input for `χ`, obtain an order-`k` budget for `ξ` with cap `Aχ/r`. Mathlib's `ContDiffOn.fderiv_of_isOpen` gives regularity, and `norm_iteratedFDeriv_fderiv` together with `r^(i+1) = r^i*r` gives every inequality. From `hc` obtain cap `‖K₀‖*Ac` for `x ↦ K₀ (c x)` by `ContinuousLinearMap.norm_iteratedFDeriv_comp_left`. These operations do not reprove a multilinear Leibniz rule.
3. Apply `JetBudget.bilinear` to the operator composition `ContinuousLinearMap.compL` with `ContinuousLinearMap.norm_compL_le` three times. The first two applications form `ξ(x).comp (K₀(c x))` and `J(x).comp (R x)`. The last composes those two resulting fields. The three factors `2^k` give `8^k`. The earlier `4^k` estimate applies to a **fixed** `j` and a varying `R`, when no chart-change derivative field is multiplied in. If `R` and `j` are both fixed, only the pairing of `ξ` with `c` remains a variable product. This proposal uses the simple compositional `8^k` bound, with no claim of optimality.
4. Transfer smoothness on `O` by equality there, then each ordinary jet on `U` by `Filter.EventuallyEq.iteratedFDeriv`. This prevents using equality only on a thin observation subset as a derivative identity. Nonnegative input caps follow from `JetBudget` itself. Positive `r` is used only where the derivative scale is divided out.

## Reuse and ownership

`Installation/NativeAccelerationJets.lean:36` already exports the required weighted bilinear inequality at arbitrary positive width. `Installation/NativeTangentialFactor.lean` has a private native-scale composition wrapper, and the proof above directly invokes the public width-dependent result. The pinned Mathlib exports both composition and differentiation estimates. No duplicate generic operator-calculus library is proposed.

`Foundations/Phase1/KernelUniform.lean:84` gives smoothness of the actual weighted row right inverse from the metric family and the surjective row data. Its line 100 gives a compact grade-zero bound. The pinned export `Smoothing.WeightedActualGram` supplies actual Gram inverse and free Gram right-inverse slow jets under its stated coercivity assumptions. Applying those or any future normalized-row producer to W8 requires the right inverse in the resulting table to agree with the exact `metricRowRightInverse (H x) (B x)` shown here. No construction of a raw inverse budget is included in this refinement.

B09 `Normal/StrengthenedFrameShape.lean:37` already computes the coordinate of `A Eᵀ II(F̄)/μ` from a self-adjoint strength and the supplied frame. B09 `Normal/WeightedFrameStrain.lean:67` combines normal coefficients and normalized shape-row tables in the strain. B09 Issue #1 comment `7444112248` owns the CB physical normal shape coefficient estimates. This proposal consumes input tables and leaves those production steps with their current owners. It makes no claim to choose the physical frame, normal Riesz map or `EA`, to manufacture a uniform inverse table, to transport a physical normal across patches, or to derive Schwartz decay on the cutoff annulus. The endpoint is an all-orders estimate up to the selected finite `k` for the same actual chart row covector already constructed in W8.
