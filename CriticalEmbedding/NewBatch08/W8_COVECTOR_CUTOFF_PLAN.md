# Cutoff of the covector before the projected coefficient solve

TeX 2520–2527, 2575–2589, 2722–2729, 2784–2785, 2962–2966.
This is a proposed real chart interface. The fixed source is manuscript
commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`. The declaration
names, slots and algebra below precede implementation.

## W8a. Actual tangential lift and its differentiated cutoff

`TangentCovectorCutoff.lean` is owned by the reuse agent. The common
model and input binders are

```lean
{S E V : Type*}
[NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
[NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
(j : S ≃ₗ[ℝ] GlobalEmbedding.Paper.SymmetricSquare E)
(P : E → V) (c : E → StrongDual ℝ E) (x : E)
```

1. `tangentCovectorStrain j P c x : StrongDual ℝ S` is the descent of the
   actual symmetric pairing of `fderiv ℝ P x` and
   `fderiv ℝ (CriticalEmbedding.Installation.TangentPrimitive.coefficient P c) x`.
   The latter field is the original tangential lift of the covector through
   the first jet of P. Use the existing B09 `symmetricGram` and
   `symmetricGram_swap_slots` where practical. The pinned export
   `symmetricBilinearDescend` on the form's `toLinearMap₁₂` gives a map
   from the actual symmetric square. Compose with `j.toLinearMap` and
   use finite dimensionality of S to obtain its strong dual. No norm
   or replacement coordinate model is required on the quotient.
2. `tangentCovectorStrain_product j P c x (v w : E)` uses
   `symmetricBilinearDescend_product` and states

   ```lean
   tangentCovectorStrain j P c x (j.symm (symmetricSquareProduct E v w)) =
     (inner ℝ (fderiv ℝ P x v) (fderiv ℝ (coefficient P c) x w) +
      inner ℝ (fderiv ℝ P x w) (fderiv ℝ (coefficient P c) x v)) / 2
   ```

3. `tangentCovectorStrain_cutoff j P c (χ : E → ℝ) x` takes, in order,
   `hP : ContDiffAt ℝ 2 P x`, `hc : DifferentiableAt ℝ c x`,
   `hχ : DifferentiableAt ℝ χ x`, and
   `hinj : Function.Injective (fderiv ℝ P x)`. It proves an equality of
   full stress functionals

   ```lean
   tangentCovectorStrain j P (fun y ↦ χ y • c y) x =
     χ x • tangentCovectorStrain j P c x +
       CriticalEmbedding.Phase1.mixedStressCovector j (fderiv ℝ χ x) (c x)
   ```

   `TangentPrimitive.coefficient_pair` identifies a tangent paired with
   the original lift as the original covector value. The actual derivative
   is obtained by linearity of `dualTangentLift` in the covector together
   with Mathlib's `fderiv_fun_smul` and
   `TangentPrimitive.coefficient_differentiableAt`. Equivalently the
   paper's covector derivative can be read using the established
   `TangentPrimitive.coefficient_derivative_pair`, which includes its
   Hessian connection term. The mixed reading evaluates to the symmetrized
   pair of dχ and c with its exact factor one half. Use
   `symmetricBilinearDescend_unique` on pure products to obtain the
   full identity on arbitrary stresses. No derivative or cutoff error is
   an input.

## W8b. Projected normal covector and the general row residual

The root owns `ProjectedCovectorCutoff.lean`. Besides the model binders
above, take `{W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]`,
`H : S ≃L[ℝ] StrongDual ℝ S`,
`B : S →L[ℝ] W`, and the original forcing `T : StrongDual ℝ S` at x.
Use the source strong dual, normal strong dual and the same concrete
weighted right inverse in every term.

Implementation correction after the actual first strict W8b command:
the initial plan also carried `[FiniteDimensional ℝ W]`. The original
definitions of the row coefficient, weighted inverse expression and kernel
projection do not need that instance for these algebraic identities. Lean
correctly rejected its automatically included unused occurrence. It is
removed from the interface, giving the same identity for every real normed
row target; no linter is disabled. The first command's actual exit is 1,
recorded in `Validation/attempts/20261205T191137.634429Z-ProjectedCovectorCutoff.json`.
The upstream theorem asserting a genuine right inverse still requires its
own finite-dimensional, positive-metric and surjectivity hypotheses.

1. `projectedCovectorCoefficient H B j P c T x : StrongDual ℝ W` is
   `metricRowCoefficient H B (tangentCovectorStrain j P c x - (1/2:ℝ) • T)`.
2. `projectedCovectorCoefficient_cutoff H B j P c T χ x hP hc hχ hinj`
   proves

   ```lean
   projectedCovectorCoefficient H B j P (fun y ↦ χ y • c y) T x -
       χ x • projectedCovectorCoefficient H B j P c T x =
     metricRowCoefficient H B
       (mixedStressCovector j (fderiv ℝ χ x) (c x) + ((χ x - 1)/2) • T)
   ```

   The forcing is T on both sides of the reconstruction. The forcing
   correction vanishes at points with χ x = 1 or T = 0. The mixed
   cutoff reading remains.
3. `metricRowCoefficient_comp_eq_sub_kernelProjection H B (l : StrongDual ℝ S)`
   gives the reconstructed component of a general reading

   ```lean
   (metricRowCoefficient H B l).comp B =
     l - l.comp (metricKernelProjection H B)
   ```

   by the definitions in `Foundations/Phase1/MetricProjection.lean` and
   `CovectorReading.lean`.
4. `metricRowCoefficient_residual_eq_kernelProjection H B (l : StrongDual ℝ S)`
   names the actual unmatched residual

   ```lean
   l - (metricRowCoefficient H B l).comp B = l.comp (metricKernelProjection H B)
   ```

   For $l=\operatorname{sym}\nabla c-T/2$, the manuscript's full strain
   discrepancy is twice this residual after the physical row identification.
   Positivity of H and surjectivity of B give the existing weighted
   projection onto the true kernel, with the orthogonality slot stated in
   `metricKernelProjection_orthogonal`. Identifying it with an ordinary
   Hilbert orthogonal projection additionally uses a symmetric Riesz metric.
   Algebraic expansion of the stated identity
   does not need those extra premises. The original `metricRowCoefficient_comp`
   recovers the whole l if l annihilates that kernel. No annihilator
   assumption is imposed on the arbitrary forcing in W8.

## Dependency order and scope

| Predecessor | Output consumed |
| --- | --- |
| Original Installation `TangentLift` and `TangentPrimitive`, pinned symmetric-square descent and its uniqueness, original weighted mixed reading, B09 symmetric pairing | W8a actual stress functional and its differentiated cutoff |
| W8a and original metric row coefficient/right inverse and projection | W8b projected cutoff commutator, reconstructed component and unmatched kernel residual |
| Original Q01.01–02 comparison and normalized shape, transport to physical normal, complexification, weighted derivatives | Future physical application to the actual covector cutoff and reconstructed response |

In TeX 2523–2525 the physical row is
$\mathcal B=A E^t\mathrm{II}(\bar F)/\mu$ with the true normal frame,
positive strength and original stress metric. W8b produces a normal
**covector** in the model W. Its identification with the physical vector
and its placement by the same EA require the original normal Riesz and
frame data. Neither a generic B nor the second form divided by μ alone
performs that identification. W8 is a pointwise real cutoff calculation.
It leaves the original Q01.02 response, chart compatibility, Gaussian
cutoff estimates, reconstruction of the full physical position and higher
jet bounds to their existing owners.

## Independent consumers

The same independent-review agent owns `CovectorCutoffChecks.lean`.
It checks all seven exact public names, the complete cutoff signature,
the factor one half, the forcing term when the cutoff is not one, and
the distinction between the reconstructed row and the unmatched residual.
For the latter, the concrete row `B : ℝ² → ℝ`, `B(x,y)=x`, and reading
`l(x,y)=y` with the Euclidean metric give zero reconstructed coefficient
but nonzero kernel residual. This is a counterexample to incorrectly
discarding the missing row, not a counterexample to the paper.
