# B04.M2: actual ambient and sphere monomial moments

This plan precedes implementation, following the independent
SPHERE_REALIZATION_DRAFT and the completed N1/N2 interfaces. The fixed
source is the manuscript normalization at lines 1675–1689. B03 alone
produces CP14/14e and CP15–17; no finite exterior or tensor producer is
reimplemented here. Original window 6 retains the physical-pencil
Gaussian/Hessian arguments.

## M2a — ComplexAmbientHaar.lean (existing proof agent)

For m : ℕ, take the actual Y = Fin m → ℂ and
E = EuclideanSpace ℂ (Fin m). Define e : Y ≃L[ℂ] E as the inverse of
PiLp.continuousLinearEquiv, and define μ as Measure.map e volume.
Prove its actual IsAddHaarMeasure property using the existing theorem on
continuous linear equivalences. Prove the exact coordinate formula and
‖e x‖² = Σi ‖x i‖². Prove integral change of variables for this same μ
and the scalar Gaussian monomial moment on E by consuming M1. All m,
including m=0, are retained. Do not use the real-coordinate-only
PiLp.volume_preserving_toLp as a complex-coordinate theorem.

Reuse: continuousLinearEquiv.isAddHaarMeasure_map,
MeasurableEquiv.toLp, integral_map_equiv, EuclideanSpace.norm_sq_eq.
No integrability, volume identity, or moment formula is an input.

## M2b — RadialGaussianMoments.lean (existing reuse agent after M1)

For m>0 and k:ℕ, prove the actual radial integral under
Measure.volumeIoiPow (2*m-1) of r^(2*k)*exp(-r²) equals
((k+(m-1)).factorial : ℝ)/2. Keep the measure's actual Ioi subtype and
density exactly as in HaarToSphere. Use Mathlib integral_withDensity
and the real Gamma integral, with the true exponent and positivity.
Prove the value is positive/nonzero and the k=0 specialization. This
is a scalar integral leaf; it does not assert a sphere decomposition.

## M2c — SphereMonomialMoments.lean (root after M2a/M2b)

Require m>0 explicitly. Use the exact μ from M2a, its actual
μ.toSphere on Metric.sphere (0:E) 1, and the full measure-preserving
angular/radial product. Prove the Gaussian integral factors as the
actual angular monomial integral times M2b's radial value. Produce
finiteness and nonzero mass for the sphere measure, then normalize
that same measure to an actual probability measure σ. Prove
∫u, ∏i ‖u_i‖^(2*a_i) ∂σ = (hardyMonomialNorm a)^2.
The zero moment must cancel the Haar normalization rather than assuming
that μ is the canonical complex Euclidean volume. The origin must be
removed through the real nontrivial Haar no-atom property. The m=0
ambient statement from M2a never becomes a probability on an empty sphere.

Reuse the full Measure.measurePreserving_homeomorphUnitSphereProd,
integral_prod_mul, the finite-measure normalization API and N1's
actual factorial coefficient. The radial-only norm integral lemma
does not apply to the angular-dependent integrand.

## Graph and remaining edges

M1 → M2a; Mathlib real Gamma → M2b; M2a + M2b + N1 → M2c.
The existing independent reviewer checks actual measures, constants,
positivity, zero coordinates, m=1 and every native axiom output.
Off-diagonal monomial orthogonality, the actual L² evaluation map,
its norm preservation and the unitary extension remain further leaves;
LinearEquiv.extendOfIsometry is available once those real inputs are
proved. No norm equality or unitary map is assumed here.
