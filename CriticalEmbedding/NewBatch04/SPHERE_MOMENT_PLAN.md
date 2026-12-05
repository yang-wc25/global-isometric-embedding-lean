# B04.M1: scalar moments used by the sphere Hardy normalization

Plan before implementation. This leaf only concerns the complex Gaussian
moments needed to identify the already constructed Hardy normalization. It
does not implement the real-pencil Gaussian or positive-Hessian transport
owned by original window 6. File: `SphereGaussianMoments.lean`.

For each `n : ℕ`, prove on the actual complex Lebesgue measure
`∫ z : ℂ, ‖z‖^(2*n) * exp (-‖z‖^2) = Real.pi * n.factorial`.
Then for `a : Fin m → ℕ`, prove on the actual product Lebesgue measure
`∫ x : (Fin m → ℂ), (∏ i, ‖x i‖^(2*a i)) * exp (-(∑ i, ‖x i‖^2))
 = Real.pi^m * (∏ i, (a i).factorial : ℕ)`. Empty products and `m=0`
remain included; no integrability or moment formula is assumed in the target.

Reuse the pinned Mathlib `Complex.integral_rpow_mul_exp_neg_rpow`,
`Real.Gamma_nat_eq_factorial`, `MeasureTheory.integral_fintype_prod_volume_eq_prod`,
and the exponential finite-sum/product laws. The source is the same fixed
manuscript, its orthonormal monomial normalization at lines 1675–1689.
DAG: exact Mathlib Gamma integral -> one complex coordinate -> finite product.
This numerical moment computation is independent of B03 CP14–16 and of the
polynomial Koszul algebra. The existing N1 factorial coefficient is a later
consumer of the sphere probability moment, not an assumption of this proof.

The sphere decomposition is a later unimplemented boundary: push the actual
complex product Lebesgue measure to EuclideanSpace using the true WithLp
continuous linear equivalence, use the full measure-preserving angular/radial
product (not the radial-only integral lemma), divide by the zero-th moment,
and normalize its sphere measure. Orthogonality and the actual L² unitary
completion remain further leaves. These are not counted as M1 results.
