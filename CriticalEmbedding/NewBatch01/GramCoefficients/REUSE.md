# Finite material readings and the existing coefficient functional

For a fixed linear map `T : (Fin m → ℝ) →ₗ[ℝ] H`, let `bᵢ = T(eᵢ)`,
where `eᵢ` is a coordinate unit vector. The proof uses exactly one
indexed reading `G(p)(bᵢ)` per axis and one `G(p)(bᵢ + bⱼ)` per pair
`i < j`. They total `m(m+1)/2`. If `T` is degenerate, several indexed
readings can agree.

| Existing result | Use |
|---|---|
| B01 `quadraticCoefficientFunctional_apply_outer` | Evaluating the supplied family at the fixed outer product of any vector recovers the genuine pulled-back reading. Mathlib `ContDiffOn.clm_apply` then gives each scalar regularity test. |
| Mathlib `QuadraticForm.toMatrix'`, `LinearMap.toMatrix₂'_apply`, `QuadraticMap.associated_eq_self_apply` | Identify the diagonal coefficient with the original single-axis reading. |
| Mathlib `QuadraticMap.associated_apply` and `half_moduleEnd_apply_eq_half_smul` | Recover an upper-triangular coefficient as half the sum-axis reading minus half each individual reading. The argument takes place on the real pullback, so the physical space needs only `AddCommMonoid` and `Module ℝ`. |
| Mathlib `QuadraticForm.isSymm_toMatrix'` | Recover each lower-triangular coefficient from its upper-triangular partner. |
| B01 `quadraticCoefficientFunctional` and Mathlib `ContDiffOn.sum`, `ContDiffOn.smul` | Assemble the actual coefficient family from its finite expansion in fixed continuous linear coordinate projections. |

The published `continuous_quadraticCoefficientFunctional` gives continuity
from regularity of the matrix entries. The present theorem treats arbitrary
Mathlib regularity order and tests the original scalar quadratic readings
in both directions. The empty index type, zero map and arbitrary subsets
are included. [Published coefficient definitions](../FiniteJet.lean) · [Proof](FiniteReadings.lean)

The verified dependency closure includes published `FiniteJet`, B07
`AngularWitness`, B07 `CompactWitnessCover`, and the pinned Mathlib
`Analysis.Calculus.ContDiff.Operations` import. The intake records source
hashes, published Git blobs, the original strict producer receipt, the
precise objects and Mathlib companions. The earlier private object used
in attempt 04 is recorded separately. [Dependency intake](Logs/dependency-intake.json) ·
[Published project producer](../Logs/continuation-archive/jets-published/receipt.json)

In a fixed affine projective chart the substitution
`T = (e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap`
yields the coefficient hypothesis in the reference-family estimates.
Positive definiteness and the identification of the physical Gram form
remain inputs of those estimates. [Gram family](../GramFamily/Smooth.lean) ·
[Reference-family estimate](../ReferenceSublevel/Gram.lean)

The joint-import repair moves the existing inverse-of-two instance inside the sole proof. It creates no additional global auxiliary declaration, changes no public premise or conclusion, and leaves FiniteJet and QuadraticUnitSphere untouched. The permanent canonical query imports both published leaves in the original failing order. The independent combined native-cometric/reference-family consumer was rebuilt from new objects, so compatibility is checked on the real dependency graph rather than inferred from isolated source success.
