# Joint Gram chart and ambient readout at positive radius

`mixedStress_gram_family_radial_immersion_at` applies to any open material
and angular domain `O`, using its given smooth family `σ`, the material
coefficients of the actual positive quadratic `G`, and an open ambient
region on which the genuine pointwise chart readout `Ψ` is smooth.

| Existing result | How the proof uses it |
| --- | --- |
| `mixedStress_gram_family_contDiffOn` | Gives smoothness of the actual normalized covector `ν(p,z)` as both inputs vary. Its composition with the product projections, followed by multiplication by the actual radius, yields the joint forward map. |
| `mixedStress_gram_radial_immersion_at` | On each fixed slice, returns the positive radius and readout, the squared-radius reading and a smooth ambient inverse. Its material-independent angular component composes with the ambient second projection. |
| `quadraticCoefficientFunctional_apply_outer` | Evaluates each real quadratic at an arbitrary ambient covector from finite coefficient functionals and its quadratic coordinate monomials. Varying the material coefficients and covector simultaneously proves joint smoothness of `(p,ζ) ↦ G p ζ`; the positive squared radius permits the square root. |

The source open set consists of all `(p,(r,z))` with `r > 0` and
`(p,z) ∈ O`. The joint map `χ` is smooth there. Its literal ambient
readout `Λ (p,ζ) = (sqrt (G p ζ), Ψ (π ζ))` is jointly smooth at
each matching point. The return `Λ (p,χ (p,w)) = w` holds pointwise
and throughout a neighborhood in both the material and source variables.
The material space and angular space may be infinite dimensional.

For compact material and positive radial guards, the two joint smooth
germs and the pointwise return specialize to the C¹ and left-inverse
premises in the B07 uniform-area interface. This geometry theorem
contains no measure or compactness assumption.
