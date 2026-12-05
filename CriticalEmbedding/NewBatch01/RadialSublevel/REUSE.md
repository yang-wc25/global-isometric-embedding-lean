# Mathematical contract for the radial sublevel transfer

Fix a Gram-unit angular chart ν on K and a compact radial set I contained
in the positive half-line. For an angular Haar measure μ assume a bound
B t^β for all normalized original quadratics Q applied to ν, with the
same exponent β = 1/A and cutoff ε. The theorem produces m > 0 with
m ≤ r² for all r in I. For every joint Haar measure η on ℝ × Z it then
produces constants C₀ > 0 and b > 0 before Q and t are chosen.

On I × K the tested covector is χ(r,z) = r • ν(z). For 0 < t < mε
the η-measure of the original-Q sublevel is at most C₀ t^β. The Hausdorff
measure of the same closed test restricted to χ(I × K) is at most
b C₀ t^β. This measure has dimension finrank ℝ (ℝ × Z), which includes
the radial coordinate. The coefficient norm is the actual
`homogeneousCoefficientNorm (Q.comp e.toLinearMap)`.

| Existing interface | Use |
| --- | --- |
| B07 `compact_radial_sublevel_subset` | Apply on I to r ↦ r² and then to the constant angular reading at fixed z. The identity Q(r • ν(z)) = r² Q(ν(z)) bounds the joint set by I times the angular sublevel at t/m. |
| B07 `exists_coordinate_measure_factor` | Apply to η and volume.prod μ with the identity equivalence to account for the actual normalization of η. |
| Mathlib `Measure.prod_prod` | Compute the enclosing rectangle, even when I is disconnected. The compact radial guard has finite Lebesgue volume. |
| B01 `mixedStress_gram_radial_hausdorff_bounds` | Compare the Hausdorff measure on χ(I × K) with the pushforward of the same η restricted to I × K. |
| Mathlib measure map and restriction APIs | Evaluate the actual pushforward on the ambient closed quadratic test using continuity on the compact guard. |

The proof chooses C₀ as the maximum of one and the coefficient obtained
from the angular estimate, radial floor and Haar normalization. This
also covers empty or zero-volume guards. There is no positive dimension
requirement on the angular model. The fixed-material result uses an
angular estimate supplied at its input; generating that estimate on an
elected physical host belongs to a separate consumer.
