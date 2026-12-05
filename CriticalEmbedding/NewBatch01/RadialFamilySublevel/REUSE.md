# Reuse for the uniform radial Gram estimate

`mixedStress_gram_family_radial_model_and_image_sublevel_bound` takes the actual angular family `σ`, material Gram functions `G`, their coefficient smoothness and positivity on a neighborhood of `T × K`, and a common angular sublevel estimate. It evaluates the original quadratic on `χ p (r,z) = r • ν(p,z)` throughout. It retains the original closed angular guard whenever the caller supplies such a guard.

| Existing result | Use in the compiled theorem |
| --- | --- |
| B01 `mixedStress_gram_family_contDiffOn` | Supplies the actual jointly smooth Gram-unit covector, its unit value and its equality of physical mixed-stress kernels. |
| B07 `compact_radial_sublevel_subset` | Applied to `r²` on the compact positive radius set. Supplies one positive floor `m` for all angular and joint measures, material marks and quadratics. |
| Mathlib `ContDiffAt.exists_lipschitzOnWith` and `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` | Supply a single forward Lipschitz constant on the full compact parameter and radial source product. Restriction to equal material parameters controls each slice with the same constant. |
| B07 `exists_coordinate_measure_factor` and Mathlib `Measure.prod_prod` | Compare the actual joint Haar measure with radial Lebesgue measure times the angular Haar measure. Homogeneity of `Q` and the shared floor enclose each radial sublevel in the same radial set times the angular test at `t/m`. |
| B07 `exists_hausdorff_image_factor_of_haar` | Bounds the image of each tested subset by its source Haar measure using the common forward Lipschitz constant and the same joint Haar measure. The restriction identity uses the closed ambient quadratic test. |

For an angular bound `B t^(1/A)` on `0 < t < ε`, the joint bounds have exponent `1/A` on `0 < t < m ε`. Once the joint Haar measure is supplied, the proof chooses both model and image constants before the material, quadratic and test level. The Hausdorff dimension parameter is `finrank ℝ (ℝ × Z)`, including the radial variable. The theorem includes empty guards and radius sets of zero volume. B07 owns the generic area results. Probability laws on the actual sampled strata and independence of labels require the original sampling data. [Proof](Gram.lean) · [Dependencies and exact quantifier order](DAG.md) · [Compilation](BUILD.md)
