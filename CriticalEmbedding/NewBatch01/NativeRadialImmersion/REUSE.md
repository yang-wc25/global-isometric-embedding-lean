# AH34 native radial readout

This consumer takes the witnesses of one AH29 call in the caller’s context. The inputs preserve the chosen chart, material guard, angular guard, ambient readout, material marking, native metric and original radius. With these arguments the statement uses precisely AH29’s cometric and normalized covectors. All pre-existing solution, unit/kernel and angular/radial/image estimates for the original family therefore remain available to the caller.

| Producer | Concrete use |
|---|---|
| AH26 `exists_smooth_family_readout_restriction` | Restrict the already selected smooth `ψ` to the guarded materials. The identity between the central slice and `σ₀` places the original analytic readout at the actual image basepoint. Retain all three smaller open sets and their map and analytic-readout conditions. |
| AH23 `tangentChart_cometric_posDef_and_contDiffOn_coefficients` | Obtain positivity and coefficient regularity from the same prescribed `g` at its material marking in the same chart. Pull the coefficients to the smaller product along its first projection. |
| AH31 `mixedStress_gram_family_radial_immersion_at` | Apply to the actual `ψ,Ψ,e,G` on that open product. It yields joint smoothness of the forward map and ambient readout at the image, the neighborhood left-inverse germ, and its point value at each positive radius. |
| Mathlib `Metric.nhds_basis_closedBall`, `NormedSpace.sphere_nonempty`, `Set.ssubset_iff_exists`, `measure_mono` | For an inner radius `s`, take `ρ=min δ s / 2` and `δ₁=min δ ρ`. A point at distance `2*ρ` proves both proper inclusions of the smaller closed ball. Restrict each original sublevel test by set inclusion. |

The three direct project imports have canonical receipts in `Logs/dependency-intake.json`, which records exact source, Git and object hashes and the package pins. AH29 provides the consumer’s arguments and remains in the caller’s context. The last inequality applies to every measure on the actual angular parameter space. Composing it with the original AH29 estimate preserves its witnesses and constants. Joint geometric conclusions on a compact material set require its containment in the new material neighborhood. General B07 two-sided measure comparisons, densities and the physical sampling law remain separate.
