# Full positive-radius estimates on the produced physical host

`CriticalEmbedding.NewBatch01.exists_mixedStress_radial_model_and_image_sublevel_host`
starts at the physical mixed-stress pencil at the base covector. Its hypotheses
include rank `r ≥ 4`, the specified dimension identity, surjectivity of `C`
and surjectivity of the pencil's normal-block composition.

| Existing theorem | Witnesses used |
| --- | --- |
| `exists_gram_unit_immersed_mixed_stress_host` | One call produces the material guard and, at each ordinary point, the chart `H`, left inverse `Ψ`, guard ball and finite raw derivative menu. It supplies the angular bounds on this ball for the same `μ` and original `Q`. |
| `mixedStress_gram_radial_model_and_image_sublevel_bound` | One call transfers the supplied angular estimate, the actual coordinate map, its left inverse germ and guard to the full positive-radius model. It supplies the model and restricted Hausdorff image estimates for the chosen joint Haar measure. |

The raw threshold is `ε`, the Gram-unit angular threshold is `mAng * ε`, and
the full-model and image threshold is `mRad * (mAng * ε)`. The power in every
bound is `1 / A`. The raw constant is `C₀`. The angular constant is
`C₀ * mAng ^ (-(A : ℝ)⁻¹)`. For each joint Haar measure, the model
constant is `B` and the intrinsic image constant is `(b : ℝ) * B`.

For a fixed chart, the first constants and `mAng` may depend on its angular
Haar measure. Each compact radius set `I ⊆ Set.Ioi 0` then receives one
`mRad > 0` below `ρ²` on `I`, before the joint Haar measure and the tests
are chosen. The theorem permits empty and zero-volume compact radius sets.
The Hausdorff dimension is `Module.finrank ℝ (ℝ × Z)`, where
`Z = RectPivotData (r - 2) 2 2 × (Fin d → ℝ)`.
