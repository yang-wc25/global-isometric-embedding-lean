# Prescribed metric on an already selected moving-kernel chart

Pass the `c,L` from the already selected moving chart to
`tangent_cometric_on_moving_kernel_chart`. AH30 supplies both the
operator-norm smoothness of the complete angular pencil and its exact
coordinate and physical kernel readings.

| Existing producer | Data carried into the normalized pencil |
| --- | --- |
| AH30 `exists_smooth_central_kernel_mixedStress_family` | The chart inclusion at each material point and the pencil into the fixed central kernel; its operator at every covector has the same kernel as the moving physical row `B p`. |
| AH23 `tangentChart_cometric_posDef_and_contDiffOn_coefficients` | The prescribed cometric in the tangent chart at the reference marking, its inverse-metric reading, positive definiteness and smooth finite coordinate coefficients. |
| AH16a `mixedStress_gram_family_contDiffOn` | Smoothness of the Gram-unit covector over material and angle together. This covector does not depend on the fixed row passed to the smoothness theorem. |
| AH11a `mixedStress_gram_unit_readings` | Apply at each material with exactly `B p`. This identifies the raw and normalized moving physical kernels and supplies the scalar change to every original quadratic reading. |

The raw and normalized operator fields are jointly smooth on
`((U ∩ c.domain) ∩ P') ×ˢ W`. The entire angular set `W` stays the same.
The normalized operator is the positive scalar multiple of the raw one.
The three returned kernel equalities identify both central-model kernels
with the kernels of the actual moving pencil at raw and unit covectors.

To use the result with AH29, pass the same `ψ` as `σ` and the same
`V₀` as `U`. Its guard ball stays available. Every compact material
set in the resulting intersection remains inside `V₀`, so the already
obtained angular and radial estimates can be used there directly with
their original measures, exponent and order of choices.
