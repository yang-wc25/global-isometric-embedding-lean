# Sublevel decay for the same implicit chart and prescribed metric

The material-point map `x` determines the center of the tangent chart as
`x p₀`. Intersecting the original open material set with the preimage of
that chart's base set gives the open neighborhood `P'`. The openness of
`P'` follows from continuity of `x` on the given domain, and the center
belongs to it by the defining property of the preferred trivialization.
[Construction](Reference.lean)

The proof calls `tangentChart_cometric_posDef_and_contDiffOn_coefficients`
once on `P'`. Its quadratic is the diagonal of the inverse of the actual
prescribed tangent metric in this chart. The fixed projective-coordinate
equivalence gives the test map used for the finite coefficient functional.
The result supplies both positive definiteness and coefficient smoothness.
[Native cometric](../NativeGram/Tangent.lean)

The proof calls `exists_reference_family_gram_unit_sublevel_guard` once
with that same quadratic and the supplied ordinary equation. Its original
`ψ,U,W,X`, the positive radius `δ` and its smaller material neighborhood
`V₀` serve throughout. The pointwise equations, local uniqueness,
coincidence with the reference slice, analyticity of that slice and
nonzero quadratic germs are retained. The unit and kernel identities use
the same raw covector `e (1,ψ(p,z))` and its native Gram normalization.
[Reference-family estimate](../ReferenceSublevel/Gram.lean)

The angular guard is the compact model-space closed ball centered at
`z₀` with radius `δ`. For each compact material subset of `V₀` and
each additive Haar measure on the angular model, the returned constants
and positive exponent order serve every point of that compact subset and
every original quadratic of coefficient norm one. The source requires the
reference quadratic-germ certificate and the allowed angular normal
surjectivity for the ordinary equation. Identification of this tangent
chart, elected physical radius and actual sampling density remains a
geometric input of a physical application. [Registered interface](DAG.md)
