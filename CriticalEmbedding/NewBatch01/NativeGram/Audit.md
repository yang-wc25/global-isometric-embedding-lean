# The prescribed cotangent metric in the chosen tangent chart

The sole public declaration
`tangentChart_cometric_posDef_and_contDiffOn_coefficients` starts with the
given smooth positive Riemannian metric g, a material-point map x smooth
on O, and the condition that x(O) lies in the chosen tangent trivialization.
The vector-space model is V and the cotangent model is its strong dual.
The two arguments of the chart representation A(p) of the native metric
use the inverse of that same tangent trivialization at x(p).

The smooth Hom section of g, composed with x and read in its fixed
trivialization based at i, proves smoothness of A on O. The two tangent
chart membership obligations follow from the one supplied chart condition;
the scalar chart has full domain. Positivity of g on nonzero tangent
vectors implies A(p)(v)(v) > 0 in coordinates. This implies injectivity
of A(p). The finite-dimensional equality of the dimension of V and its
real strong dual then gives a continuous linear equivalence at each
p in O. No separate smoothness or invertibility of a coordinate matrix
is required as input.

The displayed cometric G(p)(ξ) is exactly ξ(A(p)⁻¹ ξ). Invertibility makes
A(p)⁻¹ ξ nonzero for nonzero ξ, so the coordinate tangent positivity gives
positive definiteness of the original cotangent cometric. Smooth inversion
and evaluation give smoothness of the scalar readings for each fixed
coordinate covector. AH21 then gives the claimed coefficient regularity for
every fixed linear map T, including T = 0 and the empty coordinate space.
No openness or compactness assumption on O is used.

This concerns the dual of the tangent model; a Riesz form on the symmetric
stress fiber alone would not give that cotangent metric. Identifying the
material normalization used in a specific physical phase construction with
this chart cometric is a separate obligation.

## Independent verification with the original finite-readings object

The recursive graph verifies 27 project and pinned package sources by
SHA-256 and Git blob ID, and 26 prerequisite objects by SHA-256. The
AH21 object was the earlier direct independent build, byte-identical to
the corrected author-05 object. Twenty-two original project and external
package modules were matched to their producer traces and the actual log
entries of the published B05 builds. The globalEmbedding and mathlib
revisions were checked against the Lake manifest.

The fresh project prefix excluded the target object. Lean 4.35.0 compiled
the exact source `48298b973c777d2573e7a93a2310bd19318b87fc3734d42e9babef7d1d79af97` and ran a separate
full-signature and axiom query in 12.979 seconds. Both commands
returned exit code 0. The source log is empty and the axiom closure is
exactly `Classical.choice`, `Quot.sound` and `propext`. Five original
files are in `Logs/independent/`. The kernel log has SHA-256
`fd49a9934840743aae765a4b4e8b8e8ac2c9e2e41a57fe72f2f2df15717384fd` and the independent receipt has SHA-256
`4f2449071ac41dfe7de129453ed7c83bece923dad6d3b6b5b1f0d85798a08797`. The recorded first author attempt failed to
resolve the field notation converting the bilinear to a quadratic form.
The checked source uses the explicit `LinearMap.BilinMap.toQuadraticMap`
for the same construction.


## Recompilation against the repaired finite-readings dependency

The downstream prescribed-metric sublevel source exposed a generated-name
collision between two imported dependencies. The finite-readings producer
moved its anonymous `Invertible (2 : ℝ)` instance into the proof while
preserving its complete public statement. The independent verifier rebuilt
that producer from source, rebuilt this native cotangent-metric theorem
against its new object, and rebuilt the actual downstream consumer in the
same fresh directory. All three source commands and the joint exact-name
axiom query exited 0. This module's own source stayed at
`48298b973c777d2573e7a93a2310bd19318b87fc3734d42e9babef7d1d79af97`.
Its independently regenerated object has SHA-256
`d4c43eec45eb600d66de1e1afbed83f3ff51761578b2ca92dce08d5fab516293`,
identical to the fresh author-03 result and its earlier object.

The new finite-readings object has SHA-256
`f9970d010cfb75428c00cddc05530b5903445992f25ac368c05f3c063cca989f`.
The independent three-source receipt is
`../GramCoefficients/Logs/compatibility-independent/receipt.json`,
SHA-256 `2bb4e6d872cb66894b2c7c5d4fc9b1566dd34e3ee08e66e28f128e15fe559c73`.
The native theorem again uses exactly `Classical.choice`, `Quot.sound`
and `propext`. Its source and proof still concern the prescribed tangent
metric in the chosen chart.



## Aggregate verification

The explicit Lake build completed 3,192 jobs in 19.345 seconds,
and the default build completed 2,608 jobs in 2.170 seconds.
The standalone strict query completed in 6.272 seconds and its raw
output has SHA-256 `f0a7f912e3257e3412bbac3dde0bf630cb6990701c0c974a796d226f8e2af7a3`. All three commands returned exit code 0.
Every one of the 1 requested names appears once with the three standard
axioms in the standalone query. All 83 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.

The repaired aggregate checks the native cometric and reference-sublevel imports together in the consumer’s order. Its receipt is `../Logs/lake-native-gram-02/receipt.json` with SHA-256 `4a252922817e39ea344ea32e90c99de04f061a536944933967621cb2d70d8e67`. The earlier isolated aggregate remains in `../Logs/lake-native-gram-01/`.
