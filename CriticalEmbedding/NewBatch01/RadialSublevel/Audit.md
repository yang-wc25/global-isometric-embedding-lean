# Positive-radius model and image sublevel measures

`mixedStress_gram_radial_model_and_image_sublevel_bound` uses the same
fixed chart and actual positive-radius covector χ(r,z) = r • ν(z) in
both output measures. It assumes the angular power estimate for the
source Haar measure μ on K. Compactness and positivity of I give a
positive lower bound m for r² on I. A sublevel of Q(χ) on I × K is
contained in the rectangle I times the sublevel of Q(ν) at t/m, using
the original quadratic's exact scaling identity.

An arbitrary Haar measure η on the product differs on every measured
set by a positive finite scalar from the product of Lebesgue measure
and μ. The corresponding rectangle bound preserves the exponent and
changes the cutoff to m ε. Its positive coefficient remains available
when the radial set has zero Lebesgue volume. For the image estimate
the original ambient quadratic sublevel set is closed, and continuity
of χ on the compact guard gives almost-everywhere measurability for the
restricted measure. The pushforward sublevel is the original joint test;
AH22 gives the comparison from intrinsic image measure to that
pushforward. The result includes zero-dimensional angular models and
empty guards. It makes no independence or material-uniformity claim.

## Independent verification

The recorded source graph contains 90 project and
pinned-package source files and 89 associated
prerequisite objects, in addition to the Lean toolchain and mathlib.
The fresh output prefix excluded the target object. Lean 4.35.0 compiled
the exact source `63d447100501eb149530988ae39af8edd3036144e4e6d7b8dbd67829870a8546` and ran its full-signature
and axiom query in 6.190 seconds. Both commands returned exit
code 0, with an empty source log. The declaration depends exactly on
`Classical.choice`, `Quot.sound` and `propext`. Five original files
are archived in `Logs/independent/`. The kernel log has SHA-256
`e6af03a6f17dd3ffe264ea68cc43e5dc4dd51a6ad396c1501c90220e5532166b` and the independent receipt has SHA-256
`cd41416fce90b7d5e97c96c37a00cd4a02aa57775d372d3f9c949ae4734e63a5`.
## The selected ordinary mixed-stress host

`exists_mixedStress_radial_model_and_image_sublevel_host` starts with a
fixed pencil, the dimension budget, the specified corank r ≥ 4, the
normal-block surjection, and a fixed positive Gram form. Its ordinary
locus consists of covectors with actual kernel dimension two; the
reference mark belongs to the closure of that locus. The proof applies
the existing ordinary-host producer once. At each chosen ordinary point
it retains the same H, ambient readout Ψ, center z, radius δ, closed
angular ball, and finite raw jet menu. It applies the fixed-chart radial
theorem to exactly σ(w) = (H w).val and that same Ψ.

For the angular Haar measure, the first cutoff ε governs the original
raw quadratic. The second cutoff mAng · ε governs that quadratic on the
Gram-unit covector, using the positive lower bound mAng for 1/G(ξ).
For each compact positive radial set I and joint Haar measure η, the
third cutoff mRad · mAng · ε governs both the full model and its intrinsic
Hausdorff image, using mRad ≤ r² on I. All three use the same exponent
1/A and the same original coefficient normalization. The Hausdorff
dimension parameter is the dimension of the radial-angular model. A
common material-dependent Gram family, a sampling density and independence
across chosen labels require additional hypotheses and constructions.

The recursive independent graph contains 97 source files and 96
prerequisite objects. Its direct inputs reuse the independently compiled
ordinary-host and fixed-chart radial theorems. Lean 4.35.0 compiled the
new exact source
`149a65184f21181898d518a7eadf1ddabbaf6cd1e936c75e8817beed6e1a9164`
in a fresh directory and ran the exact-name query. Both commands exited
0. The source log is empty. With deep terms displayed, the raw query
contains the entire type, including the last image bound, and lists
only `Classical.choice`, `Quot.sound` and `propext`. The public theorem
header also matches the preimplementation declaration character for
character. The five original evidence files are in
`Logs/mixed-stress-independent/`. The raw query has SHA-256
`e6e1a1a5351f25b1f3273adad47b8a85121a7ceac20c446a51ba3821b12e8d58`
and the receipt has SHA-256
`a3c3e13beb14d9cf93cb2210f2c91b84b74ee114723b942c31b0399057510dfd`.



## Aggregate verification

The explicit Lake build completed 2,968 jobs in 18.118 seconds,
and the default build completed 2,608 jobs in 2.044 seconds.
The standalone strict query completed in 3.294 seconds and its raw
output has SHA-256 `7f090114e8406b48e5c6c16d33b13fba9f24521633d6da645e964c1835c7748b`. All three commands returned exit code 0.
Every one of the 2 requested names appears once with the three standard
axioms in the standalone query. All 86 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.
