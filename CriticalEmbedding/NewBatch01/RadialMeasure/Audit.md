# Intrinsic area of a positive-radius Gram chart

The sole declaration `mixedStress_gram_radial_hausdorff_bounds` fixes a
Gram form, a mixed-stress pencil, its chart σ and its ambient angular
readout Ψ. Its source guard is exactly the compact product T = I × K,
where I is any compact subset of the positive radii. The map χ(t,z)
uses t times the unit-normalized original covector. Its ambient readout
Λ uses the square root of the same Gram form and the same projective
coordinate ratio.

Applying the verified split-immersion theorem at each (t,z) in T gives
the stated derivative splitting and a genuine inverse germ. At each point
this yields Λ(χ(t,z)) = (t,z), hence injectivity on T. The actual smooth
germs of χ on T and of Λ at the points of χ(T) give B07's compact immersion
comparison and both inequalities. The measure on the domain is an
arbitrary Haar measure on the whole product, restricted to T before
applying χ. The metric Hausdorff measure in the original strong dual is
restricted to χ(T) and has dimension 1 + finrank Z. The positive finite
comparison factors can depend on the fixed chart, guard and chosen measure.

An empty radial or angular guard gives zero measures on both sides. For
a zero-dimensional angular model the dimension is still one. A singleton
set of radii is also allowed; the displayed full product dimension need
not give positive measure to an angular slice of smaller dimension.
Material-uniform constants, radial sampling probabilities and independence
of labels are separate questions.

## Independent verification

The recursive graph verifies 71 project sources by SHA-256 and Git blob ID
and 70 prerequisite objects by SHA-256. The AH20 object is from our earlier
direct strict compilation and has hash
`16bf6db3694ab7de43b87f01977ae579adf21b25b839ccdb9189835331ab0394`.
The B07 HD3 object was matched to its original published source and has
hash `69675bb0e3a37536ab27270740b94b751a42e42d7e497cc49879c1daea29225c`.
The fresh project prefix excluded the target object. Lean 4.35.0 compiled
the exact source `03e01b1bd6ce06d23ddc427b56cb1f19f75f0e72a782ae0f44184cd6b836fb15` and ran its separate
full-signature and axiom query in 4.978 seconds. Both exit codes
are zero. The source log is empty. The axiom set is exactly
`propext`, `Quot.sound` and `Classical.choice`. Five original files are
in `Logs/independent/`. The kernel output has SHA-256
`33bc215ed521ff9337d30ba861195dea61db4544cc74bcdc7a27b9114ff8d1fe` and the independent receipt has SHA-256
`787204b2fb885b63799e2fa4b2373a6a2a4bba8939a7756f11dd3631b7855fc4`.


## Aggregate verification

The explicit Lake build completed 2,960 jobs in 8.586 seconds,
and the default build completed 2,608 jobs in 1.745 seconds.
The standalone strict query completed in 2.698 seconds and its raw
output has SHA-256 `33bc215ed521ff9337d30ba861195dea61db4544cc74bcdc7a27b9114ff8d1fe`. All three commands returned exit code 0.
Every one of the 1 requested names appears once with the three standard
axioms in the standalone query. All 78 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.
