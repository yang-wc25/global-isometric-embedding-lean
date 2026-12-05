# Finite tests for the pulled-back Gram coefficients

The declaration
`contDiffOn_quadraticCoefficientFunctional_comp_iff_basis_readings`
holds for a fixed real linear map T from m coordinates into an algebraic
space H. Only an additive commutative monoid and a real module are required
on H. The equivalence concerns the coefficients of (G p) composed with T.
It needs neither an injective T nor a positive quadratic G, and imposes no
topology or regularity on a space of quadratic forms on H.

In one direction, evaluation of the coefficient functional at the fixed
outer product v ⊗ v gives G(p)(Tv). Take each axis and each sum of two
distinct axes. Conversely work on the real coordinate space after pulling
the quadratic back. Diagonal entries are the axis readings. For i < j the
ij entry is half the sum-vector reading minus half of each axis reading.
Symmetry supplies the lower-triangular entries. The original functional
is the double finite sum of these entries times fixed continuous coordinate
projections. All operations preserve the specified regularity order on the
given set O, including order zero, smooth order and analytic order.

There are m(m+1)/2 indexed tests. If the image axes of T are dependent some
physical readings may coincide. With m = 0 both reading families are empty
and the pullback functional vanishes. With m = 1 there is only the one
diagonal reading. For T = 0 all readings vanish. For the varying-Gram host
theorems, the relevant fixed T is the specified inverse homogeneous
coordinate equivalence; applications still supply the scalar regularity
and the separate positive-definiteness evidence required by normalization.

## Original single-entry independent verification

The recursive project graph contains four sources, including the target,
with three prerequisite objects. The fresh prefix uses the canonical
FiniteJet object SHA-256
`9b4145588f7f9fe4e1714085d9a1a314f8d8c37dc6e0df2bb71a610b01012037`,
for the published source SHA-256
`378cae8a7a6991b1c734349e01742ff25a0559a404adceb6f2fae86c2ad7dfc9`
and Git blob `c0fc8b66b7e789075d6a8acc5af436f39712857d`.
That source imports B07 AngularWitness and CompactWitnessCover. The earlier
author attempt 04 used a different cached FiniteJet object. The independent
result here uses the published dependency. Lean 4.35.0 strictly compiled
the exact target SHA-256 `7a20afdb885c99bfc0e6bd51f43caf68d8eee141b1b0b30bcbf68aa6aa7c0fd6`
and ran a separate full-signature and axiom query in 4.503 seconds.
Both commands reported exit code 0. The source log is empty and the exact
axiom set is `Classical.choice`, `Quot.sound` and `propext`.
Five original artifacts are in `Logs/independent/`. The raw query log
has SHA-256 `a6a7ebe0981069ba6879783636bf1bc68162943c93683d50d37dbed396aa2f18` and the receipt has
SHA-256 `e6799661fbfa3680f2964acdb5d4e81de0a86a90ee3d4821c3fb0b12a6e677b6`.


## Original single-entry aggregate verification

The explicit Lake build completed 2,436 jobs in 8.111 seconds,
and the default build completed 2,608 jobs in 1.563 seconds.
The standalone strict query completed in 2.627 seconds and its raw
output has SHA-256 `a6a7ebe0981069ba6879783636bf1bc68162943c93683d50d37dbed396aa2f18`. All three commands returned exit code 0.
Every one of the 1 requested names appears once with the three standard
axioms in the standalone query. All 11 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.

## Repair and joint-import verification

The original finite-readings proof exported an anonymous local instance with
the same generated name as a declaration in `QuadraticUnitSphere`. The
actual prescribed-metric sublevel consumer encountered the collision while
loading its native-cometric import and then its reference-sublevel import.
The repaired finite-readings source has SHA-256
`5f2c0c1e0b2978cd7447adc49f4c73578e72c467019cafac7ae6371f06d3eeb8`.
The instance now lives inside the proof. Comparing the original and
repaired theorem headers gives byte-for-byte equality.

The independent build verified 106 project and pinned package sources
and 103 prerequisite objects. In a new output directory, Lean 4.35.0
compiled the repaired finite-readings source, then the unchanged native
cotangent-metric source against it, then the actual prescribed-metric
sublevel source with both imports in their original order. A fourth
command queried all three declarations and their axiom closures. All four
exited 0. The source logs are empty and each declaration uses exactly
`Classical.choice`, `Quot.sound` and `propext`. All three objects agree
byte for byte with the corresponding fresh author builds. The native
cotangent-metric object also reproduces its earlier digest after recompilation.

The eight unchanged evidence files are in `Logs/compatibility-independent/`.
The independent receipt has SHA-256
`2bb4e6d872cb66894b2c7c5d4fc9b1566dd34e3ee08e66e28f128e15fe559c73`.
The query input is archived as text. The raw query has SHA-256
`68c24a0e9b3c6dcbe1cbf4cbe625e688a70f48f031a1bb4b36450ad305504efd`.
Lean's ordinary display folds the last part of the long sublevel signature.
The full source header through the final Haar estimate matches the
preimplementation statement character for character. The crosscheck records
the three object digests and the corresponding author receipts. The
finite-readings repair retains one public theorem. Its two downstream
declarations serve as integration witnesses here.

The repaired canonical Lake entry imports the finite-readings aggregate
and then the published `QuadraticUnitSphere`. The explicit build completed
2,482 jobs in 11.994 seconds, the default build completed 2,608 jobs in
2.080 seconds and the separate strict query completed in 2.587 seconds.
All commands exited 0. The one requested name appeared once with the
three standard axioms. All 12 source and configuration inputs had the
same SHA-256 and Git blob identities before and after the commands and
at independent readback. The repair gate receipt in
`../Logs/lake-gram-coefficients-02/receipt.json` has SHA-256
`4a1cc5e6919e0dabb81012566529ff27bbb2e73af66eadda4e70a1908233a377`.
