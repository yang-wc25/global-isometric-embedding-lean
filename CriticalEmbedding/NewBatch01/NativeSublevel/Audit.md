# The prescribed tangent cometric on the reference sublevel guard

`exists_reference_family_tangent_cometric_sublevel_guard` takes a prescribed
smooth Riemannian metric and a smooth material-point map x. The proof
chooses the actual mark x(p₀) as the tangent chart center. The open
material set P′ is P intersected with the preimage of that chart's base.
It contains p₀. The native cometric producer gives the positive
quadratic form G(p) and its value ξ(A(p)⁻¹ξ) in those coordinates. Its
smooth coefficient reading uses the inverse homogeneous coordinate map
for the same projective equivalence e used throughout the estimate.

One application of the reference sublevel theorem gives a single family
ψ, its local inverse equations and uniqueness, its agreement with the
prescribed reference chart, and the nonvanishing germs of every nonzero
original quadratic on that reference slice. A positive radius and angular
closed ball K are fixed before choosing a compact material subset T or
its angular Haar measure μ. The material neighborhood V₀ lies in U ∩ P′.
On V₀ × W the explicit normalized covector ν has G(p)(ν) = 1 and
preserves the kernel of the same mixed-stress pencil. For given T and μ,
one triple of constants C₀, ε and positive integer N gives the stated
bound for every p in T, every original quadratic of homogeneous coefficient
norm one and every 0 < t < ε.

The chart equation R, normal surjectivity at the reference mark,
dimension equality, analytic reference data and nonzero quadratic germs
remain inputs. The angular model Z is finite-dimensional and nontrivial.
The estimate uses a supplied angular-model Haar measure. Constructing the
paper's physical equation, geometric measure and global embedding requires
further results.

## Independent verification

The first author attempt encountered a duplicate generated declaration
while importing the native cotangent-metric module and then the
reference-sublevel module. Its diagnostic is retained in
`Logs/author-01/Source.log`. After the finite-readings producer moved
the anonymous instance into its proof, the independent verifier checked
106 project and pinned package sources and 103 prerequisite objects.
The verifier compiled the repaired finite-readings source, the native
cotangent-metric source against that fresh object, and this exact source in
a new directory. A fourth command queried all three declarations and their
axiom closures. Each command exited 0 and all three use exactly
`Classical.choice`, `Quot.sound` and `propext`. The downstream source has
SHA-256 `a1ab2aa663ed775af786567d42462652783f81cfaa2094d33d50cd3d5fb7e5ed`
and its independently produced object has SHA-256
`07ecb2f9d2a6dd533fed7d3e151b01dcb5ec18bd0424ce181b98e661be5db69b`,
the same as the successful author-02 result.

The independent raw query uses Lean's standard depth setting, which
folds the later part of the long type in its printed presentation. A
separate character-for-character comparison checks the entire theorem
header, through the final Haar bound, against `DAG.md`. The joint receipt
and comparison are preserved in
`../GramCoefficients/Logs/compatibility-independent/`. The receipt has
SHA-256 `2bb4e6d872cb66894b2c7c5d4fc9b1566dd34e3ee08e66e28f128e15fe559c73`
and the comparison has SHA-256
`e04fda37810bf2e2145f89dc3efe5cbaea91f02f7cb1eb3af2afef9df5dcaed1`.



## Aggregate verification

The explicit Lake build completed 3,193 jobs in 17.537 seconds,
and the default build completed 2,608 jobs in 5.022 seconds.
The standalone strict query completed in 3.495 seconds and its raw
output has SHA-256 `140c45efe55d66dce6e8bffb5c87ed4ecd20b6d4236149a0c687d8225e3c3b97`. All three commands returned exit code 0.
Every one of the 1 requested names appears once with the three standard
axioms in the standalone query. All 84 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.
