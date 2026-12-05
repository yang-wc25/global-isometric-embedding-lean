# The positive-radius Gram chart

The declaration `mixedStress_gram_radial_immersion_at` uses the actual
covector ξ(z) = e(1,σ(z)), its unit normalization ν(z), and the product
chart χ(t,z) = t • ν(z). Its explicit ambient readout Λ has first component
the square root of the Gram value and second component Ψ applied to the
projective coordinate ratio.

At every t > 0 and every z, the Gram value on χ(t,z) is t² and the first
affine coordinate of e⁻¹χ(t,z) is the nonzero scalar t/√G(ξ(z)).
The positive square root is therefore t, and the coordinate ratio is σ(z).
These identities give Λ(χ(t,z)) = (t,Ψ(σ(z))) throughout the positive-radius
domain. For the derivative statement the required smoothness of σ and Ψ
is only at the selected points. Pulling their inverse-germ identity back
by the second projection near (r,u), with r > 0, gives an inverse germ
on the full product of radius and angular model. Its derivative is an
actual left inverse and proves injectivity for the derivative of χ.

The original linear mixed-stress pencil has the same kernel at χ(r,u)
and ξ(u). Every original homogeneous quadratic reading acquires the
factor r²/G(ξ(u)). Using the specified square-root readout at negative
radii instead would return |r|. At zero the first affine coordinate is
zero. These facts explain the positive-radius hypothesis. The result
keeps the supplied material, Gram, coordinates and pencil fixed and
requires no analyticity of an angular slice. Sampling density, intrinsic
measure comparison and independence of physical labels remain separate.

## Independent verification

The recursive graph verifies 65 project-source SHA-256 hashes and Git blob IDs,
including the target, and 64 prerequisite object hashes. The AH14 chart
object came from the independent UnitImmersion compilation. The new project
prefix excluded the target object. Lean 4.35.0 compiled the exact source
`d69dee8710491385e580f6397d562b91fbc81f39d4c6a7db123abb45cd608b27` and ran a separate full-signature
and axiom query in 6.312 seconds. Both exit codes are zero.
The source log is empty, and the declaration depends exactly on
`Classical.choice`, `Quot.sound` and `propext`. Five original artifacts
are archived in `Logs/independent/`. The kernel output has SHA-256
`a4fefaf2dd23f986694eaec878183f15965aaf5030910068ef5b3ce1b8c13416` and the independent receipt has SHA-256
`efe3e1fc80e5e46a7db07ae7d657e3f797a0fe584ca8a390ec2f5bc6866fcb87`.


## Aggregate verification

The explicit Lake build completed 2,938 jobs in 9.988 seconds,
and the default build completed 2,608 jobs in 1.933 seconds.
The standalone strict query completed in 2.589 seconds and its raw
output has SHA-256 `ce5176c2500d810553c37c028ae8bcd23beb16dda9646d778ed1266fc28de22a`. All three commands returned exit code 0.
Every one of the 1 requested names appears once with the three standard
axioms in the standalone query. All 72 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.
