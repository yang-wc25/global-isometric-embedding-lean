# Uniform radial estimates on a compact material family

`mixedStress_gram_family_radial_model_and_image_sublevel_bound` starts
with a smooth family σ, the smooth coefficient functional of the varying
Gram form in the specified coordinates, and positivity on O. The compact
product T × K lies in the interior of O. The Gram normalization theorem
applied once gives joint smoothness of the unit covector ν and preserves
the kernel of the original mixed-stress pencil on T × K.

For compact I contained in the positive radii, set J = I × K. Compactness
gives a positive lower bound m for r² on I before either measure is
chosen. The proof considers the single joint map (p,r,z) ↦ r • ν(p,z).
Its smooth germ at each point of T × J makes it locally Lipschitz there.
One application of compactness yields a common Lipschitz constant L for
that joint map. Fixing p in the product metric keeps the same L for every
slice χ(p) on J. Neither a left inverse nor injectivity of the slices is
a premise.

For any angular Haar measure μ, the input angular estimate must already
hold for every p in T and every original quadratic of homogeneous
coefficient norm one. Fixing an arbitrary Haar measure η on the full
model selects its factor against Lebesgue measure times μ. The equality
Q(r • ν) = r² Q(ν) puts the model sublevel inside I times the angular
sublevel at t/m. The model constant includes the radial volume and
remains strictly positive when that volume vanishes.

For the ambient closed test Eₜ = {ζ | |Q(ζ)| ≤ t}, intersecting with the
actual image χ(p)(J) gives the image of its preimage in J. This set
identity allows use of the published forward Hausdorff inequality HD1a.
The common factor is b = 1 + κ Lᵈ, where κ compares the source Hausdorff
measure with η and d is the full radial-angular dimension. Both constants
are chosen before p, Q and t. The exponent stays 1/A where A is the
positive integer in the input estimate, and the cutoff becomes mε. This
argument permits empty compact sets and a zero-dimensional angular
space. Inverse comparisons, weighted pushforwards and the physical
sampling law require separate data.

## Independent verification

The recursive graph checked 84 project and pinned package sources and 83
prerequisite objects. Lean 4.35.0 compiled the exact source
`f984a7ac60d47ac058fedcf109c9a348c983332dc3fe8afb51698cb52eb7e6a7`
in a fresh directory and queried the public declaration. Both commands
exited 0 in 6.771 seconds. The deep-term query contains the complete
type through the image bound. The only axioms are `Classical.choice`,
`Quot.sound` and `propext`. A direct comparison also gives
character-for-character equality with the preimplementation theorem header.
The fresh object has SHA-256
`5328025b34a344151318052e02c8c756735bf429e71bb79b13d5fed2b62dc2ac`,
matching author attempt 02. Attempt 01 records the missing Borel-space
instance import and derivative-composition elaboration diagnostic.
Five original evidence files are in `Logs/independent/`. The raw query
has SHA-256 `1d1978bdc93cfcb6c785a5568a7408c355df440815636bbe28dc0487db3c5124`
and the receipt has SHA-256
`ccb7d008b2da766b1385d64f32ec59f5e0b8a3bcafc069c19cb62dda9cc558b2`.



## Aggregate verification

The explicit Lake build completed 2,955 jobs in 17.811 seconds,
and the default build completed 2,608 jobs in 1.863 seconds.
The standalone strict query completed in 2.753 seconds and its raw
output has SHA-256 `6eb1d7ae1ea3bae8039085a0da6e30467b35455d97a26b9ce7ee6d55b77c637f`. All three commands returned exit code 0.
Every one of the 1 requested names appears once with the three standard
axioms in the standalone query. All 73 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.
