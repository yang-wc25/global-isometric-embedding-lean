# Joint smoothness of the radial chart and its ambient readout

`mixedStress_gram_family_radial_immersion_at` uses the prescribed Gram
normalization of the angular chart to define χ(p,r,z) = r • ν(p,z).
Its readout takes an ambient covector ζ to the pair consisting of
√G(p)(ζ) and Ψ(π(ζ)). At a point with r > 0 and (p,z) in the given open
set O, the four conclusions give the joint smooth germ of χ, the joint
ambient smooth germ of the readout Λ at (p,χ(p,r,z)), the joint
left-inverse identity near (p,r,z), and its value at that point.

The angular Gram theorem gives joint smoothness of ν. For the radial
coordinate of the inverse the proof holds only z fixed and composes the
coefficient regularity on O with the map p′ ↦ (p′,z). This produces
smoothness of the coefficient functional as p′ varies near p. Evaluation
on the coordinate products of an arbitrary varying ambient ζ proves
joint smoothness of G(p′)(ζ), including directions transverse to the
image. The fixed-material radial identity gives the strictly positive
value r² at the evaluation point, so taking its square root is smooth
there. The angular inverse Ψ(π(ζ)) is independent of p. Its ambient
smooth germ from the fixed-material theorem pulls back directly along
the projection (p′,ζ) ↦ ζ.

The pointwise inverse identity holds on the open joint set where r > 0
and (p,z) belongs to O. This yields the germ as material, radius and
angle vary together. The theorem assumes open O and X, smoothness of
the raw angular map and inverse readout there, the displayed joint
coefficient regularity, positivity, and the left-inverse equation.
It requires no dimension or completeness instance for the material
or angular model. At an admissible mark the differential of the angular slice
maps into the finite-dimensional affine model and has the differential
of Ψ as a left inverse. The
result supplies geometry for a later uniform-area comparison.
Its four conclusions give no material measure or physical sampling law.

## Independent verification

The verifier matched 85 project and pinned-package sources and 84
prerequisite objects, including the Gram-family and fixed-material radial
immersion theorems. Lean 4.35.0 strictly compiled the exact source
`4be643d02ee0f9d74a5926cdb39171ff87228d5b1c4ee29a36391f36e0c9246f`
in a fresh output directory and queried the sole public declaration.
Both commands exited 0 in 5.638 seconds. The deep-term query displays
the full type and all four conclusions. The only axioms are
`Classical.choice`, `Quot.sound` and `propext`. The public theorem
header agrees character for character with the preimplementation graph.
The new object has SHA-256
`ff6761911890418ba97a929aa56b9f4590cd00134b08b173cc17335d8359ba48`,
matching author attempt 02. The first author's elaboration diagnostics
for composing the coordinate maps are preserved in the production logs.
Five original verification files are in `Logs/independent/`. The raw
query has SHA-256 `56c1c261105f7defb5454019ad1130ed161f33d39a67e3782e1f86d4aa61dafd`
and the receipt has SHA-256
`b8c22556fa744ffcf2f4544ac452c3dbab07ff9760bf9af9186c9cc34373d34c`.



## Aggregate verification

The explicit Lake build completed 2,940 jobs in 9.268 seconds,
and the default build completed 2,608 jobs in 1.686 seconds.
The standalone strict query completed in 2.599 seconds and its raw
output has SHA-256 `56c1c261105f7defb5454019ad1130ed161f33d39a67e3782e1f86d4aa61dafd`. All three commands returned exit code 0.
Every one of the 1 requested names appears once with the three standard
axioms in the standalone query. All 74 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.
