# Audit of the Gram-unit angular host

The two declarations use the same projective coordinates, originally given
positive definite Gram form, original mixed-stress pencil and original
quadratic. With `ξ w = e (1, σ w)` set
`ν w = (Real.sqrt (G (ξ w)))⁻¹ • ξ w`. Both public declarations preserve the
quadratic coefficient norm determined by the fixed homogeneous coordinates
whenever that norm is used.

* `mixedStress_gram_immersion_at` takes analyticity of σ at u and of Ψ at
  σ u, together with the germ identity Ψ ∘ σ = id. In the affine coordinates
  of e, the first component of ν w is the strictly positive radial scalar.
  Dividing the second component by the first therefore recovers σ w for
  every w. The ratio map is analytic at ν u and Ω, its composition with Ψ,
  is an ambient analytic left inverse there as a germ. Differentiating this
  germ gives a split derivative and injectivity. The Gram value is one,
  the original mixed-stress kernel is preserved, and the original quadratic
  reading is multiplied by the reciprocal of the original Gram reading.
  The model may have dimension zero. Global invertibility of Ω is unnecessary.
* `exists_gram_unit_immersed_mixed_stress_host` requires the actual surjective
  residual map, its dimension equation, corank r at the marked covector with
  r at least four, and surjectivity of the actual normal differential. It
  obtains the ordinary chart H, ambient readout Ψ, marked center, positive
  radius and finite jet menu in a single elimination of AH13b. The target is
  the actual kernel-dimension-two subtype. The code derives the unit immersion
  on this chart and applies the compact sublevel rescaling on its own closed
  ball. For each model Haar measure the original and normalized quadratic
  readings have the same power exponent. The normalized estimate adjusts
  the cutoff and coefficient by the Gram multiplier floor on the ball. The
  finite jet floor in this statement concerns the original affine reading.

The fiber and normal-surjectivity hypotheses and the sign, phase, speed
and Gaussian data in the original full physical construction keep their
separate obligations. This pair of statements neither chooses a material
family of hosts nor estimates the physical stratum probability laws.

## Independent source and kernel checks

Lean 4.35.0 compiled the two frozen sources into a fresh output prefix from
which both previous target objects had been excluded. Each command used one
thread and treated every warning as an error. The two source compilations
and the separate full-signature/axiom query all returned exit code 0. The
two source logs are empty. The exact axiom sets for both public declarations
contain `Classical.choice`, `Quot.sound` and `propext`. The raw two-name
query output has SHA-256 `022035072298ce23779e191cc2fde6fbd8d4490e55f357f4d11ed1c4bf68cac6`
and the receipt has SHA-256 `4ca6b302d55b63f338075de528cecd641f1997a4058a0e33ea35abc7f17441af`.
The measured interval for the independent source and kernel commands was
12.285 seconds. The aggregate validation is recorded below.

The archived source and query evidence is in `Logs/independent/`. The
two fresh source hashes and names agree with `Exports.json`, SHA-256
`fd3b70dbf6e22a4136795740fb6f7c85c5f14556947bad5bd69a258250af9bb6`.
The earlier author attempt for Gram failed on implicit elaboration of the
square-root composition. The final source spells out the inner function.
The initial mixed-stress compilation lacked the server companion for an
existing imported object. The author restored the verified imported object
set and the same mixed-stress source then compiled successfully.


## Aggregate validation

All three aggregate commands exited successfully. The explicit production
and check targets completed 2,943 jobs in 16.589 seconds. The default Lake
build completed 2,608 jobs in 2.207 seconds. A separate Lake environment
ran the two exact signature and axiom queries in 2.863 seconds with raw
output SHA-256 `5073506427b7b76ad285c7862da6034cda32fd5b31a1f0166e33a1e15b664c52`.
The two names appear once each with the same three standard axioms as in the
independent build. All 77 recorded source SHA-256 hashes and Git blob IDs
agreed before and after the three commands and in the independent readback.
The default build retains the recorded imported-module format warning.
