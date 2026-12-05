# Review of the reference-preserving implicit family

The mathematical assumptions, the construction from the two reference germs,
and the differential-level counterexamples are detailed in
[InterfaceReview.md](InterfaceReview.md). That document records the static
review before the independent compilation. Both final public signatures
agree with its mathematical contract.

* `exists_reference_preserving_submersion_family` differentiates the two
  reference germs, proves the paired vertical derivative is bijective using
  the given finite dimensions, and selects one implicit family ψ. A single
  choice of three open neighborhoods controls the original equation, its
  fixed readout, the original domain, and uniqueness for each specified
  readout. The reference slice agrees locally with σ₀ at every point of the
  resulting angular neighborhood and is analytic there.
* `exists_reference_preserving_quadratic_family` takes that same ψ and
  intersects its angular neighborhood with the supplied open set where all
  nonzero original homogeneous quadratics have nonzero reference germs.
  Equality of reference germs on the open neighborhood transfers this
  certificate. The same material and ambient domain, equation, and readout
  remain available.

The map R and its surjective derivative are required inputs. Their
identification with the physical Schur equation is a separate obligation.
The material space is complete and may be infinite-dimensional. The other
three model spaces are finite-dimensional; the derivative argument permits
zero-dimensional factors. No claim about angular analyticity in a perturbed
material slice is derived.

## Independent verification

A fresh project prefix contained only the original prerequisite
`SignedPencils.P04.SmoothImplicitPatch` and the objects produced during this
run. The prerequisite source bytes, Git blob
`42fd25dbab1d5256eb4ace5631d6d6dde971b628`, author compilation log, and
object SHA-256 `296d0b5ef1f2ae8c1506de62d1b55195394b0141d1cf3faa3356f85ac88ad9ae`
were independently rechecked. Exact source hashes for Chart and Quadratic
are `4377ef33541b57df041638358b2358fccdb0bfc57fc34ff88aae18fb65b689bb` and
`81ad394f455fba48c7b91bfabe93a4097b463df067b9cdeee733f16a201cb60e`, respectively.

Lean 4.35.0 recompiled both sources separately and ran a third command with
the two complete signature and axiom queries in 8.279 seconds. All
three exit codes are zero and both source logs are empty. Each declaration
depends exactly on `Classical.choice`, `Quot.sound` and `propext`.
Five raw artifacts are archived in `Logs/independent`. The kernel output
SHA-256 is `39e31c9c641bb161bef2f2507a14f9fc82ae1aa3001cbe44a809e9be546a07cb` and the independent receipt SHA-256 is
`cc0a9cc8364ba903104797184dc873f302d9b34c2db6647c778ac64c3a4f478e`. The author's first Chart attempt passed explicit arguments to a finrank
identity whose parameters are implicit and used invalid field notation on
two neighborhood memberships. The corrected source and its original
derivative identities were checked above.



## Aggregate verification

The explicit Lake build completed 2,496 jobs in 13.564 seconds,
and the default build completed 2,608 jobs in 1.654 seconds.
The standalone strict query completed in 2.778 seconds and its raw
output has SHA-256 `39e31c9c641bb161bef2f2507a14f9fc82ae1aa3001cbe44a809e9be546a07cb`. All three commands returned exit code 0.
Every one of the 2 requested names appears once with the three standard
axioms in the standalone query. All 10 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.
