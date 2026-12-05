# A common smooth readout for the chosen family

`exists_smooth_family_readout_restriction` fixes σ and Ψ. The joint
family is smooth on an open product U × W and obeys Ψ(σ(p,z)) = z
there. Analyticity of Ψ at the marked image point gives an open X′
inside X where Ψ is analytic at each point. Continuity of σ at the
marked pair gives smaller open neighborhoods U′ and W′ mapping into
that same X′. In each resulting angular slice, the readout equation
holds as a germ because W′ is open. Differentiating it proves that
the ambient derivative of Ψ left-inverts the actual slice derivative
and that the slice derivative is injective.

The proof constructs neighborhoods of the given point. Previously
chosen compact guards need not lie in the smaller W′. No new family,
equation, material variable, or readout is chosen. The typeclass
`CompleteSpace Z` applies to the target of the analytic readout.

## Independent verification

The recorded source graph contains 1 project and
pinned-package source files and 0 associated
prerequisite objects, in addition to the Lean toolchain and mathlib.
The fresh output prefix excluded the target object. Lean 4.35.0 compiled
the exact source `62e3cc38f5e4149a6fcd11544e547c673e43f7b562bf2d66f117cabc5ba19c79` and ran its full-signature
and axiom query in 4.548 seconds. Both commands returned exit
code 0, with an empty source log. The declaration depends exactly on
`Classical.choice`, `Quot.sound` and `propext`. Five original files
are archived in `Logs/independent/`. The kernel log has SHA-256
`c578f0f6a92d9d532cf0197f20ad987269dd8766f04bd603f2680cb66045ae9c` and the independent receipt has SHA-256
`4dae4c91276f2b73b6f18422abf08abc149be5b59cc87a3d588c3f654a6a3d3d`.


## Aggregate verification

The explicit Lake build completed 2,083 jobs in 8.170 seconds,
and the default build completed 2,608 jobs in 2.090 seconds.
The standalone strict query completed in 2.809 seconds and its raw
output has SHA-256 `c578f0f6a92d9d532cf0197f20ad987269dd8766f04bd603f2680cb66045ae9c`. All three commands returned exit code 0.
Every one of the 1 requested names appears once with the three standard
axioms in the standalone query. All 8 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.
