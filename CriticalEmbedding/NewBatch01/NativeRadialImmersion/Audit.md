# A smaller angular ball for the selected native radial family

The theorem takes the same family ψ, readout Ψ, marked material and reference angular chart chosen by its caller. AH29 supplies these data and a positive radius δ, with its original scalar and measure estimates still attached to that choice. AH26 restricts the selected maps to open material, angular and ambient sets U₁, W₁ and X₁. The ambient analytic hypothesis is needed only at the original reference point. The returned readout is analytic on X₁, and ψ maps U₁ × W₁ into X₁.

Inside W₁ choose a closed ball of radius s > 0 about the reference angle. The proof takes ρ = min(δ,s)/2 and δ₁ = min(δ,ρ) = ρ. A point at distance 2ρ belongs to the original closed ball K and to W₁, while its distance exceeds δ₁. It witnesses both strict inclusions for the smaller compact ball K₁. Existence of this point uses the nontriviality of the real angular space. A zero-dimensional angular space could have no such proper inclusion.

The forward map and the ambient readout use the prescribed tangent cometric of the actual material. On positive radii and U₁ × W₁, both are jointly smooth at the matched points and the composition recovers the radius and angle as a joint germ. AH23 supplies the smooth coordinate coefficients of this particular cometric. AH31 supplies these joint germs for the same family and readout. Restricting an angular sublevel from K to K₁ is monotone for every measure, material, quadratic and threshold. To combine the new regularity with an old bound throughout a compact material set T, the caller needs T ⊆ U₁. No two-sided measure comparison or probability law occurs in this result.

## Independent verification

The single public header of 2,709 bytes and its variable context match the preimplementation DAG. The author’s first attempt failed because the opened bundle namespace conflicted with the local name π. The second attempt exposed an implicit existential radius inference in the conclusion. The final source supplies the actual radius ρ and names the required metric namespace precisely.

The checked source SHA-256 is `cca27a511ee8ed5162ee5c126b5de2277ed1e1c4146680ee52643a34ed640581`. The independent graph verified 107 project and pinned-package sources with 106 preexisting prerequisite objects. Its direct project objects were from prior independent checks of AH26, AH31 and the repaired AH23 chain. All were linked into the fresh output directory, which started without the target object. Lean 4.35.0 compiled the exact source in 9.224 seconds with warnings promoted to errors, and its source log was empty. The native query completed in 2.337 seconds, printed the full type, and reported only `Classical.choice`, `Quot.sound` and `propext`. Both commands exited 0.

The five original artifacts are in `Logs/independent/`. The receipt SHA-256 is `a1d86a02233edb7f26bd450bd313b510d6db55b18842fa8ebff7e4a50b18ad20`, the query-output SHA-256 is `bb8a3bb1cd36adf27553d99e53547132dc5da3ed7d6a6e8a38e7cc93fed9b1b4`, and the independently produced object SHA-256 is `3a28d168f055d58a67db6aa7667979d75b47f265c787f5a2e90bed32c6795d3d`.



## Aggregate verification

The explicit Lake build completed 3,180 jobs in 17.611 seconds,
and the default build completed 2,608 jobs in 4.827 seconds.
The standalone strict query completed in 3.089 seconds and its raw
output has SHA-256 `e48de72cbcf5d9634513f80c3a051c567ea9cc029c900c63e854c2865ad5b2dc`. All three commands returned exit code 0.
Every one of the 1 requested names appears once with the three standard
axioms in the standalone query. All 81 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.
