# Using the open bound on the already elected native family

AH38 fixes the ordinary mark and `H, Ψ, z₀` before it accepts the prescribed metric and material map. For those metric data it fixes `U, W, X, ψ, δ`, hence `K = closedBall z₀ δ`, the physical cotangent lift `ξ` and the unit lift `ν`. Its public result includes the reference slice, the uniqueness readout for the moving physical corank-two stratum, the unit and moving-kernel identities, and the unit quadratic estimate for every compact material subset of `U`. AH40's native consumer copies these witnesses and this estimate, then adds the bounded-direction estimate on the same compact subset. A later open estimate must keep this entire compact branch, since its subsets can extend beyond the smaller open neighborhood.

## When the AH38 witnesses have already been chosen

The public result gives `AnalyticAt ℝ Ψ θ`. The input of AH41 instead asks for angular analyticity of the forward slice `z ↦ ψ(p₀,z)` and a nonzero physical quadratic germ at **every** point of `K`. Neither field is exported for the arbitrary returned AH38 witnesses. The equality `ψ(p₀,z) = (H z).val` on `W` does not on its own give these two facts. Calling the new reference consumer a second time would also choose an AH19 family afresh. The local uniqueness each family has on its own chart does not identify the two families or their closed angular guards. The new consumer is an anonymous example showing a composition of three named inputs; it has no public name to invoke.

The desired numerical consequence nevertheless follows from the public AH38 compact branch itself. Fix its witnesses and one `μ`, and retain the old compact branch unchanged. In `U ∩ ball p₀ (1/(k+1))` test the constant triple `(k+1,1/(k+1),k+1)` on the original `ν,K,μ`. Failure at every index gives failing materials converging to `p₀`; their range with `p₀` is a compact subset of `U`. Apply the existing compact bound once to that set. For large `k`, its coefficient is at most `k+1`, its cutoff exceeds `1/(k+1)`, and its positive denominator is at most `k+1`. For `0<t<1/(k+1)≤1` these comparisons contradict failure. This is the argument already implemented locally inside AH41. It establishes the mathematical implication from the AH38 outputs without extracting analytic facts from its existential. It is not a named generic export. Where the particular material application already has a compact neighborhood `T⊆U` with `p₀∈interior T`, simply take the bound for `T` and restrict it to its interior. AH38 does not assume a compact neighborhood of this kind in general.

## Direct use of the named AH41 theorem during the single family construction

Inside AH38 there is an exact earlier point at which all the AH41 data are accessible. Lines 195–199 of `NativeOrdinaryFamily/Reference.lean` call AH29 once. The two discarded fields immediately after `href` are, in order, `AnalyticOnNhd ℝ (fun z => ψ (p₀,z)) W` and nonvanishing of each original physical quadratic germ on `W`. Retain those two fields from that same call and restrict them via `K⊆W`. This uses no second AH19 or AH29 choice.

Use the actual `G` built from the given `g,x` at `i=x p₀`. On `P′=P∩x⁻¹(trivializationAt … i).baseSet`, AH23 supplies positivity and smooth coefficients with the literal linear coordinate map `(e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap`. AH25 lines 88–97 and AH29 lines 106–116 show the actual restriction to `P′` and composition with the first projection. AH38 already supplies `U⊆O∩P′`, smoothness of `ψ` on `U×W`, `p₀∈U`, and the compact closed guard. Use these for AH41 on `U×W` with `C=B p₀`, the original `e,G,ψ,K`, and now a fixed Haar measure. Intersect its returned open set with the final AH38 `U` to retain all material identities. The estimate uses the literal same `ν`. The moving physical kernel equality and nullity two still come from AH38/AH33 for `B p`; the fixed central row argument `B p₀` of AH41 does not give that moving identity. The original compact estimates survive, and AH40 can act on the additional open unit estimate with the same `Vμ,K,ν,μ,C₀,ε,N`. These are source-level connections, with no suggestion to edit the published AH38 proof.

## What remains for the physical application

- **#6:** Supply the actual full held-and-residual pencil, center rank and normal surjectivity, the elected ordinary mark in the common angular window with its physical frame, and the actual mixed-determinant quadratic with a uniform positive witness and norm budget. The pointwise witness hypothesis in AH40 does not construct that quadratic or its bounds.
- **#7:** Supply the same prescribed/comparison data and coordinates and show that all tested installed/comparison records enter the specific returned material neighborhood with one common choice of scale or radius. A reference reserve inside that neighborhood and an actual drift estimate suffice. A fixed comparison radius alone does not force every comparison to converge to the original material.
- **#8/B07:** Identify the actual sampling laws against the angular measure on this guard, pay the density and normalization factors and physical event thresholds, and perform the two-label selection. The angular Haar estimate cannot supply these probability inputs by itself.

No extra theorem, chart selection, formal declaration or native gate is proposed. This check is independent of the queued native validation. It establishes no new build or main-theorem result.

## Fixed source identities

Paths are relative to `CriticalEmbedding/NewBatch01/`. AH40, AH41 and the additional RC example here refer to the named frozen candidate inputs.

| Source | Git blob |
|---|---|
| `NativeOrdinaryFamily/Reference.lean` (AH38, lines 85–128 and 193–231) | `5635bce51cd6b391aaaef33f7e504af9e0831922` |
| `NativeRadialSublevel/Reference.lean` (AH29) | `b51462fcc9d3a1578d0265def4c096f47bead41e` |
| `NativeSublevel/Reference.lean` (AH25) | `8e1594bb946697214b101f8e84b6efb9147afeea` |
| `NativeGram/Tangent.lean` (AH23) | `39274e859c1edf45e00ec107ca2e670d8d8e547d` |
| `MovingGram/Family.lean` (AH33) | `8717b88188ea7e229ed2067fed0105ba8677ab53` |
| `BroadQuadratic/NativeConsumer.lean` (AH40) | `878da58518728c104da59353ad6464bc99fc2c4c` |
| `OpenFamilySublevel/Gram.lean` (AH41, lines 66–110) | `720c92dbdd851b87e82133bd60f07c5c4ef7d14b` |
| `OpenFamilySublevel/ReferenceConsumer.lean` (RC candidate) | `13369d1756cb87ecb47b072999d15916028fb7c3` |
