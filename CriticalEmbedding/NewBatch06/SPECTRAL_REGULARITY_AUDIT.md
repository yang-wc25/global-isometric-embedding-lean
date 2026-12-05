# Independent review of spectral regularity and signed derivative bounds

## Regularity of the two physical spectral branches

Let X,F be two-column matrices depending Cⁿ on real parameters at a marked point. Each entry of T=(XᴴF−FᴴX)/(2i) is a finite sum of products of entries and their conjugates. Conjugation is real-linear, so the imaginary cross entry a and the real part d of the two-by-two determinant are both Cⁿ. The positive base determinant ensures that a²+d lies inside the smooth domain of the real square root. Thus the two branches 2(a±√(a²+d)) have the stated regularity, and the earlier scalar ratio theorem applies.

Near the mark, the symmetric graph equation HX=F and positive semidefinite imaginary weight give the Gram identity for the actual weighted columns Z=(Im H)¹ᐟ²X. Their measured cross entry and determinant coincide on that neighborhood with a,d. Substitution transfers the three scalar regularity results to the actual functions defined using Z, at every stated regularity order including real analyticity. H and its matrix square root need no additional regularity. For example, if H=iI, X(s)=diag(1,s) and F(s)=iX(s), then a=0,d=s² and the two branch functions are ±2|s|. This arithmetic example shows the loss of differentiability at the degenerate point if the positive determinant hypothesis is dropped.

## The actual partial derivative in the real coordinate

For f on P×ℝ, the differentiated map at (p,t) is the slice s↦f(p,s). Joint C¹ regularity at (p₀,t₀) gives continuity there of the partial derivative evaluated on the real unit argument. If that derivative is positive at the base point, it stays strictly greater than half its base value in a joint neighborhood of (p₀,t₀).

For a compact set K of times, a joint C¹ germ at each (p₀,t) and a strict lower bound μ along the entire central slice suffice. The open-neighborhood argument covers {p₀}×K, then compactness yields one neighborhood of p₀ that works for every t in K. This statement allows an arbitrary real μ and measures the signed derivative in its given orientation. The parameter space may be infinite-dimensional. Uniformity over all times would require additional hypotheses for a noncompact K. For f(p,t)=t−pt²/2 the derivative is 1 at p=0 for every t, while for each p≠0 it becomes negative somewhere on the whole real line.

## Production compilation

| Source | Public theorems | Strict receipt |
| --- | ---: | --- |
| PhysicalSpectralSmooth | 1 | [Exit 0, 2.927 seconds](logs/attempts/20261205T190815.531304Z-PhysicalSpectralSmooth.log) |
| PartialDerivativeFloor | 2 | [Exit 0, 2.075 seconds](logs/attempts/20261205T190221.267338Z-PartialDerivativeFloor.log) |

## Independent kernel audit

| Source | SHA-256 before and after verification |
| --- | --- |
| PhysicalSpectralSmooth | `4962d05b51acb9896ffdece39597e448dc943bc7dca87230cd0227f20aa9f336` |
| PartialDerivativeFloor | `5ff84fd92e4abf66425d3f15819f82ae9d0a0140c3b6b15d48a3548aeae0908f` |
| SpectralRegularityChecks | `8c7c26c32f96cc67fa7a3f8c9446a91fecf7466351bab78e4a95dae926522064` |

The current file hashes agree with both the initial and final hashes in the verification record. All four commands exited 0. The version check took 0.066 seconds, the explicit Lake build 10.716 seconds, the default Lake build 2.397 seconds and the fresh strict compile 2.587 seconds. The strict run began at 19:20:19.415285 UTC on December 5, 2026. The verification record has SHA-256 `75abb10bcef6238c0bd54d4adfebab0024a2566f6ad8d5a8cf68965027e7e0b5`. [Four-command verification record](logs/20261205T191129.495260Z-spectral-regularity-prepublication/result.json)

The public theorem names in the two production modules match all three printed signatures and all three individual axiom reports, exactly once in each output list. Each depends on exactly `propext`, `Classical.choice` and `Quot.sound`. A source scan found zero uses of `sorry`, `admit`, `sorryAx`, explicit `axiom` declarations or `unsafe` in Lean code. The raw strict log has SHA-256 `12000d89533875d639b4496fb5e863b7ec63b85795e16dda388f3ed9062f48d7`. [Three signatures and their axiom reports](logs/20261205T191129.495260Z-spectral-regularity-prepublication/strict-axioms.log)
