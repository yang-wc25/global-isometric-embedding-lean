# Independent review of the physical spectrum and interior center

## The physical columns and their spectrum

`weightedPhysicalPair H X a c` uses the two columns obtained from the same position table X by the real coefficient vectors a,c. The hypothesis on F requires H to interpolate F on these two columns. Symmetry of H identifies its entrywise imaginary part with the Hermitian weight, and positive semidefiniteness permits its square root. The Gram matrix of the weighted pair is the real plane's Hermitian block. Its upper right imaginary part is the alternating reading, and its determinant is the plane discriminant.

At any fixed t, `weightedPhysicalPair_signed_ratio` uses c=c₀+t c₁ for both the position and covector columns. It identifies the quotient of the two explicit roots with the plane ratio. Positive definiteness of this same two-column block then gives strict opposite signs and spectral membership for both roots of the actual weighted operator. The dimensions of the ambient position space and the physical column table remain arbitrary finite types.

For the derivative, `weightedPhysicalPair_ratio_germ` takes the graph and weight conditions on a neighborhood of the evaluation point, with the same X,F,a,c₀,c₁ and a Hessian H(s) that may vary with s. Equality of the two scalar functions on that neighborhood yields equality of their Lean `deriv` values at t. Within the positive plane window the established derivative floor therefore applies to the physical ratio. The proof needs no separate smoothness of H(s). Exhibiting such a local interpolating family for a physical patch remains an input.

The earlier compiled example H=iI and X with rows (1,i) and (0,1) gives the Hermitian Gram matrix with rows (1,i) and (−i,2). Its cross reading and determinant are both 1. Substitution in the signed quadratic yields roots 2(1+√2) and 2(1−√2), with positive quotient 3+2√2. This last scalar substitution is a hand calculation using the compiled example. [Concrete physical calculations](logs/attempts/20261205T170352.520184Z-ContinuationChecks.log)

## Interior center and inverse estimate

For a real function f on [l,r], assume f(l)<α<f(r) and 0<μ≤f′(s) for every s in the closed interval. In Lean a nonzero `deriv` guarantees differentiability at that point. Continuity therefore holds on [l,r], including at both endpoints. The intermediate value theorem supplies t in (l,r) with f(t)=α. The mean value inequality gives μ|s−t|≤|f(s)−α| on the entire closed interval. In particular, equality f(s)=α forces s=t, including at either endpoint.

`planeSpectralRatio_quadratic_center` uses the bracket theorem once and keeps the same l,r,q and positive margin η, with α=q+√2. It applies the preceding estimate with μ=1/√d(0), where d(0) is the plane discriminant at c₀. Positivity of this discriminant follows from the supplied two positive diagonal readings, vanishing real cross reading, and the affine imaginary reading at t=0. The conclusion records the chosen interior point, uniqueness on [l,r], and the error estimate there. The same closed interval retains linear independence of the two vectors, vanishing of both restricted alternating forms, positive definiteness of the Hermitian block, the imaginary entry reading and the strict derivative floor.

The scope here is the two mathematical interfaces `PhysicalPairSpectrum` and `SpectralCenter`. The general center result pertains to the function in its hypotheses. Quantitative stability for perturbed physical tables, and a construction of those tables from the manuscript's right contractions, require additional results.

## Kernel audit

| Source | Definitions | Theorems | Strict compile |
| --- | ---: | ---: | --- |
| PhysicalPairSpectrum | 1 | 3 | [Exit 0, 2.677 seconds](logs/attempts/20261205T170311.780379Z-PhysicalPairSpectrum.log) |
| SpectralCenter | 0 | 2 | [Exit 0, 2.806 seconds](logs/attempts/20261205T170302.888052Z-SpectralCenter.log) |

The independent strict compilation of `SpectralConsumersChecks.lean` started at 17:26:54.623689 UTC on December 5, 2026 and exited 0 in 2.072 seconds. The six printed signatures and six axiom reports each contain exactly the six public names in the two source files. Each declaration depends on exactly `propext`, `Classical.choice` and `Quot.sound`. A scan of the three Lean sources found zero occurrences of `sorry`, `admit`, `sorryAx`, explicit `axiom` declarations or `unsafe`. [All six signatures and axiom reports](logs/attempts/20261205T171642.482676Z-SpectralConsumersChecks.log)

The independent check source had SHA-256 `b6c122b51184c9391e0dfcdccee1a35a7988200acaf1def94cce811ca7a55a2d` at the start and end of this compilation. The log has SHA-256 `e0541c4c7baed78074b443666b1e1df120dea215ac47076a44ecbe8ce1283b12`.
