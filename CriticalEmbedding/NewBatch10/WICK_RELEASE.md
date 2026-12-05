# T9 Wick coordinates for Hermite polynomials

Round 3 verified five public declarations about one complex-linear equivalence on `MvPolynomial ι ℂ` for every finite coordinate type `ι`. The map converts formal multiplication by a coordinate into the physical Hermite creation operator, commutes with partial differentiation, and preserves every total-degree cutoff in both directions. Each native axiom query returned exactly `[propext, Classical.choice, Quot.sound]`. T8 was published at `76c54a399448c57ae01f35382b5da9eb8a97722d`, adding eight to the previous 75 checked items and giving 83. Publishing this separate Wick package adds five, giving 88. [Issue registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7443636223) · [Round 3 receipt](verification/wick-2026-12-05/round-3/receipt.json)

## The five verified declarations

All names belong to `CriticalEmbedding.NewBatch10`. Write `W` for `hermiteWickEquiv`, and let `H a` denote Correction's normalized tensor Hermite mode. The operator equations below hold on the whole polynomial module. [Native signatures and axiom reports](verification/wick-2026-12-05/round-3/HermiteWickChecks-strict.log)

| Declaration | Conclusion |
| --- | --- |
| `hermiteWickEquiv` | Constructs `MvPolynomial ι ℂ ≃ₗ[ℂ] MvPolynomial ι ℂ`. |
| `hermiteWickEquiv_monomial` | For every `a : ι →₀ ℕ`, sends the coefficient-one monomial to `(∏ j, hermiteFactorialNormalizer (a j)) • H a`, with normalizer `√((a j)!)`. |
| `hermiteWickEquiv_mem_restrictTotalDegree_iff` | For every `D` and `P`, `W P` belongs to `restrictTotalDegree ι ℂ D` exactly when `P` does. |
| `hermiteWickEquiv_X_mul` | For each coordinate `i`, `W (X i * P) = polynomialCreation i (W P)`. The physical creation operator is `X i * Q - pderiv i Q`. |
| `pderiv_hermiteWickEquiv` | For the same `W`, `pderiv i (W P) = W (pderiv i P)`. |

The checks module also compiles examples fixing the constant vacuum for `ι = Fin 0`, fixing `X i` and sending `X i * X i` to `X i * X i - 1`, and preserving the same degree cutoff under `W.symm`. The square example shows how a lower-degree term enters while the cumulative cutoff survives. These examples do not add public declarations to the count. [Compiled examples](HermiteWickChecks.lean)

## Build and source record

All five commands below exited 0 on 2026-12-05. Times are UTC. The three strict elaborations used `lake env lean -j 1 -DwarningAsError=true -o …`. The runner acquired the shared build lock at 19:43:40.430960 and marked the round verified at 19:44:06.567910. [Receipt with exact commands](verification/wick-2026-12-05/round-3/receipt.json)

| Command or target | Start | Finish | Seconds | Exit |
| --- | --- | --- | ---: | ---: |
| `lake build CriticalEmbedding.Correction.Phase1.HermiteTensorOperators` (2,177 jobs) | 19:43:40.431616 | 19:43:44.787737 | 4.356121 | 0 |
| Strict Lean on `HermiteWickCoordinates.lean` | 19:43:44.788501 | 19:43:49.351483 | 4.562982 | 0 |
| Strict Lean on `HermiteWickOperators.lean` | 19:43:49.352423 | 19:43:52.831874 | 3.479451 | 0 |
| Strict Lean on `HermiteWickChecks.lean` | 19:43:52.832689 | 19:43:56.731248 | 3.898559 | 0 |
| `lake build CriticalEmbedding.NewBatch10.HermiteWickChecks CriticalEmbedding` (2,639 jobs) | 19:43:56.732061 | 19:44:06.566881 | 9.834820 | 0 |

All 14 checked inputs retained their hashes across the run. They comprise eleven Lean sources, including the three below, and the Lake configuration, manifest and toolchain file. The eleven previously published inputs were matched to Git blobs at `f4314ecd4a9bc2d461dcf3fb2d6040f71d27ec9a`. The round 3 receipt also records the verification runner's hash separately. [Input audit](HermiteWickAudit.md) · [Prerequisite build output](verification/wick-2026-12-05/round-3/published-dependencies.log) · [Final Lake output](verification/wick-2026-12-05/round-3/lake-build.log)

| Archived source | Git blob |
| --- | --- |
| [HermiteWickCoordinates.lean](verification/wick-2026-12-05/round-3/HermiteWickCoordinates.lean.txt) | `c6638d57393b1ad0ee68c3eb9aea1e061c5a7b2e` |
| [HermiteWickOperators.lean](verification/wick-2026-12-05/round-3/HermiteWickOperators.lean.txt) | `7e9dcecbc7fdcb2865fce747b85a2fe045c0ac98` |
| [HermiteWickChecks.lean](verification/wick-2026-12-05/round-3/HermiteWickChecks.lean.txt) | `fc5f20ee61c74af59b6defddc6a022cc884e7bbe` |

Round 1 passed Coordinates, then Operators exited 1 with an underconstrained finitely supported exponent, two timeouts and two deprecated conditional rewrites. The recovery output included `sorryAx`. Round 2 fixed those issues and printed the standard three axioms for both operator declarations. The Operators command still exited 1 because the requested local reducibility attribute was invalid for the imported equivalence. The runner therefore stopped before Checks and the final Lake build. Round 3 removed that single attribute line from the round 2 source and completed all five commands. [Round 1 diagnostics](verification/wick-2026-12-05/round-1/HermiteWickOperators-strict.log) · [Round 2 diagnostics](verification/wick-2026-12-05/round-2/HermiteWickOperators-strict.log) · [Round 2 receipt](verification/wick-2026-12-05/round-2/receipt.json)

## Handoff to original Correction group #8

Q01.04f retains the construction and unitarity of the change of occupation basis. For the convention `Z = U Λ U*`, the intended map from diagonal to original coordinates is `Γ(U) = W σ(U) W⁻¹`, with formal substitution `σ(U)(zⱼ) = ∑ₖ conj(Uₖⱼ) zₖ`. The existing normal-ordered curl uses `∑ᵢⱼ Zᵢⱼ Cⱼ Aᵢ`, so its single-excitation matrix is the transpose of `Z`. The two Wick identities give the polynomial input for this direction. The construction of `Γ(U)`, its inner-product estimates and the rotated physical inverse remain with group #8. [Registered handoff](HermiteWickCoordinatesPlan.md) · [Original curl formula](../Correction/Phase1/PolynomialCurl.lean)

The Wick equivalence has no Gaussian mass parameter. The existing physical inverse assumes `0 < m`. For a concrete boundary case, take one coordinate, rows `r = 1` and `s = i` (the imaginary unit), and constant forcing `P = 1` in degree zero. Then the sole curl-matrix entry is 4 and the vacuum eigenvalue sum is 4. At `m = 0` each Gaussian row has the common factor `√(2m) = 0`, so the curl sends every polynomial to zero and cannot return this forcing. This follows directly from the existing row definitions and explains the mass hypothesis independently of the five Wick declarations. The unconditional embedding theorem remains open. [Gaussian row definitions](../Correction/Phase1/GaussianPolynomialRows.lean) · [Existing diagonal physical inverse](../Correction/Phase1/HermiteFiniteCurlInverse.lean)
