# T10 chain rule for multivariate polynomial substitution

**Round 2 verified the substitution chain rule.** Both strict Lean invocations and both Lake builds exited 0. The theorem's axiom report contains exactly `[propext, Classical.choice, Quot.sound]`, and the checks file elaborated its full type and three examples. Publishing this single theorem increases the count from 88 published items to 89, comprising 72 theorems and 17 definitions. The theorem count includes the four named checks from earlier packages. The three anonymous examples in this package contribute zero to that count. [Issue registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7444361655) · [Round 2 receipt](verification/substitution-derivative-2026-12-05/round-2/receipt.json)

## Public statement

In namespace `CriticalEmbedding.NewBatch10`, with `MvPolynomial` and `BigOperators` open, the verified source declares

```lean
theorem pderiv_bind₁ {R σ τ : Type*} [CommSemiring R] [Fintype σ]
    (f : σ → MvPolynomial τ R) (k : τ) (P : MvPolynomial σ R) :
    pderiv k (bind₁ f P) =
      ∑ j, pderiv k (f j) * bind₁ f (pderiv j P)
```

The derivative in target coordinate `k` sums the contributions from every source generator `j`. Both occurrences of `bind₁ f` use the same substitution. The coefficient system is any commutative semiring, `σ` is finite, and `τ` is arbitrary. The proof uses polynomial induction, the product rule and the partial derivatives of the generators. This supplies the symbolic chain rule to original Correction #8, which retains the unitary substitution, its transport through Wick coordinates and the physical inverse. [Theorem source](PolynomialSubstitutionDerivative.lean) · [Scope and dependencies](PolynomialSubstitutionDerivativePlan.md)

The checks module queries the theorem's full type and axiom dependencies and exercises three cases. For empty source index `Fin 0`, every target partial of the substituted polynomial is zero. Over the semiring `ℕ` with the infinite target index type `ℕ`, substitution of `X 0 * X 1` and `X 1 ^ 2` into the product of two source variables produces two nonzero contributions to its target derivative. Over `ZMod 3`, the same terms cancel because their sum is three times the same monomial. [Checks source](PolynomialSubstitutionDerivativeChecks.lean) · [Axiom report and full type](verification/substitution-derivative-2026-12-05/round-2/PolynomialSubstitutionDerivativeChecks-strict.log)

## Verified run

All times below are UTC on 2026-12-05. Both strict commands used `lake env lean -j 1 -DwarningAsError=true`. The final invocation explicitly built `CriticalEmbedding.NewBatch10.PolynomialSubstitutionDerivativeChecks` and `CriticalEmbedding`. Lake reported module-system import warnings for the checks file and replayed dependencies. The receipt finalized at 20:21:47.976508. [Command arguments and input hashes](verification/substitution-derivative-2026-12-05/round-2/receipt.json)

| Round 2 command and output | Start UTC | Finish UTC | Seconds | Exit |
| --- | --- | --- | ---: | ---: |
| [Lake prerequisites, 1,501 jobs](verification/substitution-derivative-2026-12-05/round-2/published-dependencies.log) | 20:21:32.678789 | 20:21:35.706866 | 3.028077 | 0 |
| [Strict Lean on the theorem](verification/substitution-derivative-2026-12-05/round-2/PolynomialSubstitutionDerivative-strict.log) | 20:21:35.707930 | 20:21:38.231379 | 2.523449 | 0 |
| [Strict Lean on the checks](verification/substitution-derivative-2026-12-05/round-2/PolynomialSubstitutionDerivativeChecks-strict.log) | 20:21:38.231974 | 20:21:41.541108 | 3.309134 | 0 |
| [Explicit Lake build, 2,622 jobs](verification/substitution-derivative-2026-12-05/round-2/lake-build.log) | 20:21:41.541664 | 20:21:47.975421 | 6.433757 | 0 |

The seven input hashes matched before and after the run. They cover the two T10 sources, `CriticalEmbedding/Foundations/Target.lean`, `CriticalEmbedding.lean`, `lakefile.lean`, `lake-manifest.json` and `lean-toolchain`. The receipt also records both verification scripts' hashes separately. The verified theorem blob is `23ed53006b6862bef48bf9543b2ab370098530ec` and the verified checks blob is `5daca116bcfd487e8e64014fdb199192578d63fc`. [Archived theorem](verification/substitution-derivative-2026-12-05/round-2/PolynomialSubstitutionDerivative.lean.txt) · [Archived checks](verification/substitution-derivative-2026-12-05/round-2/PolynomialSubstitutionDerivativeChecks.lean.txt)

## First-round failure

| Round 1 command and output | Start UTC | Finish UTC | Seconds | Exit |
| --- | --- | --- | ---: | ---: |
| [Lake prerequisites, 1,501 jobs](verification/substitution-derivative-2026-12-05/round-1/published-dependencies.log) | 20:08:36.109562 | 20:08:43.257272 | 7.147710 | 0 |
| [Strict Lean on the theorem](verification/substitution-derivative-2026-12-05/round-1/PolynomialSubstitutionDerivative-strict.log) | 20:08:43.266549 | 20:08:46.609527 | 3.342978 | 0 |
| [Strict Lean on the checks](verification/substitution-derivative-2026-12-05/round-1/PolynomialSubstitutionDerivativeChecks-strict.log) | 20:08:46.610150 | 20:08:50.210724 | 3.600574 | 1 |

The theorem passed on its first run and retained the same blob in round 2. In the first checks file, blob `ecfd5961d7025201ee9f287efac21f5cd06592ba`, the `simp` calls on lines 27 and 41 each included the unused arguments `pderiv_mul` and `pderiv_pow`. Those four diagnostics stopped round 1 before the final Lake build. Removing both names at each site was the entire source change between the two rounds. [Round 1 receipt](verification/substitution-derivative-2026-12-05/round-1/receipt.json) · [Original checks snapshot](verification/substitution-derivative-2026-12-05/round-1/PolynomialSubstitutionDerivativeChecks.lean.txt)
