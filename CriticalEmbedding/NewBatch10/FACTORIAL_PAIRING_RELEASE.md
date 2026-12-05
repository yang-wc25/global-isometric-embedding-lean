# T11 factorial-weighted polynomial coefficient identity

**Round 3 verified the factorial-weighted coefficient identity.** All four commands exited 0. The theorem's native axiom report contains exactly `[propext, Classical.choice, Quot.sound]`. The checks file printed the full type and verified both numerical examples, and the final Lake build completed 2,621 jobs. T10 brought the published count to 89. Publishing this package adds one theorem, bringing the total to 90 items comprising 73 theorems and 17 definitions. The four previously named checks are included in the theorem count. The two anonymous examples add zero items. [T11 registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7444832221) · [Round 3 receipt](verification/factorial-pairing-2026-12-05/round-3/receipt.json)

## Public statement

The package contains one public theorem and zero public definitions. In namespace `CriticalEmbedding.NewBatch10`, its statement is

```lean
theorem factorialCoeffPairing_X_mul {ι R : Type*} [Fintype ι] [CommSemiring R]
    (i : ι) (P Q : MvPolynomial ι R) :
    (X i * P).coeff.sum (fun a c ↦
      c * ((∏ j : ι, (a j).factorial : ℕ) : R) * Q.coeff a) =
    P.coeff.sum (fun a c ↦
      c * ((∏ j : ι, (a j).factorial : ℕ) : R) * (pderiv i Q).coeff a)
```

The proof reindexes the support of `X i * P` by adding one to exponent `i`. The factorial in that coordinate supplies the same factor `a i + 1` that appears in the coefficient of the partial derivative. All other factorials agree. The product is computed in `ℕ` and cast into the coefficient semiring, so the identity also applies in positive characteristic. Original Correction #8 retains the complex unitary rotation, the physical Gaussian norm identification and the curl inverse. [Verified theorem source](verification/factorial-pairing-2026-12-05/round-3/PolynomialFactorialPairing.lean.txt) · [Scope and dependencies](PolynomialFactorialPairingPlan.md)

The checks file printed the full theorem type and axiom dependencies and elaborated both anonymous examples under `-DwarningAsError=true`. [Verified checks snapshot](verification/factorial-pairing-2026-12-05/round-3/PolynomialFactorialPairingChecks.lean.txt) · [Full type and axiom report](verification/factorial-pairing-2026-12-05/round-3/PolynomialFactorialPairingChecks-strict.log)

| Coefficient semiring | Inputs and verified value |
| --- | --- |
| `ℕ` | With `P = X₀ + X₁`, `Q = 2X₀² + 3X₀X₁` and `i = 0`, the two weighted terms are `2! · 2 = 4` and `1! · 1! · 3 = 3`, giving 7. |
| `ZMod 2` | With `P = X₀` and `Q = X₀²`, both the factorial weight `2!` and the partial derivative `2X₀` vanish, giving 0. |

## Verified run

All times below are UTC on 2026-12-05. Round 3 acquired the shared lock at 20:41:21.505764 and finalized its receipt at 20:41:34.921045. The two strict invocations used `lake env lean -j 1 -DwarningAsError=true`. The final Lake invocation explicitly targeted `CriticalEmbedding.NewBatch10.PolynomialFactorialPairingChecks` and `CriticalEmbedding`. It built both T11 modules and replayed existing dependencies. The log records module-system import warnings for the checks file and replayed modules. [Round 3 receipt](verification/factorial-pairing-2026-12-05/round-3/receipt.json)

| Round 3 command and output | Start UTC | Finish UTC | Seconds | Exit |
| --- | --- | --- | ---: | ---: |
| [Lake prerequisites, 1,500 jobs](verification/factorial-pairing-2026-12-05/round-3/published-dependencies.log) | 20:41:21.506087 | 20:41:22.989385 | 1.483298 | 0 |
| [Strict Lean on the theorem](verification/factorial-pairing-2026-12-05/round-3/PolynomialFactorialPairing-strict.log) | 20:41:22.989950 | 20:41:25.244519 | 2.254569 | 0 |
| [Strict Lean on the checks](verification/factorial-pairing-2026-12-05/round-3/PolynomialFactorialPairingChecks-strict.log) | 20:41:25.245041 | 20:41:28.344988 | 3.099947 | 0 |
| [Final Lake build, 2,621 jobs](verification/factorial-pairing-2026-12-05/round-3/lake-build.log) | 20:41:28.351373 | 20:41:34.918968 | 6.567595 | 0 |

Seven input hashes matched before and after the run. They cover both T11 Lean sources, `CriticalEmbedding/Foundations/Target.lean`, `CriticalEmbedding.lean`, `lake-manifest.json`, `lakefile.lean` and `lean-toolchain`. The two runner hashes are recorded separately. The verified theorem blob is `2015a47ce8bc24f65635d95af153665794821bd4` and the checks blob is `474b0afab816afee88e8af88b37e446330af6b40`. The only source change from round 2 specialized the existing theorem at `ℕ` in the first example and simplified `Nat.cast_id` before rewriting. [Theorem snapshot](verification/factorial-pairing-2026-12-05/round-3/PolynomialFactorialPairing.lean.txt) · [Checks snapshot](verification/factorial-pairing-2026-12-05/round-3/PolynomialFactorialPairingChecks.lean.txt)

## Earlier verification attempts

The first two rounds each completed a prerequisite build of 1,500 jobs and recorded seven unchanged inputs. [Round 1 receipt](verification/factorial-pairing-2026-12-05/round-1/receipt.json) · [Round 2 receipt](verification/factorial-pairing-2026-12-05/round-2/receipt.json)

| Round | Command and output | Start UTC | Finish UTC | Seconds | Exit |
| ---: | --- | --- | --- | ---: | ---: |
| 1 | [Lake prerequisites](verification/factorial-pairing-2026-12-05/round-1/published-dependencies.log) | 20:32:59.771576 | 20:33:02.152860 | 2.381284 | 0 |
| 1 | [Strict Lean on the theorem](verification/factorial-pairing-2026-12-05/round-1/PolynomialFactorialPairing-strict.log) | 20:33:02.153685 | 20:33:05.239282 | 3.085597 | 1 |
| 2 | [Lake prerequisites](verification/factorial-pairing-2026-12-05/round-2/published-dependencies.log) | 20:38:42.645868 | 20:38:44.218263 | 1.572395 | 0 |
| 2 | [Strict Lean on the theorem](verification/factorial-pairing-2026-12-05/round-2/PolynomialFactorialPairing-strict.log) | 20:38:44.218920 | 20:38:46.945571 | 2.726651 | 0 |
| 2 | [Strict Lean on the checks](verification/factorial-pairing-2026-12-05/round-2/PolynomialFactorialPairingChecks-strict.log) | 20:38:46.946149 | 20:38:50.577498 | 3.631349 | 1 |

In round 1, theorem blob `59a252b3977de3b34d6e35336d4618c749af3963` reached a final scalar product equality that `ac_rfl` failed to close. Lean printed `sorryAx` during error recovery. That failed declaration supplies no verification evidence. The run stopped before the checks file. [Round 1 theorem snapshot](verification/factorial-pairing-2026-12-05/round-1/PolynomialFactorialPairing.lean.txt) · [Failure and recovery output](verification/factorial-pairing-2026-12-05/round-1/PolynomialFactorialPairing-strict.log)

In round 2, explicit multiplication rewrites replaced that final tactic. The theorem passed with blob `2015a47ce8bc24f65635d95af153665794821bd4`. The checks file retained blob `a8d8bec42b193a2aca4c0910c3ec9dd413ae3092`. It printed the complete type and the standard three axioms, then reported one rewrite failure at line 34. The theorem's cast from `ℕ` to the coefficient semiring specialized there to a natural-number cast, while the numerical example used the bare natural factorial product. The rewrite did not match. The verifier stopped before the explicit build of `CriticalEmbedding.NewBatch10.PolynomialFactorialPairingChecks` and `CriticalEmbedding`. [Round 2 theorem output](verification/factorial-pairing-2026-12-05/round-2/PolynomialFactorialPairing-strict.log) · [Full type and failing example](verification/factorial-pairing-2026-12-05/round-2/PolynomialFactorialPairingChecks-strict.log)
