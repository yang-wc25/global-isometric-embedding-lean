# T12 total degree under multivariate substitution

**Round 2 verified the substitution degree bound.** Both strict Lean invocations and both Lake builds exited 0. The public theorem's native axiom report lists exactly `[propext, Classical.choice, Quot.sound]`. The checks file printed the full theorem type and verified all three anonymous examples. T11 brought the published count to 90. Publishing T12 adds one theorem and brings the count to 91 items, comprising 74 theorems and 17 definitions. Four existing named checks are included in the theorem count. The three anonymous examples add zero items. [T12 registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7445192398) · [Round 2 receipt](verification/substitution-degree-2026-12-05/round-2/receipt.json)

## Public statement

T12 has one public theorem and zero public definitions. In namespace `CriticalEmbedding.NewBatch10`, the source declares

```lean
theorem totalDegree_bind₁_le {R σ τ : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (P : MvPolynomial σ R) (d : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ d) :
    (bind₁ f P).totalDegree ≤ P.totalDegree * d
```

The bound applies to arbitrary source and target index types over a commutative semiring. Only the finite support of the input and the finite support of each monomial exponent enter the proof. A degree-one substitution therefore preserves each total-degree cutoff by inclusion. Original Correction #8 retains the construction of the unitary substitution, its inverse on the same cutoff and the physical curl inverse. [Theorem snapshot](verification/substitution-degree-2026-12-05/round-2/PolynomialSubstitutionDegree.lean.txt) · [Plan and dependencies](PolynomialSubstitutionDegreePlan.md)

The first example substitutes `X j ^ 2 + 1` over `ℕ` into `X 0 ^ 3` on infinite source and target index types and proves that the degree is at most 6. The second shows that a constant substitution has output degree zero over an arbitrary commutative semiring. The third sends both variables to the same target variable over `ZMod 2` and proves that the sum cancels, giving degree zero. [Verified checks snapshot](verification/substitution-degree-2026-12-05/round-2/PolynomialSubstitutionDegreeChecks.lean.txt) · [Full type and axiom output](verification/substitution-degree-2026-12-05/round-2/PolynomialSubstitutionDegreeChecks-strict.log)

## Verified run

All times are UTC on 2026-12-05. Round 2 acquired the shared lock at 21:06:27.992462 and finalized the receipt at 21:06:48.592849. Strict elaboration used `lake env lean -j 1 -DwarningAsError=true`. The final Lake command explicitly built `CriticalEmbedding.NewBatch10.PolynomialSubstitutionDegreeChecks` and `CriticalEmbedding`. It built the two T12 modules, replayed dependencies and reported module-system import warnings for the checks file and replayed modules. [Receipt and command arguments](verification/substitution-degree-2026-12-05/round-2/receipt.json)

| Round 2 command and output | Start UTC | Finish UTC | Seconds | Exit |
| --- | --- | --- | ---: | ---: |
| [Lake prerequisites, 1,415 jobs](verification/substitution-degree-2026-12-05/round-2/published-dependencies.log) | 21:06:27.993249 | 21:06:32.154336 | 4.161087 | 0 |
| [Strict Lean on the theorem](verification/substitution-degree-2026-12-05/round-2/PolynomialSubstitutionDegree-strict.log) | 21:06:32.162072 | 21:06:36.233473 | 4.071401 | 0 |
| [Strict Lean on the checks](verification/substitution-degree-2026-12-05/round-2/PolynomialSubstitutionDegreeChecks-strict.log) | 21:06:36.234061 | 21:06:40.207075 | 3.973014 | 0 |
| [Final Lake build, 2,617 jobs](verification/substitution-degree-2026-12-05/round-2/lake-build.log) | 21:06:40.207762 | 21:06:48.590839 | 8.383077 | 0 |

The seven input hashes matched before and after the run. They cover the two T12 Lean sources, `CriticalEmbedding/Foundations/Target.lean`, `CriticalEmbedding.lean`, `lakefile.lean`, `lake-manifest.json` and `lean-toolchain`. The receipt records the two runner hashes separately. The verified theorem blob is `38456fc8ef2ad28c810041d2d6bfda429ce9b6be` and the verified checks blob is `d8de32a37bfdcd0dbca388479958d17c8fee11f5`. [Theorem snapshot](verification/substitution-degree-2026-12-05/round-2/PolynomialSubstitutionDegree.lean.txt) · [Checks snapshot](verification/substitution-degree-2026-12-05/round-2/PolynomialSubstitutionDegreeChecks.lean.txt)

## First-round failure

In the original checks file, blob `341d02043e353350e43ebed1d6883a80123bc888`, line 19 used `simpa only [totalDegree_X_pow]`. The right side remained `(X 0 ^ 3).totalDegree * 2` while the example expected 6. This was the only reported error. Round 1 stopped before the final Lake build. The theorem source retained the same blob across both rounds. The checks change specialized `totalDegree_X_pow` at `ℕ`, variable 0 and exponent 3, multiplied the resulting inequality by 2 and composed it with the substitution bound. [Round 1 receipt](verification/substitution-degree-2026-12-05/round-1/receipt.json) · [Original checks snapshot](verification/substitution-degree-2026-12-05/round-1/PolynomialSubstitutionDegreeChecks.lean.txt) · [First diagnostic](verification/substitution-degree-2026-12-05/round-1/PolynomialSubstitutionDegreeChecks-strict.log)

| Round 1 command and output | Start UTC | Finish UTC | Seconds | Exit |
| --- | --- | --- | ---: | ---: |
| [Lake prerequisites, 1,415 jobs](verification/substitution-degree-2026-12-05/round-1/published-dependencies.log) | 21:02:30.906693 | 21:02:34.515745 | 3.609052 | 0 |
| [Strict Lean on the theorem](verification/substitution-degree-2026-12-05/round-1/PolynomialSubstitutionDegree-strict.log) | 21:02:34.517306 | 21:02:38.533873 | 4.016567 | 0 |
| [Strict Lean on the checks](verification/substitution-degree-2026-12-05/round-1/PolynomialSubstitutionDegreeChecks-strict.log) | 21:02:38.536696 | 21:02:42.228032 | 3.691336 | 1 |
