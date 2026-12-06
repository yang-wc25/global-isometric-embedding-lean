# T28: actual multivariate polynomial evaluation derivative

One new public theorem has passed the complete local native gate. The previously published B10 inventory has 106 names. Publishing and independently reading back this exact package supports a cumulative inventory of **107 names: 90 theorems, including four historical named checks, and 17 definitions**. This package does not perform a fresh combined query of all 107 names. Theorem 1 remains OPEN.

## Exact mathematical result

`CriticalEmbedding.NewBatch10.hasFDerivAt_mvPolynomial_eval` differentiates the actual evaluation of any fixed complex multivariate polynomial along a finite family of complex-valued coordinates on an arbitrary real normed source. All derivatives are real Fréchet derivatives. The statement has two independent universes and exactly the original three typeclass binders. It does not assume a finite-dimensional or complete source, holomorphic coordinates, or a nonempty variable type.

```lean
theorem hasFDerivAt_mvPolynomial_eval {ι X : Type*}
    [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : MvPolynomial ι ℂ) (z : ι → X → ℂ)
    (z' : ι → X →L[ℝ] ℂ) (x : X)
    (hz : ∀ i, HasFDerivAt (z i) (z' i) x) :
    HasFDerivAt (fun y ↦ MvPolynomial.eval (fun i ↦ z i y) P)
      (∑ i, MvPolynomial.eval (fun j ↦ z j x) (MvPolynomial.pderiv i P) • z' i) x
```

The frozen header remains 409 UTF-8 bytes, Git `4df6764d43e737f99dbffa6b584fd3632fa552bb`. The proof is polynomial induction on constants, addition and multiplication by a variable. Its real continuous-linear-map identities use the actual complex scalar action. The single anonymous consumer applies the theorem to the polynomial X₀X₁ with coordinates identity and complex conjugation. It proves the derivative of y ↦ y·conj(y) with the correct two real-linear summands. It adds no public name.

## Actual verification

The original single queued session 8794 acquired the existing primary lock at **2026-12-06 21:03:47.785700 UTC**, acquired the second lock immediately afterward, and released both by **21:05:18.259853 UTC**. Its terminal state is `ALL_10_GATES_EXIT_ZERO_AWAITING_CONTENT_AUDIT`, runner exit 0. Root and the original independent reviewer subsequently read and verified the actual output and artifacts. The immutable machine receipt is preserved as emitted; its `accepted_new_names: 0` is the runner's pre-audit value.

| Actual gate | Exit | Seconds |
|---|---:|---:|
| `lean-version` | 0 | 0.115044 |
| `lake-version` | 0 | 0.114846 |
| `author-producer` | 0 | 6.423408 |
| `author-consumer` | 0 | 1.847570 |
| `independent-producer` | 0 | 2.122928 |
| `independent-consumer` | 0 | 1.621441 |
| `independent-type-axioms` | 0 | 11.718113 |
| `explicit-new-module` | 0 | 11.282517 |
| `default-root` | 0 | 38.848544 |
| `fresh-types-axioms` | 0 | 16.236024 |

Lean is 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Lake is `5.0.0-src+eb6cafb`. Every direct proof, consumer and type/axiom query used `-j 1 -DwarningAsError=true`. The eight actual fully qualified axiom reports are exactly `[propext, Classical.choice, Quot.sound]`. The independent and final Lake-environment full query streams are byte-identical at 7548 bytes, SHA-256 `db0798338c72552b30d2adff3c4de107936cd981d848c886ce9ac54a59eae21d`. They include the complete type and printed proof, with no ellipsis or error-recovery axiom.

The explicit `lake --no-cache build CriticalEmbedding.NewBatch10.MvPolynomialEvalChecks` compiled both new modules, completed 2186 jobs and printed no warnings. The default `lake --no-cache build` completed 2608 jobs with seven existing module-system notices: five replayed from pinned `GlobalEmbedding.Paper.InducedMetric` and two from the existing `CriticalEmbedding.Foundations.Target`. The default root still imports the definition of the target proposition. This successful build is not an end-to-end proof of Theorem 1 or a build of every remote source file.

All 38 frozen inputs agree before waiting, after acquiring the locks and after the gates; all 10 actual package HEAD queries agree before and after. All 60 raw stdout/stderr streams were rehashed. Every stderr stream is empty. No custom axiom, `sorry`, `admit` or unchecked typeclass has been introduced.

## Artifacts and evidence limits

The machine receipt enumerates **15 direct artifacts**: five for each author module and five for the independently compiled producer. The independent anonymous consumer is checked without `-o`. The two producer families are separate files with identical bytes.

Official Lake artifacts were not enumerated in that historical machine receipt. They are preserved by a separate **actual post-run inventory**: for each of the two modules, seven outputs, seven `.hash` sidecars and one non-synthetic trace, totaling 30 files. Root and the independent reviewer separately read and hashed them. Fourteen output Lake byte hashes match their sidecars and trace descriptors; both trace input source hashes match the frozen sources. The two setup JSON files are recorded separately by identity. The official and direct families are kept separate. No output list is retroactively inserted into the original receipt.

The first native attempt remains a real failed attempt. Its original scalar-action elaboration errors, nonzero exit, error-recovery `sorryAx` and absent later gates remain in the earlier retry archive. The successful source preserves the same 409-byte statement; the local proof repair does not change a hypothesis.

- [Original machine receipt](verification/mv-polynomial-eval-native-02/receipt.json)
- [All sixty original streams](verification/mv-polynomial-eval-native-02/raw-streams.json)
- [Root actual-content audit](verification/mv-polynomial-eval-native-02/root-content-review.json)
- [Independent actual-content audit](verification/mv-polynomial-eval-native-02/independent-content-review.json)
- [Actual official artifact inventory](verification/mv-polynomial-eval-native-02/official-artifacts-independent-inventory.json)
- [Actual official traces and root byte inventory](verification/mv-polynomial-eval-native-02/official-traces-root-readback.json)
- [Exact independent query source](verification/mv-polynomial-eval-native-02/TypeAxiomsQuery.lean)

## Next dependency

The anonymous Schwartz multiplier consumer S1 and the flat-jet null-image theorem T29 remain IMPLEMENTED_UNCOMPILED. Their already registered statements and original ownership boundaries are unchanged. Only after this package's actual publication and double full readback will the successor cache preparation and the single S1 native request run. The following T29 request depends on S1's actual acceptance. General positive-rank Sard induction, the scalar nonzero-Hessian branch and the original geometric families remain interface handoffs, not newly claimed or proved declarations.
