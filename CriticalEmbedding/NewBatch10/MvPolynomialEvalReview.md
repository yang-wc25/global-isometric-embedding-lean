# T28: actual real derivative of multivariate polynomial evaluation

Prepared review; proof acceptance is pending. The phase-one contract was registered in Issue #1 comment 7461121340 and published at `f87f0ed4cefe43c759d22dc42111c356c5734036`. This document adds no public declaration and changes no contract.

## Frozen contract and same-function requirement

```lean
theorem hasFDerivAt_mvPolynomial_eval {ι X : Type*}
    [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : MvPolynomial ι ℂ) (z : ι → X → ℂ)
    (z' : ι → X →L[ℝ] ℂ) (x : X)
    (hz : ∀ i, HasFDerivAt (z i) (z' i) x) :
    HasFDerivAt (fun y ↦ MvPolynomial.eval (fun i ↦ z i y) P)
      (∑ i, MvPolynomial.eval (fun j ↦ z j x) (MvPolynomial.pderiv i P) • z' i) x
```

The derivative is real Fréchet differentiation into `ℂ`. Every coordinate derivative is a real continuous linear map. Multiplying such a map by a complex coefficient is valid; the input space need not carry a complex vector-space structure. The index set may be empty, and the source need not be finite dimensional or complete. The polynomial `P` is fixed throughout this statement.

The actual scalar-valued function in the conclusion is polynomial evaluation at the same coordinates `z i y`. Its derivative is the finite sum of evaluations of the formal partial derivatives of that same `P`. The conclusion does not introduce an unspecified derivative, a surrogate polynomial, an auxiliary function, or an extra differentiability premise.

## Proof and source review

The candidate uses `MvPolynomial.induction_on`. Constants reduce to `hasFDerivAt_const`; the addition branch combines the two derivative statements using `HasFDerivAt.add` and distributes the finite sum. For `P * X j`, the formal product rule splits the derivative into two sums. All terms with `i ≠ j` vanish in the variable-derivative sum; the remaining `j` term is `eval (fun i ↦ z i x) P • z' j` and may also be zero. The other sum factors out the common value `z j x`. Their sum is precisely the derivative delivered by `HasFDerivAt.mul` for the same evaluated product.

At the frozen Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, the relevant source APIs are in `Mathlib/Algebra/MvPolynomial/{Basic,Eval,PDeriv}.lean` and `Mathlib/Analysis/Calculus/FDeriv/{Const,Add,Mul}.lean`. The candidate imports only `Mathlib.Algebra.MvPolynomial.PDeriv`, `Mathlib.Analysis.Calculus.FDeriv.Mul`, and `Mathlib.Analysis.Complex.Basic`. Existing analytic-composition and univariate polynomial APIs were checked before registration; no replacement polynomial datatype or derivative operator is added.

The independent anonymous consumer candidate uses the actual polynomial `X 0 * X 1` and the coordinate maps `id` and complex conjugation. Its proof body applies T28 to obtain the real derivative of `y ↦ y * star y`; actual compilation remains pending. Complex differentiability of conjugation is never assumed. The separate query imports the producer, ascribes the entire frozen theorem type, prints the declaration, and prints its transitive axioms.

Frozen source identities before the first native proof run:

| Input | Bytes | Git blob |
|---|---:|---|
| `MvPolynomialEval.lean` | 2098 | `5690427d84133e86ccac69f168375f9afe9d3e9c` |
| `MvPolynomialEvalChecks.lean` | 834 | `cebc5d7dec2658c752420baffa4d41ed47f88243` |
| Independent ascribed type/declaration/axiom query | 692 | `1e2bb5ba113c6a7300d58d0aa92517d9455636be` |

## Direct consumers without new public wrappers

### The actual cubic witness

ThirdBatch06's registered CP contract fixes a field, source basis, row map, label readouts, masks, and one label. Its polynomial variables are `(ρ × β) ⊕ (ρ × (ρ × ν))`. The existing finite instances for `ρ`, `β`, and `ν` give T28's index instance; neither a finite label set `J` nor nonempty indices are needed.

For complex coefficients, set `P` to that same cubic witness polynomial and let the coordinates be the actual basis coordinates of `A y` and the entries of `Λ y`. The pointwise `eval_cubicWitnessPolynomial` identity then transfers the derivative of the evaluated polynomial to the same actual witness. The caller must provide the real derivatives of those coordinate functions. An algebraic source space with a basis does not by itself supply a norm or a differentiable parameter map.

For real coefficients, keep the original real data and map coefficients with `MvPolynomial.map Complex.ofRealHom`. `MvPolynomial.eval_map`, `MvPolynomial.eval₂_comp`, and `MvPolynomial.pderiv_map` identify evaluation and partial derivatives after the coefficient map. Compose the real coordinate derivatives with `Complex.ofRealCLM`; if a real-valued derivative is required, compose the result with `Complex.reCLM`. An arbitrary field is not silently assumed to admit a homomorphism into `ℂ`. Total degree at most three alone does not imply coordinate differentiability or a nonzero derivative.

The CP producer remains owned by ThirdBatch06. At the read snapshot `c281e23db6acb0985268a3250a8a39ba2f5d9d44`, its full plan was published but its production source was not present; this application is a checked contract-level handoff, not an executed CP consumer.

### Fixed Gaussian polynomial rows

For fixed `m > 0`, write κ = √(2m) and E(P)(Y) = P(κY), with real coordinates Y and complex polynomial values. Take the i-th coordinate derivative to be κ times `Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)`. T28 supplies the actual derivative of E(P). A complex row X acts as the complex linear combination of these real coordinate partial derivatives. It is not passed as a nonreal tangent vector to a real Fréchet derivative.

The existing `gaussianPolynomialDerivative m X` evaluates to the same directional differential operator. The existing `gaussianPolynomialAdjoint m X` evaluates to the displayed differential expression `-D_(conj X) + 2m (conj X · Y)`. The name of the formal adjoint does not replace the analytic integration-by-parts and domain proof required to identify a Hilbert-space adjoint.

Use the same `U := (finiteDiagonalCurlInverse D m eigen ⟨_, hdegree⟩).val` in `finiteDiagonalCurlInverse_corrected_rows`, with its actual `hm`, diagonal-matrix identity, finite nonresonance hypothesis, and degree bound on the forcing curl. The degree premise is not separately imposed on each forcing polynomial. Evaluating its polynomial identity at κY and applying T28 to the two corrected polynomials gives compatibility of those same two actual functions. No second inverse, independently chosen correction, or changed cutoff is permitted.

The normalization and equations refer to the pinned manuscript `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, lines 2643–2709. The original Correction owner retains the whitening and unitary-coordinate realization, Gaussian/chirp factors, full Schwartz forcing, completeness, weighted norms, parameter estimates, and actual physical operator.

### Parameter dependence remains explicit

T28 fixes P. If the coefficients, center, chirp, covariance, or finite inverse vary with an external parameter, the corresponding product and chain rules must include those derivatives. For example P_b = C(b) has a nonzero parameter derivative even when all evaluation coordinates are constant. That is a check on an invalid use of a fixed-polynomial theorem, not a counterexample to the paper.

For a finite common monomial support, derivatives of varying coefficients can be handled with the existing finite-sum and product rules. If the real whitening matrix varies, differentiating its product with Y includes both matrix and coordinate derivatives. Negative m uses the manuscript's conjugation argument; substituting negative m into a real square root is not that argument.

## Actual verification boundary

The 566-byte header-only check ran under Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, from 17:17:33.825732 to 17:17:45.326032 UTC on 2026-12-06. The strict command exited 0, with no warnings or errors, and printed the full proposition. It contained no proof body or axiom query. It therefore accepted zero new names.

The first native proof run has immutable snapshots of the three inputs above and separate author and independent output prefixes. Before this review was prepared, that run was still waiting for the existing shared critical lock and had launched no Lean command. The intended gates are two strict producer builds, two strict actual-consumer builds, and the independent full-type/declaration/axiom query. A planned or queued command is not a successful gate.

The prepared official Lake run separately builds the actual Checks target and the unchanged default project target, then launches a fresh strict independent query. Its frozen manifest covers 38 source/configuration files and 10 pinned dependency HEADs, which the runner will compare before and after execution. Replayed Lake output is distinguished from freshly launched strict queries. Dependency artifacts were copied with their actual source/hash/trace identities into a private writable tree; no fake trace or cache result is used.

B10's accepted inventory remains the previously verified 106 public names. T28 can be added only after its actual strict, type, standard-axiom, and Lake results have been reviewed and published. The default root imports the target proposition; a successful default build is not a proof of Theorem 1. No end-to-end theorem or fatal mathematical counterexample is asserted here.
