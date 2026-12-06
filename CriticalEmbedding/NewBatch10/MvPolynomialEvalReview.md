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

The candidate uses `MvPolynomial.induction_on`. After the first strict run, the proof explicitly fixes the constant derivative's scalar field to ℝ and proves zero-scalar and scalar-addition identities pointwise for `X →L[ℝ] ℂ`; the statement and imports remain unchanged. Constants reduce to `hasFDerivAt_const`; the addition branch combines the two derivative statements using `HasFDerivAt.add` and distributes the finite sum. For `P * X j`, the formal product rule splits the derivative into two sums. All terms with `i ≠ j` vanish in the variable-derivative sum; the remaining `j` term is `eval (fun i ↦ z i x) P • z' j` and may also be zero. The other sum factors out the common value `z j x`. Their sum is precisely the derivative delivered by `HasFDerivAt.mul` for the same evaluated product.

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

For fixed m > 0, write κ = √(2m) and E(P)(Y) = P(κY), with real Y and complex polynomial values. On the domain `EuclideanSpace ℝ ι`, the i-th real coordinate derivative is
```lean
(κ : ℝ) • Complex.ofRealCLM.comp (EuclideanSpace.proj i)
```
For a domain literally typed `ι → ℝ` with its supremum norm, the corresponding projection is `ContinuousLinearMap.proj i`. T28 supplies dE(P)_Y[h] = κ ∑ i, E(pderiv i P)(Y) h_i for real h. A complex row X acts by a complex linear combination of these real coordinate partial derivatives; it is not a nonreal tangent vector to the real Fréchet derivative. Here X · Y = ∑ i, X_i Y_i is the coordinate bilinear pairing, with real coordinates embedded in ℂ.

The existing `gaussianPolynomialDerivative m X` evaluates to D_X on the bare function E(P). The existing `gaussianPolynomialAdjoint m X` evaluates to -D_(conj X) + 2m (conj X · Y) on that same bare function. The factor 2m is κ²: the source multiplies the creation polynomial Z_i P - pderiv i P by κ and evaluates Z_i at κY_i. The name of the formal adjoint does not replace integration by parts for the actual Gaussian measure or the operator-domain proof required for a Hilbert-space adjoint.

For W(Y) = exp(-m‖Y‖²/2), set Ψ(P) = W E(P). The product rule gives
dΨ(P)_Y[h] = W(Y) (κ ∑ i, E(pderiv i P)(Y) h_i - m ⟪Y,h⟫ E(P)(Y)).
Thus Ψ transports the two formal rows to D_X + m (X · Y) and -D_(conj X) + m (conj X · Y). The paper's full C_m also contains a fixed normalization and exp(im R[Y,Y]/2). For fixed real symmetric R, extend the row slot complex-linearly when writing R[Y,X]. The two transported rows additionally contain -im R[Y,X] and +im R[Y,conj X], respectively. These are pointwise calculations; neither a Schwartz-space bound nor an operator-domain identity follows from them.

Use the same `U := (finiteDiagonalCurlInverse D m eigen ⟨_, hdegree⟩).val` in `finiteDiagonalCurlInverse_corrected_rows`, with its actual hm, diagonal-matrix identity hdiag, finite nonresonance hypothesis, and degree bound on the forcing curl. The degree premise is not separately imposed on each forcing polynomial. If q₁ = g₁ + gaussianPolynomialAdjoint m r U and q₂ = g₂ + gaussianPolynomialAdjoint m s U, evaluation and T28 give D_r E(q₂) = D_s E(q₁). Multiplication by W gives (D_r + m (r · Y)) Ψ(q₂) = (D_s + m (s · Y)) Ψ(q₁). The full C_m requires the corresponding chirp terms on both sides. Every expression uses that same U and forcing.

The hypothesis hdiag is the entrywise diagonal identity for those same row operators in their actual representation. The manuscript's general complex unitary rotation acts on creation operators and occupation variables, with the vacuum fixed. Its action on polynomials in the normalized variables Z must be transported through the Wick equivalence 𝒲 as T = 𝒲 Γ 𝒲⁻¹, together with the same forcing and correction. On real Y functions this means E(P) ↦ E(T P); for ground-state-weighted functions both sides are multiplied by the same W(Y). No inverse for E on a full function space is assumed. It cannot be replaced by complex substitution in real whitened coordinates. In one mode, z ↦ iz on occupation variables sends H₂(y) = y² - 1 to -y² + 1, whereas H₂(iy) = -y² - 1. This checks two distinct operations; it is not a counterexample to the manuscript, which explicitly rotates creation operators.

The normalization and equations refer to the pinned manuscript `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, lines 2643–2709. The original Correction owner retains real whitening, the unitary occupation representation and its intertwiners, Gaussian/chirp reconstruction, full Schwartz forcing, completeness, weighted norms, parameter estimates, and the actual physical operator. These boundaries already appear in comments 7424610664, 7443636223, 7444332036, 7444361655, 7445192398, and 7452019269. No new rotation or two-row inverse node is claimed.

### Existing smoothness APIs

For fixed P and finite ι, `AnalyticOnNhd.eval_mvPolynomial P`, `.contDiff`, and `.restrict_scalars ℝ` give real smoothness of the outer evaluation function on `ι → ℂ`. The `contDiff_pi`, `contDiffOn_pi`, `contDiffAt_pi`, and `contDiffWithinAt_pi` equivalences assemble the coordinates; existing composition lemmas then give the corresponding regularity of the same evaluated polynomial. The global outer function avoids an extra openness or unique-differentiability assumption on an On/WithinAt domain. Alternatively, `AnalyticOnNhd.eval_continuousLinearMap'` handles polynomial evaluation along actual real CLMs directly. These existing combinations do not add a public wrapper, compiled consumer, or import to frozen T28.

### Parameter dependence remains explicit

T28 fixes P. If the coefficients, center, chirp, covariance, or finite inverse vary with an external parameter, the corresponding product and chain rules must include those derivatives. For example P_b = C(b) has a nonzero parameter derivative even when all evaluation coordinates are constant. That is a check on an invalid use of a fixed-polynomial theorem, not a counterexample to the paper.

For a finite common monomial support, derivatives of varying coefficients can be handled with the existing finite-sum and product rules. If the real whitening matrix varies, differentiating its product with Y includes both matrix and coordinate derivatives. Negative m uses the manuscript's conjugation argument; substituting negative m into a real square root is not that argument.

## Actual verification boundary

The 566-byte header-only check ran under Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, from 17:17:33.825732 to 17:17:45.326032 UTC on 2026-12-06. The strict command exited 0, with no warnings or errors, and printed the full proposition. It contained no proof body or axiom query and accepted zero new names.

Native round 01 acquired the existing critical lock at 18:16:26.548169 UTC. Both version checks exited 0. The strict author producer ran from 18:16:26.735081 to 18:16:30.473590 and exited 1. Errors concerned constant-derivative scalar inference, generic scalar-action rewrites for complex coefficients on real CLMs, and resulting simplifier diagnostics. Failed elaboration printed sorryAx. There were zero successful producer artifacts, and no consumer or independent command ran. The original v1 snapshots, 10059-byte receipt and 5874-byte stdout remain preserved. Receipt SHA256: `421a1b92ee1eb8a19f455a2d923362054f0727e6914b9db1e632f1b1dcf286a4`; stdout SHA256: `339308f195522c8c380ccb8c51b538ac9fcb648a4498c5623d7c57f8b297b13b`.

The v2 candidate is 2460 bytes, Git `cd22d9cb28598088b24835e257e39c8370fd3d45`, SHA256 `43a4c24ca1b3814f47c1645d72a0860c3a41a5809b07ba364c797b3b67e798ca`. Its 409-byte public header, three imports, actual consumer, and independent query remain unchanged. New freeze02 preserves v1's freeze01 and historical snapshots. Combined round 02 was created at 18:32:10.273971 UTC; the preparation read at 18:38:16 UTC still showed waiting for the existing critical lock, with native_started=false and zero commands. This is a dated observation, not a permanent claim about the live process.

One acquisition of both existing locks covers two version checks, strict author producer/consumer, strict independent producer/consumer/query, the explicit Lake Checks build, the unchanged default Lake build, and a fresh strict Lake query. Freeze02 binds 38 source/configuration files and 10 dependency HEADs for comparison before and after execution. Author and independent outputs have separate initially empty prefixes; official Lake uses neither prefix. Each launched process has protected timeout/exception cleanup. Failure stops later proof/build gates while retaining raw output; end guards and lock release remain mandatory. Replayed Lake messages are distinguished from fresh strict queries. Dependency artifacts were physically copied with actual source/hash/trace identities into a private writable tree; no fake trace or cache result is used.

B10's accepted inventory remains the previously verified 106 public names. T28 can be added only after actual strict, type, standard-axiom, and Lake results have been reviewed and published. The default root imports the target proposition; a successful default build is not a proof of Theorem 1. No end-to-end theorem or fatal mathematical counterexample is asserted here.
