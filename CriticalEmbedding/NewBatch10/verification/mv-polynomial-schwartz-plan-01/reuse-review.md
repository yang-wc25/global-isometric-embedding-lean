# T28.S1 phase-one reuse review

**PASS for the proposed anonymous contract and its dependency plan.** I read both originals in full. The declaration has identity 648 B, Git `50a43e0b569efae59f1736f55b26808f9bca95f1`, SHA256 `c217ef1db180f5eb51883c40b83961c443422ebe18fe11c38524991cd162448b`. The plan has identity 6454 B, Git `804343eec58efe86413dc7e879c2ae5460268b38`, SHA256 `1ca9e7052d41e391c1f81847f91650427bdd07fd0ef863e2059f0f15c8d314d5`. The proposed integration check returns one Schwartz function and differentiates the pointwise product that defines that same function. This review records source evidence only. The proof, strict observer, independent query, and Lake target remain prospective. It adds zero accepted public names.

## Import and scope checks

The two ordinary imports are `CriticalEmbedding.NewBatch10.MvPolynomialEval` and `Mathlib.Analysis.Distribution.SchwartzSpace.Basic`. The local T28 producer at the time of review has identity 2460 B, Git `cd22d9cb28598088b24835e257e39c8370fd3d45`, SHA256 `43a4c24ca1b3814f47c1645d72a0860c3a41a5809b07ba364c797b3b67e798ca`. Its public derivative contract starts at line 14. Its three public import roots are `Mathlib.Algebra.MvPolynomial.PDeriv`, `Mathlib.Analysis.Calculus.FDeriv.Mul`, and `Mathlib.Analysis.Complex.Basic`. An existing source body and accessible declarations establish the proposed wiring; acceptance still requires the gates in the plan.

I traversed the actual import headers of the project and pinned packages locally, handling nested block comments, line comments on module headers, and public/meta imports. Transitive compilation imports and publicly visible API paths were checked separately. The counts include the two imported modules themselves where applicable. They exclude the prospective observer, core-toolchain internals, and implicit preludes.

| Root | CE | Mathlib | Other package modules |
| --- | ---: | ---: | ---: |
| T28 | 1 | 1,890 | 279 |
| SchwartzSpace.Basic | 0 | 2,836 | 280 |
| Union | 1 | 2,836 | 280 |

All package modules needed by T28 occur in the Schwartz module's package closure. The union has 3,117 distinct module names and 41,136,078 bytes of source. For each module name sorted lexicographically, the row `module<TAB>source Git blob<TAB>decimal source bytes<LF>` gives a 253,170-byte inventory stream with SHA256 `61b0289ee3589608acbde2020c1e05fbd867b3e2b8a9b1af2a5236d3b762ba9f`. The 280 other-package modules consist of 132 Aesop, 72 Batteries, 35 ImportGraph, 4 LeanSearchClient, 13 Plausible, 10 ProofWidgets, and 14 Qq. Traversal stopped at 204 distinct explicitly imported module names under Init, Lean, Std, and Lake. GlobalEmbedding and other CriticalEmbedding producers contribute no modules to this union. These are source dependency counts. Available artifacts, recompilation, elapsed time, and proof results require an actual run.

The public visibility witnesses are as follows.

- SchwartzSpace.Basic line 9 directly exposes TemperateGrowth. Its own smoothness, real differentiability, and multiplier declarations are public.
- The T28 public PDeriv root reaches MvPolynomial.Basic through Equiv → Degrees → Rename → Eval → Basic. The import lines along these five edges are 9, 9, 9, 8, and 8.
- T28 publicly imports FDeriv.Mul. Its public path to FDeriv.Linear goes through Analytic → Add → Linear at lines 8, 12, and 10. FDeriv.Linear line 8 exposes FDeriv.Basic. This supplies both the derivative of a continuous linear coordinate and the `DifferentiableAt.hasFDerivAt` conversion.

## Source-to-contract check

1. For each `z i : X →L[ℝ] ℂ`, `ContinuousLinearMap.hasTemperateGrowth` concerns real iterated derivatives of that actual coordinate. With the valuation at each point fixed, `MvPolynomial.induction_on` provides exactly the C, addition, and right-multiplication-by-X cases. The four evaluation identities reduce those cases to `Function.HasTemperateGrowth.const`, `.add`, and `.mul` and the growth of the selected coordinate. The evaluation certificate needs no sum-of-bounds argument or additional coordinate hypothesis. The growth constants may depend on the polynomial, coordinates, and order.
2. Put `h(x) = MvPolynomial.eval (fun i ↦ z i x) P`. The existing `SchwartzMap.smulLeftCLM ℂ h` takes the given `ψ : SchwartzMap X ℂ` to a bundled Schwartz function. `SchwartzMap.smulLeftCLM_apply_apply` with the certificate identifies its value with `h x • ψ x`, which is multiplication in ℂ. The definition has an explicit zero fallback. Unfolding it alone cannot justify that value identity.
3. At each x the public T28 contract is applied with the functions `fun i y ↦ z i y` and the derivatives `z`. For each index, `(z i).hasFDerivAt` provides that same real CLM at x. The second factor has its actual derivative by `(ψ.differentiableAt (x := x)).hasFDerivAt`. The complex commutative product rule `HasFDerivAt.mul` gives `h x • Dψ + ψ x • Dh`, in the displayed order. Both summands are real-linear maps on X with complex values. Function extensionality applied to the identity at **all** points transports this derivative to the same returned Schwartz function. A value equality only at x would be insufficient.
4. The three caller classes match the operation. For empty ι, evaluation is constant and the finite derivative sum is zero. X can be infinite dimensional or incomplete. The fixed real-linear coordinates may include conjugation. There are no parameter-uniform estimates or physical Gaussian operator/domain claims. The supplied ψ makes the check independent of ThirdBatch08's vacuum construction and original Correction's Gaussian/Hermite realization.

The core API files below are pinned to Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Raw source identity and selected declaration/header lines were checked. The 3,117-module total includes these API files. The closure traversal checked imports and byte identities, without claiming a semantic audit of each proof.

| Source | Relevant lines or role | Bytes | Git blob |
| --- | --- | ---: | --- |
| `Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean` | 125, 729, 735, 740 | 58406 | `1735ccf92ca2bf835aa699a19c5be7bdd7c598ef` |
| `Mathlib/Analysis/Distribution/TemperateGrowth.lean` | 38, 114, 193, 277, 291 | 26666 | `950b843327d83986651e2d4967a07f2ddea8a8da` |
| `Mathlib/Algebra/MvPolynomial/Basic.lean` | 384–388 | 41680 | `41581a91eb4057e8e08dd2a4f3b8f29276b058e3` |
| `Mathlib/Algebra/MvPolynomial/Eval.lean` | 255, 271, 275, 286, 289 | 34072 | `a989da1d27f92162de80a26a05f8554146de6d76` |
| `Mathlib/Analysis/Calculus/FDeriv/Linear.lean` | 57 | 4472 | `f0f78fdab141575c21f16a99dc2d1f88a62674dd` |
| `Mathlib/Analysis/Calculus/FDeriv/Basic.lean` | 396 | 44688 | `751d5886dd05b2b4fec8c64bf87f1bbd1859c7b5` |
| `Mathlib/Analysis/Calculus/FDeriv/Mul.lean` | 206–208 | 36453 | `08c4f1637f4bdd20fbbdc2a2ad066b96a4f41152` |
| `Mathlib/Algebra/MvPolynomial/PDeriv.lean` | 9 (import), formal derivatives | 7037 | `5b1bf107a8eeb749d4435ffe64151aa8cc1ad335` |
| `Mathlib/Analysis/Complex/Basic.lean` | complex normed algebra and real CLMs | 27253 | `715a26a47ce2ed5ed78ce6fef11fcc25e1063700` |

Earlier duplicate checks covered all 8,624 fixed Mathlib sources for the temperate-growth name, all 3,782 globalEmbedding sources under `src/`, exact matching bodies for all 1,558 entries ending in .lean in the b0fb project source index, 35 canonical c281 third-batch entries, and source copies for later third batches. Of the 775 then-restored Issue 1 comments through 7463159527, the explicit growth-term match was ThirdBatch08's standard real Gaussian claim 7462299636. Its witness uses a particular real Japanese-bracket multiplier. The 783-comment/current-path publication check is the coordinator's separate observation. No existing claim or source is modified by this review.
