# T8-D: standard real Gaussian in Schwartz space

This complementary leaf is registered in [Issue 1 comment 7462299636](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7462299636), whose complete body was read back unchanged. Intake main is `4cf05a90b5303225678aab59af1731264893980e`, tree `8c32c93c73498619136a4e4f8743cacc3858f36d`. The complete root and CriticalEmbedding trees have 13 and 30 entries. The existing ThirdBatch08 subtree `d439ae869131e4dd104ebc20f32395cb997ea809` is unchanged. All 96 changed files in the five commits since `621e2f0496b338654b7cadf9d2e280243748096a` are documentation or recorded validation inputs and outputs; no canonical Lean source changed. The consecutive ownership review covers 723 comments through `7462258481`. No applicable AGENTS.md or claims directory exists at these ancestors.

Only `CriticalEmbedding/ThirdBatch08/GaussianVacuum.lean` and its anonymous `GaussianVacuumChecks.lean` are proposed production paths. The following plan refines the existing Correction Q01.04–05 dependency graph. Root controls, the original graph, other owners, package pins and all A/B/C source files keep their existing definitions and scopes. Exactly the original three direct agents continue, with no descendants or additional teams.

At publication of this phase-one packet the D production Lean bodies and native executions both number zero. Implementation starts only after this plan, the reuse review and the independent review are published on main and fully read back. The leaf does not close Q01 or the main theorem.

## Frozen sole public interface

```lean
namespace CriticalEmbedding.ThirdBatch08

theorem exists_schwartz_gaussian
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ G : SchwartzMap E ℝ, ∀ x : E, G x = Real.exp (-(‖x‖ ^ 2) / 2)

end CriticalEmbedding.ThirdBatch08
```

The single witness has value one at the origin and includes smoothness and all weighted Fréchet derivative bounds. The real inner product supplies the required normed real space. The statement holds in dimension zero and requires no finite-dimensionality, completeness or proper metric space assumption.

## Source and dependencies

The manuscript is `yang-wc25/global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 2643–2658 and 2660–2679. Upon whitening, the real Gaussian part at m=1, with its scalar normalization removed, is the function in this header. This leaf supplies a concrete Schwartz multiplier for the Gaussian analysis at Q01.04–05. The physical chirp, normalization/Jacobian, arbitrary positive matrix, signed carrier, two coupled rows, Hermite basis and Schwartz inverse remain with their registered owners.

The internal dependencies are D1→D2→D3 and (D3,D4)→D5. The proposed theorem exports only the result of D5. Intermediate estimates and maps remain private.

| Step | Proof obligation and existing inputs |
| --- | --- |
| D1 | For u=|x|, `Real.pow_div_factorial_le_exp` gives uⁿ≤n! exp(u). The inequality (u−1)²≥0 gives u−x²/2≤1/2. Multiply by exp(−x²/2) to obtain |x|ⁿexp(−x²/2)≤n!exp(1/2), for every natural n and real x. |
| D2 | For P∈ℤ[X], bound |x|ᵏ·|aeval x P|·exp(−x²/2) uniformly in x. Apply `Polynomial.induction_on'`. At the monomial aXᵐ, use |a| times the D1 bound at k+m. At a sum, add the two bounds by the triangle inequality. |
| D3 | Construct the one-dimensional g₁(x)=exp(−x²/2) using the fields `toFun`, `smooth'`, and `decay'` of `SchwartzMap`. Smoothness follows by composition. In the decay field convert ‖iteratedFDeriv ℝ n g₁ x‖ to ‖iteratedDeriv n g₁ x‖ and then to the norm of the n-fold iterate of deriv. The exact Hermite identity gives (−1)ⁿ(aeval x (hermite n))exp(−x²/2). D2 with P=hermite n provides the required bound. |
| D4 | Set u(x)=(1+‖x‖²)^(1/2). Apply `Function.hasTemperateGrowth_one_add_norm_sq_rpow E (1/2 : ℝ)`. Independently, u=√(1+‖x‖²)≥‖x‖≥0. This supplies the separate input-growth witness k=1 and C=1, valid on the whole of E. |
| D5 | Apply `SchwartzMap.compCLM ℝ` to u and g₁, then multiply the resulting map by exp(1/2). Its value is exp(1/2)exp(−(1+‖x‖²)/2)=exp(−‖x‖²/2), using u(x)²=1+‖x‖². The existing composition operator supplies every weighted derivative bound on E. |

## Pinned API check

Read from a checkout whose `git rev-parse HEAD` is `56a005855ea17e0b0958f73ec801ae140b0a1679`. Paths below start in `Mathlib/`. The hashes identify the actual file contents.

| Path and line | API | Git blob |
| --- | --- | --- |
| Analysis/Complex/Exponential.lean:258 | `Real.pow_div_factorial_le_exp` for x≥0 and n:ℕ | `3a772ecf1e240f311ddc2e295106acc12098d08a` |
| Algebra/Polynomial/Basic.lean:943 | `Polynomial.induction_on'` has addition and arbitrary monomial cases | `fefb2b894e2fd6016650f45f4fbe55800f38ef74` |
| RingTheory/Polynomial/Hermite/Basic.lean:48 | `Polynomial.hermite n : Polynomial ℤ` | `82dc6c0255decc97eb4a84a8fcd8b6225505a81f` |
| RingTheory/Polynomial/Hermite/Gaussian.lean:38 | `Polynomial.deriv_gaussian_eq_hermite_mul_gaussian` for the exact half-square exponential | `54dc34b2d488645ca05046c303261d9517807238` |
| Analysis/Calculus/IteratedDeriv/Defs.lean:250,312 | `norm_iteratedFDeriv_eq_norm_iteratedDeriv`, `iteratedDeriv_eq_iterate` | `c4a6f2057249bc1c4d80cc0a04a130ca73daf4da` |
| Analysis/Distribution/SchwartzSpace/Basic.lean:75,909,965 | `SchwartzMap`, `SchwartzMap.compCLM`, `SchwartzMap.compCLM_apply` | `1735ccf92ca2bf835aa699a19c5be7bdd7c598ef` |
| Analysis/Distribution/TemperateGrowth.lean:327 | `Function.hasTemperateGrowth_one_add_norm_sq_rpow` on any real inner-product space, for all real exponents | `950b843327d83986651e2d4967a07f2ddea8a8da` |
| Analysis/SpecialFunctions/Pow/Real.lean:990 | `Real.sqrt_eq_rpow` | `97c12aed7085a7fc77727567d87e508064b49a18` |
| Analysis/Real/Sqrt.lean:177,257 | `Real.sq_sqrt`, `Real.le_sqrt_of_sq_le` | `a38cafe76a6bd18c19a323bc8d5d8d50801c9c29` |

At the pinned source `compCLM` takes the explicit scalar argument 𝕜, a map g:D→E′ with `g.HasTemperateGrowth`, and `∃ (k : ℕ) (C : ℝ), ∀ x, ‖x‖ ≤ C * (1 + ‖g x‖)^k`. It returns a continuous linear map from SchwartzMap E′ F to SchwartzMap D F. Instantiate D=E and E′=F=𝕜=ℝ. The reverse norm-growth condition is an inequality, independent of topological properness.

## Verification

Check the producer under the frozen Lean 4.35.0 toolchain, the exact Mathlib pin and strict warnings. Compile an independent consumer against its actual olean. The consumer should instantiate E=ℝ, verify G(0)=1 and G(1)=exp(−1/2) for the same witness, and specialize the bundled decay field at actual orders. Include a zero-dimensional real inner-product space to test the signature. Run the explicit Lake targets, the project root gate, the frozen-type check, and `#print axioms` on the theorem. Record commands, source hashes, exits and all reported transitive axioms. This phase-one publication supplies no new Lean source, compiler result or theorem-closure claim. The actual default Lake entry only defines the target proposition; its success does not certify Theorem 1.
