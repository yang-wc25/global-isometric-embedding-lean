# Wick coordinates for finite Hermite polynomials

This plan proposes five statements about one complex-linear change of polynomial basis. The coefficient field is ℂ, the coordinate index `ι` is any `Fintype`, and the empty index type is included. The source variables represent commuting formal creators. The target carries the physical polynomial realization used by Correction, with creation `polynomialCreation i P = X i * P - pderiv i P`. Both are represented by `MvPolynomial ι ℂ`.

Original #8 owns Q01.04c–g, including Q01.04f's general unitary occupation representation, Q01.05g's rotated primitive, and Q01.05p's finite two-row right inverse. Its second checkpoint publishes the finite inverse in diagonal coordinates. B08 independently identifies the Gaussian unitary representation as active #8 work. This proposed B10 support leaf supplies the fixed Wick basis change before any matrix enters. The published audit and the all-page Issue #1 read at `f4314ecd4a9bc2d461dcf3fb2d6040f71d27ec9a` (292 comments through 7443569602) show no separate claim or existing statement for these five matrix-independent declarations. This document records a design; its signatures have not been compiled. [Original blueprint, Q01.04c–g](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f4314ecd4a9bc2d461dcf3fb2d6040f71d27ec9a/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L48) · [Original #8 checkpoint](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7424610664) · [B08 ownership record](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7440952697)

## Public interface

Both proposed modules use namespace `CriticalEmbedding.NewBatch10`, with `CriticalEmbedding.Correction.Phase1`, `MvPolynomial`, and the `BigOperators` scope open. All declarations share `{ι : Type*} [Fintype ι]`. The first file constructs the actual linear equivalence and evaluates it on a monomial; the second uses that evaluation on the two genuine ladder operators.

### HermiteWickCoordinates.lean — definitions and reuse agent

~~~lean
noncomputable def hermiteWickEquiv :
    MvPolynomial ι ℂ ≃ₗ[ℂ] MvPolynomial ι ℂ

theorem hermiteWickEquiv_monomial (a : ι →₀ ℕ) :
    hermiteWickEquiv (ι := ι) (monomial a (1 : ℂ)) =
      (∏ j, hermiteFactorialNormalizer (a j)) •
        tensorHermiteMode (fun j ↦ a j)

theorem hermiteWickEquiv_mem_restrictTotalDegree_iff
    (D : ℕ) (P : MvPolynomial ι ℂ) :
    hermiteWickEquiv (ι := ι) P ∈ restrictTotalDegree ι ℂ D ↔
      P ∈ restrictTotalDegree ι ℂ D
~~~

### HermiteWickOperators.lean — theorem proof agent

~~~lean
theorem hermiteWickEquiv_X_mul (i : ι) (P : MvPolynomial ι ℂ) :
    hermiteWickEquiv (ι := ι) (X i * P) =
      polynomialCreation i (hermiteWickEquiv (ι := ι) P)

theorem pderiv_hermiteWickEquiv (i : ι) (P : MvPolynomial ι ℂ) :
    pderiv i (hermiteWickEquiv (ι := ι) P) =
      hermiteWickEquiv (ι := ι) (pderiv i P)
~~~

For an occupation `a` the coefficient is \(q(a)=\prod_j\sqrt{a_j!}\). Correction's `tensorHermiteMode` already divides by this product; multiplying by \(q(a)\) gives the unnormalized raised vacuum associated to the ordinary monomial. Its nonvanishing makes a change of basis possible. For empty `ι` the product is one and the monomial vacuum maps to the constant one. In any available coordinate, \(W(z_i)=X_i\) and \(W(z_i^2)=X_i^2-1\). This example rules out both an algebra homomorphism and preservation of the usual homogeneous degree-two subspace. Every cumulative total-degree cutoff is preserved in both directions. Creation can take an input of degree \(D\) to degree \(D+1\), so both ladder statements quantify over the whole polynomial module.

## Dependencies and proof obligations

| Output | Existing inputs | New obligation |
| --- | --- | --- |
| `hermiteWickEquiv` | Correction `tensorHermiteMode_linearIndependent` and `tensorHermiteMode_span_totalDegree`. Mathlib `MvPolynomial.basisMonomials`, `mem_restrictTotalDegree`, `Finsupp.equivFunOnFinite`, `Module.Basis.mk`, `Module.Basis.unitsSMul`, `Module.Basis.equiv`. | For each polynomial use its own total degree to obtain spanning by all Hermite modes. Scale their basis by units with value \(q(a)\) and identify its indices with finitely supported monomial exponents. |
| `hermiteWickEquiv_monomial` | The same equivalence, `MvPolynomial.coe_basisMonomials`, `Module.Basis.equiv_apply`, `Module.Basis.unitsSMul_apply`. | Evaluate this equivalence with the reindexed exponent and explicit product \(q(a)\). |
| `hermiteWickEquiv_mem_restrictTotalDegree_iff` | The monomial evaluation, `MvPolynomial.restrictSupport_eq_span` and `tensorHermiteMode_span_totalDegree`. | Identify the images of both cutoff spans. Remove the nonzero scaling on each generator, yielding the two-way membership result. |
| `hermiteWickEquiv_X_mul` | The monomial evaluation, `polynomialCreation_tensorHermiteMode`, `MvPolynomial.monomial_single_add`. | Compare the changed-coordinate factorial coefficient, then extend from monomials by complex linearity. |
| `pderiv_hermiteWickEquiv` | The monomial evaluation, `pderiv_tensorHermiteMode_vacuum`, `pderiv_tensorHermiteMode_succ`, `MvPolynomial.pderiv_monomial`. | Treat exponent zero and positive exponent explicitly; compare the coefficient \(a_i\) with the product of the two square-root steps, then extend by complex linearity. |

Both files can derive elementary coefficient identities from the exposed `hermiteFactorialNormalizer` and `hermiteStepCoeff`. The original helper names `normalizer_pos`, `normalizer_step` and `step_sq` are private. Internal facts about normalization or a chosen basis are implementation details. The public surface consists of the five declarations above.

At the fixed main revision, `HermiteOccupationSynthesis.lean` has blob `3086dedc99d6922791072b3aff84003d2a5c5465`, `HermiteTensorSpan.lean` has `f11cf3ae388e1ef00ea08d93e01d54b50f7c9bbc` and `HermiteTensorOperators.lean` has `972c396545b51ce58463900d81ced40fb84d9fe6`. The Mathlib pin is `56a005855ea17e0b0958f73ec801ae140b0a1679`. The normal-ordering convention and the finite diagonal inverse are already present in the original Correction modules. [Normalization](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f4314ecd4a9bc2d461dcf3fb2d6040f71d27ec9a/CriticalEmbedding/Correction/Phase1/HermiteOccupationSynthesis.lean) · [Cutoff spans](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f4314ecd4a9bc2d461dcf3fb2d6040f71d27ec9a/CriticalEmbedding/Correction/Phase1/HermiteTensorSpan.lean) · [Actual ladders](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f4314ecd4a9bc2d461dcf3fb2d6040f71d27ec9a/CriticalEmbedding/Correction/Phase1/HermiteTensorOperators.lean)

## Connection to original #8

The intended consumer may transport a symbolic creator rotation through \(W\). For the owner's index convention \(\sum_{i,j}Z_{ij}C_jA_i\), the one-excitation matrix is \(Z^t\). If \(Z=U\Lambda U^*\), an intertwiner from diagonal modes to original modes therefore has creator columns \(\overline U\) and annihilator columns \(U\). This convention was checked on a single excitation and independently against the two original row formulas. The work assigned by this plan ends at the matrix-independent polynomial coordinates. The general rotation, its unitary grade norms, spectrum, Gaussian/Schwartz completion and full right inverses belong to the original Correction group.


## Registration

The five signatures above were frozen as Git blob `1b0f31efd12ab6d39cdb318063ae40d297b89e16` and independently reviewed before [Issue registration 7443636223](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7443636223). A final claim read covered 294 comments through 7443624618 at the same main revision. The original three agents retain their roles. Source implementation starts only after that registration; no compilation success is asserted by this plan. `HermiteWickChecks.lean` belongs to the independent auditor and will query the exact five declarations without adding a public theorem.
