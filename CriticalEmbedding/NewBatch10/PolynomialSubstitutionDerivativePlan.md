# Partial differentiation after multivariate polynomial substitution

The proposed leaf supplies the symbolic chain rule needed before transporting a change of creator variables through Wick coordinates. It concerns the existing operations `MvPolynomial.bind₁` and `MvPolynomial.pderiv` over a commutative semiring. This is a proposed signature. No source, compilation result, or new Issue claim accompanies this plan.

## One proposed declaration

Suggested file `CriticalEmbedding/NewBatch10/PolynomialSubstitutionDerivative.lean`, namespace `CriticalEmbedding.NewBatch10`. With `MvPolynomial` and the `BigOperators` scope open, the complete proposed public interface is

~~~lean
theorem pderiv_bind₁ {R σ τ : Type*} [CommSemiring R] [Fintype σ]
    (f : σ → MvPolynomial τ R) (k : τ) (P : MvPolynomial σ R) :
    pderiv k (bind₁ f P) =
      ∑ j, pderiv k (f j) * bind₁ f (pderiv j P)
~~~

Here `P` has source indices `σ`. For each `j : σ` the polynomial `f j` has target indices `τ`, and `k : τ` differentiates the substituted polynomial and each substituted generator. Every term of the equality lies in `MvPolynomial τ R`. The two occurrences of `bind₁ f` are the same algebra homomorphism, so all source derivatives are evaluated using the same substitution.

The displayed sum over all source variables uses `[Fintype σ]`. When `σ` is empty the source polynomial is constant, hence both sides vanish. The target index type `τ` is arbitrary and may be infinite. If `τ` is empty the statement has no `k` to test. Mathlib defines `pderiv` over `[CommSemiring R]` using an internal classical equality decision. Neither decidable equality nor nonemptiness is an additional public premise. The formula requires no field structure, characteristic-zero condition, inner product or unitary matrix.

## Dependency order

| Step | Fixed input | Result for this leaf |
| --- | --- | --- |
| 1. Substitution and differentiation | `MvPolynomial.bind₁` is `aeval` on a polynomial family, by `aeval_eq_bind₁`. Use `bind₁_C_right` and `bind₁_X_right`, linearity of `pderiv`, and `pderiv_C`, `pderiv_X`, `pderiv_mul`. | The calculation on constants and individual source generators, with the Kronecker term supplied by `pderiv_X`. |
| 2. Polynomial induction | `MvPolynomial.induction_on` has exactly the cases `C`, `add` and `mul_X`. Addition distributes through the finite sum. In the last case differentiate `bind₁ f P * f i`, use the induction hypothesis, and split the derivative of `P * X i` on the right. | The sum of Kronecker terms gives `pderiv k (f i) * bind₁ f P`, and the remaining terms give `f i * pderiv k (bind₁ f P)`. Commutativity and distributivity suffice. |
| 3. Consumer | Original Correction can insert its own complex linear forms for `f` and use `hermiteWickEquiv_X_mul` and `pderiv_hermiteWickEquiv` from B10 T9. | The same substitution then has the derivative formula required to transport the actual annihilator. The matrix identities, degree-wise unitary representation and physical curl remain with the original owner. |

One candidate validation after registration would exercise the theorem with an empty source and with the substitution \(X_0\mapsto X_0X_1,\ X_1\mapsto X_1^2\), for which both summands can contribute. These are potential anonymous checks on the single stated declaration.

## Reuse review

The Mathlib pin is `56a005855ea17e0b0958f73ec801ae140b0a1679`. Its `Algebra/MvPolynomial/Monad.lean` and `PDeriv.lean` have Git blobs `17e3d01068efc276074ac8e95ee06a5b0e62cb25` and `5b1bf107a8eeb749d4435ffe64151aa8cc1ad335`. They supply the operations and elementary equations above. `pderiv_map` changes coefficients and `pderiv_rename` handles an injective variable rename. `aeval_sumElim_pderiv_inl` retains one block of variables and evaluates the other block at constants. These special cases do not state the arbitrary-generator formula. [Substitution](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/MvPolynomial/Monad.lean#L67) · [Partial derivatives and special substitutions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/MvPolynomial/PDeriv.lean#L149) · [Polynomial induction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/MvPolynomial/Basic.lean#L384)

`MvPolynomial.derivation_ext` determines two existing derivations on the *same* scalar action by their generators. `mkDerivationEquiv` parametrizes such derivations. A proof using these APIs must first give the target the source action through `bind₁ f` and identify the corresponding explicit sum. `Derivation.comp_aeval_eq` and `Derivation.apply_aeval_eq` evaluate a derivative on a **univariate** polynomial. The extension-presentation theorem `comp_jacobian_eq_jacobian_smul_jacobian` computes a determinant for composable presentations. The search of the pinned Mathlib and the global export found no direct declaration with the proposed general multivariate formula. If a directly consumable public statement is located before implementation, the handoff should cite it and omit the proposed new declaration. [Multivariate derivations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/MvPolynomial/Derivation.lean#L81) · [Univariate evaluation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Polynomial/Derivation.lean#L147)

The independent reuse check also examined Kähler differentials. `KaehlerDifferential.mvPolynomialBasis_repr_apply` identifies one coordinate of the universal differential with `pderiv`. Naturality via `KaehlerDifferential.map_D` still requires an algebra structure for the substitution and a finite basis expansion, and uses commutative rings. Neither result supplies the displayed commutative-semiring statement as a direct application. [Pinned Kähler basis](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Kaehler/Polynomial.lean#L81)

## Consumer and ownership

For original #8's diagonal-to-original convention, substitute \(f_j=\sum_l\overline{U_{lj}}X_l\) on the **formal** polynomial module. The proposed equality reads \(\partial_k(\sigma_U P)=\sum_j\overline{U_{kj}}\,\sigma_U(\partial_jP)\). Combining it with the owner's unitary column relations yields the reverse-oriented annihilator intertwining. No evaluation at complex coordinates of the real physical variable is involved. The Wick equivalence handles the subsequent passage to physical Hermite polynomials. [Wick handoff](HermiteWickHandoff.md)

The all-page read of Issue #1 through comment `7444316172` (337 comments) and the published tree at `3e63b49e978619294777fbfe4bb9a4aef6423f16` showed the original Q01.04f ownership of the full unitary representation, B04's existing Koszul polynomial derivatives, and B10's earlier matrix-independent Wick leaf. We found no registered or published generic `pderiv k (bind₁ f P)` chain rule. The proposed package contains one symbolic identity. Original #8 retains its unitary specialization, \(\Gamma(U)\), rotations in the Gaussian representation, spectral conjugation and the physical two-row inverse. [Original Q01.04f](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/3e63b49e978619294777fbfe4bb9a4aef6423f16/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L51) · [B08 ownership record](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7440952697) · [B10 Wick scope](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7443636223).

## Registration and pinned imports

**Current status — registered, pending first strict compilation.** Original plan blob `ca072773ffe0b7c385d856738ff1744801f34550` records the proposal above. On 2026-12-05, B10 registered the exact single declaration and the independent check file in Issue #1 comment `7444361655`, after reviewing 342 prior comments through `7444352324` and synchronizing 1,346 external source, documentation, and control entries at `239525aa85eddb4a3c1dcd0d220c53b2c5295433`. The registered signature is reproduced above without changes. The earlier Wick package is published at `3e63b49e978619294777fbfe4bb9a4aef6423f16`; T10 uses Mathlib directly. [T10 registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7444361655) · [Wick source release](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/3e63b49e978619294777fbfe4bb9a4aef6423f16)

The two definition modules are the minimal direct imports for using both existing operations without a broader umbrella import:

~~~lean
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.PDeriv
~~~

At the fixed Mathlib revision, `Monad` publicly imports `Variables` and `PDeriv` publicly imports `Derivation` and `Equiv`. Neither publicly reexports the other. Both reach `Algebra.MvPolynomial.Basic`, which supplies `induction_on`. The project pins Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. [Manifest](../../lake-manifest.json) · [Toolchain](../../lean-toolchain)

| Module | Upstream source Git blob | Precompiled public `.olean` at registration check |
| --- | --- | --- |
| `Mathlib.Algebra.MvPolynomial.PDeriv` | `5b1bf107a8eeb749d4435ffe64151aa8cc1ad335` | Present in the B10 checkout, 134,288 bytes, SHA-256 `2b060f511e99065bad8676149bb1810838fe28fd5b339b0441ab13551b3d96b8`. |
| `Mathlib.Algebra.MvPolynomial.Monad` | `17e3d01068efc276074ac8e95ee06a5b0e62cb25` | Absent in the B10 checkout at inspection. A donor checkout at `/workspace/scratch/b3e2c98215a8/repo/.lake/packages/mathlib` has the same manifest revision and byte-identical source. Its artifact under `.lake/build/lib/lean/Mathlib/Algebra/MvPolynomial/Monad.olean` is 206,232 bytes, SHA-256 `9e1d0f587428a8fa504dffc0914ef0b3bcced3ea144b74a31531e258a1a949a3`. |

The artifact inspection was read-only. It verifies availability of dependencies, not elaboration of `pderiv_bind₁`. Correction #8's representation and its unitary-specific conclusions retain the ownership recorded above.
