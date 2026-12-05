# A rectangular transpose identity for Correction #8 to review

Correction #8 owns the occupation rotation, its degree-wise unitarity and the preservation of the grade norms. The existing handoff specifically assigns bilinearity with conjugation, the generator induction and the degree-block extension to #8. The rectangular identity below exposes the part of that induction that uses only commutative-semiring arithmetic. Its implementation would overlap the proof already handed to #8, so the choice of whether to factor it out belongs to that team. This proposal reserves no node or declaration name. It contains an uncompiled signature and adds zero entries to the verified count. [Correction Q01.04f](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/799d5b714f471e911dccd84754a02b352d8ce600/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L51) · [Existing handoff, line 32](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/799d5b714f471e911dccd84754a02b352d8ce600/CriticalEmbedding/NewBatch10/HermiteSubstitutionHandoff.md#L32)

## Candidate Lean signature

The source indices are \(\iota\), the target indices are \(\kappa\), and the same coefficient \(A_{ij}\) occurs in both linear forms. A statement header for review, with an illustrative local name, follows.

```lean
open MvPolynomial
open scoped BigOperators

theorem factorialCoeffPairing_bind₁_transpose {R ι κ : Type*}
    [CommSemiring R] [Fintype ι] [Fintype κ]
    (A : ι → κ → R) (P : MvPolynomial ι R) (Q : MvPolynomial κ R) :
    let f : ι → MvPolynomial κ R := fun i ↦ ∑ j : κ, C (A i j) * X j
    let g : κ → MvPolynomial ι R := fun j ↦ ∑ i : ι, C (A i j) * X i
    (bind₁ f P).coeff.sum (fun a c ↦
      c * ((∏ j : κ, (a j).factorial : ℕ) : R) * Q.coeff a) =
    P.coeff.sum (fun a c ↦
      c * ((∏ i : ι, (a i).factorial : ℕ) : R) * (bind₁ g Q).coeff a)
```

Write \(w_\alpha=\prod_j\alpha_j!\), \(B\) for the displayed coefficient sum, \(S_A=\mathtt{bind₁}\, f\) and \(S_{A^{\mathsf T}}=\mathtt{bind₁}\, g\). Checking \(P=X_i,\ Q=Y_j\) gives \(A_{ij}\) on both sides. This fixes the direction of the transpose before any use of adjoints on complex vector spaces.

## Proof at the level of polynomials

To obtain bilinearity once for each index type, take the family of linear functionals \(\alpha\mapsto (w_\alpha:R)\,\bullet\,\mathtt{MvPolynomial.lcoeff}\ R\ \alpha\). Apply `Finsupp.linearCombination R` to this family with values in the polynomial dual, then precompose with `(AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap`. Evaluation at \(P,Q\), followed by `Finsupp.linearCombination_apply` and scalar associativity, gives the displayed sum. Only `P.coeff.support` is summed over. The type of all multi-indices may be infinite. The two linear maps transport additions, scalar multiples and finite sums in either slot. This construction can stay local to an owner's proof. [Finite linear combination](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean#L54-L60) · [Coefficient equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/MonoidAlgebra/Module.lean#L68-L73) · [Coefficient functional](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/MvPolynomial/Basic.lean#L562-L568)

Use `MvPolynomial.induction_on` in the first polynomial \(P\), with motive **for every target polynomial \(Q\)**. [Polynomial induction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/MvPolynomial/Basic.lean#L378-L388)

1. **Constants.** `bind₁_C_right` and `MvPolynomial.sum_C` give \(B(Cc,Q)=c\,Q(0)\) since \(w_0=1\). Every \(g_j(0)=0\). Thus `MvPolynomial.aeval_bind₁` evaluated at the zero assignment and `MvPolynomial.aeval_zero` identify \((S_{A^{\mathsf T}}Q)(0)=Q(0)\), including when \(Q\) itself has a nonzero constant term. [Sum of a constant](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/MvPolynomial/Basic.lean#L273-L281) · [Substitution under evaluation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/MvPolynomial/Monad.lean#L250-L259) · [Evaluation at zero](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/MvPolynomial/Eval.lean#L667-L674)
2. **Addition.** Use `map_add` for \(S_A\) and linearity in the first slot on both sides. Apply both induction hypotheses to the same \(Q\).
3. **Multiplication by \(X_i\).** The recursor supplies \(P X_i\). Commute this to \(X_i P\), distribute \(f_i S_A P\) over its finite sum, and use `MvPolynomial.C_mul'` to treat each \(C(A_{ij})\) as a scalar. T11 shifts each \(Y_j\) onto \(Q\). Applying the induction hypothesis at \(\partial_j Q\) gives
   \[
   B_\kappa(S_A(X_iP),Q)
     =\sum_j A_{ij} B_\kappa(S_AP,\partial_j Q)
     =B_\iota\!\left(P,\sum_j C(A_{ij}) S_{A^{\mathsf T}}(\partial_jQ)\right).
   \]
   Here \(\partial_i g_j=C(A_{ij})\) by `map_sum`, `pderiv_C_mul` and the diagonal value of \(\partial_iX_l\). In Lean the finite sum can be reduced with `Finset.sum_eq_single_of_mem i (Finset.mem_univ i)`, `pderiv_X_self` and `pderiv_X_of_ne`. T10 applied to **\(g\)** identifies the second argument with \(\partial_i(S_{A^{\mathsf T}}Q)\). Apply T11 in reverse to obtain \(B_\iota(X_iP,S_{A^{\mathsf T}}Q)\). [Verified T11 shift](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/799d5b714f471e911dccd84754a02b352d8ce600/CriticalEmbedding/NewBatch10/PolynomialFactorialPairing.lean#L39-L47) · [Verified T10 chain rule](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/799d5b714f471e911dccd84754a02b352d8ce600/CriticalEmbedding/NewBatch10/PolynomialSubstitutionDerivative.lean#L16-L22) · [Derivative of a generator and a scalar multiple](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/MvPolynomial/PDeriv.lean#L97-L119)

## Checks of the scope

* Over \(\mathbb N\), take one source variable, two target variables, the row \(A=(2,3)\), \(P=X^2\) and \(Q=Y_0Y_1\). The \(Y_0Y_1\) coefficient of \((2Y_0+3Y_1)^2\) is \(12\). Transposed substitution sends \(Q\) to \(6X^2\), and \(2!\cdot6=12\). Both the mixed coefficient and the factorial are tested.
* With empty source indices \(P\) is constant and \(g_j=0\). With empty target indices \(Q\) is constant and \(f_i=0\). In either case the expression equals \(P(0)Q(0)\). For the zero semiring it is zero. In positive characteristic some \(w_\alpha\) vanish. The argument only multiplies by these weights, so the equality survives degeneracy.
* The zero constant term of each linear form is essential. Over \(\mathbb N\) in one variable, translating \(X\mapsto X+1\) in both slots and taking \(P=1,\ Q=X\) gives left side \(0\), right side \(1\).

For the complex application #8 would still introduce coefficient conjugation in the correct slot, apply the unitary matrix identities in the chosen convention, identify finite polynomial degrees with its occupation spaces, and obtain its grade and physical conclusions. The point for owner review is whether the rectangle is a desirable intermediate statement in that existing proof. [Original occupation and finite-inverse contracts](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/799d5b714f471e911dccd84754a02b352d8ce600/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L51-L61)
