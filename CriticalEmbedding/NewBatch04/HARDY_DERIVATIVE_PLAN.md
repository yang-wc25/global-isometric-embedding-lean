# K7. The polynomial derivative and the actual Hardy adjoint

The manuscript uses the polynomial operator
$s = \sum_j \partial_{z_j}\otimes(e_j\wedge\cdot)$ to contract the homogeneous
Koszul complex at lines 1753–1761 of the fixed TeX source. The weighted shift
at lines 1681–1689 acts on normalized Hardy monomials. K7 relates the actual
partial derivative on an ordinary monomial to the adjoint of that same shift.
This plan precedes the implementation of `HardyDerivative.lean`.

## Single public declaration

```lean
theorem polynomialHardy_pderiv_monomial {m : ℕ} (j : Fin m) (α : Fin m →₀ ℕ) (c : ℂ) :
    polynomialHardy m (MvPolynomial.pderiv j (MvPolynomial.monomial α c)) =
      ((degree (hardyExponentEquiv m α) + (m - 1) : ℕ) : ℂ) •
        (hardyShift j).adjoint (polynomialHardy m (MvPolynomial.monomial α c))
```

The scalar depends on the degree of the input monomial. A coordinate `j : Fin m`
itself gives `0 < m`. The statement includes arbitrary complex coefficients,
the zero exponent, and the one-dimensional case.

## Dependencies and coefficient calculation

The single module import `CriticalEmbedding.NewBatch04.PolynomialHardy`
provides N2's actual coefficient map, N1's normalization, the Hardy shift
and its adjoint, and the polynomial differentiation API via `PolynomialKoszul`.
The pinned Mathlib declaration `MvPolynomial.pderiv_monomial` gives exponent
`α - Finsupp.single j 1` and coefficient `c * (α j : ℂ)`.
The zero-coordinate and raised-coordinate computations use distinct
established adjoint formulas.

1. When `α j = 0`, the derivative is the zero polynomial.
   `polynomialHardy_monomial` identifies the input vector with the single
   at `a := hardyExponentEquiv m α`. The identity `a j = α j` follows
   from `Finsupp.equivFunOnFinite`. Apply `hardyShift_adjoint_single_zero`.
   This argument also covers the constant monomial in dimension one,
   where the displayed degree scalar can be zero.
2. When `α j ≠ 0`, put `β := α - Finsupp.single j 1` and
   `b := hardyExponentEquiv m β`. Mathlib's
   `Finsupp.sub_add_single_one_cancel` gives
   `β + Finsupp.single j 1 = α`. By `hardyExponentEquiv_add_single`,
   `a = raise j b`. Thus `α j = b j + 1` by `raise_same` and
   `degree a = degree b + 1` by `degree_raise`.
3. Write `w := shiftWeight j b`, `N := hardyMonomialNorm b`.
   `hardyMonomialNorm_raise` gives the input normalization `w * N`.
   By `hardyShift_adjoint_single_raise`, the second side is a single
   at `b` with complex coefficient `t * w * (w * N * c)`,
   where `t = degree b + m = degree a + (m - 1)`.
   The first side has coefficient `N * (c * (b j + 1))`.
4. The definition `shiftWeight` and `Real.sq_sqrt` give
   `((degree b : ℝ) + m) * w ^ 2 = (b j : ℝ) + 1`.
   The denominator is positive because `j : Fin m`.
   Cast this real identity to ℂ, collect scalar factors, and use
   `lp.single_smul` and N2's `polynomialHardy_monomial`
   to identify the two vectors. Cancellation uses only the proved
   positive denominator.

The polynomial homotopy and its tensor-level identification on homogeneous
forms are subsequent consumers. The derivative in this statement acts only
on the specified polynomial input. Once registration is confirmed, verify
the implementation with strict Lean, an explicit Lake build, and a native
`#print axioms` query for this one public declaration.

The source commit is `60a95780c6dbbfca98a43b67b6837965cf17ff1d` in
`yang-wc25/global-isometric-embedding`. The TeX blob is
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The cited Mathlib API is
pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`.
