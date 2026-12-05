# Polynomial coefficients in the Hardy shift model

The fixed manuscript is `global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 1675–1689 and 1740–1762. The object to construct is the complex-linear insertion of actual polynomials into the Hardy coefficient space, extended on the right by the actual algebraic exterior factor. This plan records proposed Lean signatures before implementation. The manuscript's evaluation of the Gaussian integral, identification with the sphere-measure Hardy space, and completed Hilbert tensor product are separate analytic edges.

## Existing owners and imports

The full Issue 1 inventory examined for this plan contained 187 comments through `7442018865`. At project revision `d75ef15b3be1ffb308fd2a1b7c8320c2634090d1`, original window 6's `SignedPencils/P02` factorial estimates concern real-pencil determinants. Its Hardy compact-commutator interfaces do not construct a monomial coefficient insertion. B03's `CompactParametrix` contains the one-sided Fredholm and projected kernel/cokernel results. Its CP13 and CP14 claims concern the finite exterior character and the Hilbert adjoint of the exterior operators respectively. The present extension uses the algebraic identity on `ExteriorFiber m`, with no new Hilbert coordinates or matrices for that factor.

Within B04, import `HardyModel` for `HardyIndex`, `HardySpace`, `degree`, `raise`, `shiftWeight`, `hardyShift` and `hardyShift_single`. Import `PolynomialKoszul` for `KoszulPolynomial`, `ExteriorFiber`, `PolynomialKoszulSpace`, `polynomialKoszulDelta` and its tensor formula. The scalar normalization was calculated in `KoszulAudit.md`; that document has no executable producer for it. K3's homogeneous projections need no change.

## N1. The positive normalization and coordinate recurrence

Take `m : ℕ` with `hm : 0 < m`. Write `a : HardyIndex m`, `k := degree a` and `t := m - 1`. Define `hardyMonomialNorm a : ℝ` as the nonnegative square root of

    ((∏ i, (a i).factorial : ℕ) : ℝ) * (t.factorial : ℝ) /
      ((k + t).factorial : ℝ).

The subtraction is confined to `m - 1`. For positive dimension the exponent in the denominator equals the manuscript's `k + m - 1`. In the proposed API the definition is total, positivity holds for every dimension, and a supplied `j : Fin m` itself implies `0 < m` in the recursion.

    hardyMonomialNorm_pos (a : HardyIndex m) : 0 < hardyMonomialNorm a
    hardyMonomialNorm_zero (m : ℕ) : hardyMonomialNorm (0 : HardyIndex m) = 1
    hardyMonomialNorm_raise (j : Fin m) (a : HardyIndex m) :
      hardyMonomialNorm (raise j a) = shiftWeight j a * hardyMonomialNorm a

First prove the factorial product at `raise j a` is `(a j + 1) * ∏ i, (a i).factorial` in ℕ. Isolate factor `j` in both finite products with `Finset.mul_prod_erase`, use `raise_same` and `Nat.factorial_succ` there, and use `Finset.prod_congr` and `raise_other` on the remaining indices. Also `degree_raise` and `m - 1 + 1 = m` give the denominator multiplier `k + m`. Cast the natural product identity to ℝ, use strictly positive factorials and `k+m>0` to simplify division, then take square roots using `Real.sqrt_mul`. No division by `k` occurs. At `m=1, a=0` all factors equal one.

## N2. An injective linear map with finite support

Use `e := Finsupp.equivFunOnFinite : (Fin m →₀ ℕ) ≃ HardyIndex m`. For `α : Fin m →₀ ℕ`, register the two conversions `e (α + Finsupp.single j 1) = raise j (e α)` and `degree (e α) = α.sum (fun _ n => n)`. Pointwise addition and `equivFunOnFinite_single` prove the first, and `Finsupp.sum_fintype` proves the second.

    polynomialHardy (m : ℕ) : KoszulPolynomial m →ₗ[ℂ] HardySpace m
    polynomialHardy_apply (p : KoszulPolynomial m) (a : HardyIndex m) :
      polynomialHardy m p a = (hardyMonomialNorm a : ℂ) * p.coeff (e.symm a)
    polynomialHardy_support (p : KoszulPolynomial m) :
      Function.support (fun a => polynomialHardy m p a) = e '' (p.support : Set _)
    polynomialHardy_injective (m : ℕ) : Function.Injective (polynomialHardy m)
    polynomialHardy_monomial (α : Fin m →₀ ℕ) (c : ℂ) :
      polynomialHardy m (MvPolynomial.monomial α c) =
        lp.single 2 (e α) ((hardyMonomialNorm (e α) : ℂ) * c)
    polynomialHardy_X_mul (j : Fin m) (p : KoszulPolynomial m) :
      polynomialHardy m (MvPolynomial.X j * p) = hardyShift j (polynomialHardy m p)

Define the coefficient family above directly. Its support is the image of the finite polynomial support because every `hardyMonomialNorm a` is nonzero. Package this family in `lp` using `memℓp_zero_iff` and `Memℓp.of_exponent_ge` from exponent zero to two. The additivity and ℂ-linearity laws follow pointwise from coefficient addition and scalar multiplication. Apply `MvPolynomial.ext` and cancel the nonzero factor for injectivity. The single-vector rule follows from `coeff_monomial`. For coordinate multiplication use `MvPolynomial.induction_on'`, `MvPolynomial.monomial_add_single` with exponent one, N1's recurrence, and `hardyShift_single`.

## N3. Tensor insertion and intertwining

The codomain here is the **algebraic tensor product** `HardySpace m ⊗[ℂ] ExteriorFiber m`. Set `J := (polynomialHardy m).rTensor (ExteriorFiber m)`, and define `D := ∑ j, TensorProduct.map (hardyShift j).toLinearMap (exteriorContract j)` on this codomain. Reuse the existing K2 `polynomialKoszulDelta m` on the source.

    polynomialHardyTensor (m : ℕ) :
      PolynomialKoszulSpace m →ₗ[ℂ] (HardySpace m ⊗[ℂ] ExteriorFiber m)
    polynomialHardyTensor_tmul (p : KoszulPolynomial m) (ω : ExteriorFiber m) :
      J (p ⊗ₜ[ℂ] ω) = polynomialHardy m p ⊗ₜ[ℂ] ω
    polynomialHardyTensor_injective (m : ℕ) : Function.Injective J
    polynomialHardyTensor_delta (m : ℕ) :
      J.comp (polynomialKoszulDelta m) = D.comp J

The injection follows by tensoring over the field ℂ. Check the operator equality on pure tensors using `TensorProduct.ext'`, `polynomialKoszulDelta_tmul`, `polynomialHardy_X_mul`, and `TensorProduct.map_tmul`. Its domain includes the whole algebraic polynomial complex. Each polynomial input remains supported in finitely many Hardy coordinates, including after tensoring and finite addition.

The dependency order is N1 → N2 → N3, with K2 also feeding N3. A later degreewise analysis can use N2 to transport the polynomial derivative to `(k+m-1) S_j^*` on homogeneous degree `k`. This requires its own proof, including the zero-coordinate branch. The adjoint and harmonic-kernel arguments on a completed Hilbert space remain downstream.

## Pinned Mathlib declarations

All paths below are relative to `Mathlib/` at `56a005855ea17e0b0958f73ec801ae140b0a1679`.

| Role | Source and declarations |
| --- | --- |
| Factorials and positive real roots | `Data/Nat/Factorial/Basic.lean` — `Nat.factorial_succ`, `Nat.factorial_pos`, `Nat.factorial_ne_zero`. `Algebra/Order/BigOperators/GroupWithZero/Finset.lean` — `Finset.prod_pos`. `Analysis/Real/Sqrt.lean` — `Real.sqrt_pos`, `Real.sqrt_mul`. |
| Finite products and exponent conversion | `Algebra/BigOperators/Group/Finset/Basic.lean` — `Finset.mul_prod_erase`, `Finset.prod_congr`. `Data/Finsupp/Defs.lean` and `Data/Finsupp/Single.lean` — `Finsupp.equivFunOnFinite`, `Finsupp.equivFunOnFinite_single`. `Algebra/BigOperators/Finsupp/Basic.lean` — the additive partner `Finsupp.sum_fintype` of `prod_fintype`, already used in K2. |
| Polynomial coefficients and multiplication | `Algebra/MvPolynomial/Basic.lean` — `MvPolynomial.mem_support_iff`, `MvPolynomial.coeff_monomial`, `MvPolynomial.coeff_smul`, `MvPolynomial.monomial_add_single`, `MvPolynomial.induction_on'`, `MvPolynomial.ext`. Apply the simp rule for coefficient addition, since its former explicit alias is deprecated in the pin. |
| Finite support inside ℓ² | `Analysis/Normed/Lp/lpSpace.lean` — `memℓp_zero_iff`, `Memℓp.of_exponent_ge`, `lp.ext`, `lp.single_apply`. |
| Algebraic tensor | `LinearAlgebra/TensorProduct/Map.lean` — `LinearMap.rTensor`, `LinearMap.rTensor_tmul`, `TensorProduct.map_tmul`. `RingTheory/Flat/Basic.lean` — `Module.Flat.rTensor_preserves_injective_linearMap`. |

## Density of the polynomial image

Issue 1 comment `7442196394` adds `polynomialHardy_denseRange` to N2. Each normalized
coordinate line has an explicit monomial preimage. Finite sums of such vectors
therefore lie in the range linear subspace, and the canonical finite coordinate
sums converge in the norm of complex ℓ² by `lp.hasSum_single`. This gives density
in the existing Hardy coefficient space without specifying a norm on the domain.
