# M4: actual polynomial evaluation and the sphere Hardy unitary

This subgraph is frozen before implementation, following the read-only
`POLYNOMIAL_SPHERE_DRAFT.md`. The latest inspected main is
`44cbd33f690da29e857d2129bd506921b178a64b`; all 912 foreign source/configuration
entries match their published Git blobs, and all 241 existing B04 files
match the prior published prefix. Issue claims were checked through
`7443426286`. No other producer was found for this actual sphere L²
identification. B03's Hilbert exterior/tensor and original window 6's
index/parity/real-pencil work retain their ownership.

Fix `hm : 0 < m`. Use the same `ComplexUnitSphere m`, the same M2
`complexSphereProbability hm`, and the same N2 `polynomialHardy m`.
The polynomial source is the actual `KoszulPolynomial m`, with its
algebraic module structure and no newly chosen norm.

| Node and owned file | Exact output | Dependencies and owner |
| --- | --- | --- |
| M4a `PolynomialSphereEvaluation.lean` | The continuous coordinate functions, actual polynomial evaluation algebra homomorphism, its monomial formula, and the same evaluation in L² | M2 actual measure; M3 actual monomial definition; Mathlib `MvPolynomial.aeval`, `ContinuousMap.toLp`; original reuse agent |
| M4b `PolynomialSphereGram.lean` | Equality of actual polynomial L² inner products and N2 coefficient inner products; norm equality; injectivity | M4a + M3 Gram theorem + N2 monomial coefficient formula; original proof agent |
| M4c `SphereHardyUnitary.lean` | Actual closed polynomial-image subspace, dense polynomial map, and a complex linear isometry equivalence to the coefficient Hardy space with forward/inverse polynomial formulas | M4a + M4b + N2 density + Mathlib `LinearEquiv.extendOfIsometry`; root |

The original independent reviewer checks all three files and all public
axiom targets. No new agent, tensor model, completion construction or
external dependency is introduced.

## M4a: actual evaluation maps

Seven public targets are fixed:

```lean
sphereCoordinate (m : ℕ) (j : Fin m) : C(ComplexUnitSphere m, ℂ)
sphereCoordinate_apply {m : ℕ} (j : Fin m) (u : ComplexUnitSphere m) :
  sphereCoordinate m j u = u.val j
spherePolynomialContinuous (m : ℕ) :
  KoszulPolynomial m →ₐ[ℂ] C(ComplexUnitSphere m, ℂ)
spherePolynomialContinuous_monomial {m : ℕ} (α : Fin m →₀ ℕ) (c : ℂ)
    (u : ComplexUnitSphere m) :
  spherePolynomialContinuous m (MvPolynomial.monomial α c) u =
    c * complexMonomial (hardyExponentEquiv m α) u.val
spherePolynomialLp {m : ℕ} (hm : 0 < m) :
  KoszulPolynomial m →ₗ[ℂ] MeasureTheory.Lp ℂ 2 (complexSphereProbability hm)
spherePolynomialLp_apply {m : ℕ} (hm : 0 < m) (p : KoszulPolynomial m) :
  spherePolynomialLp hm p = ContinuousMap.toLp 2 (complexSphereProbability hm) ℂ
    (spherePolynomialContinuous m p)
spherePolynomialLp_coeFn {m : ℕ} (hm : 0 < m) (p : KoszulPolynomial m) :
  (spherePolynomialLp hm p : ComplexUnitSphere m → ℂ) =ᵐ[complexSphereProbability hm]
    spherePolynomialContinuous m p
```

Define the algebra map by `MvPolynomial.aeval (sphereCoordinate m)` and
the L² map by composing it with the actual `ContinuousMap.toLp` linear
map. The first four targets allow `m = 0`, with its empty sphere. The
L² targets explicitly use the positive-dimensional M2 probability.
The monomial formula uses `aeval_monomial` and `Finsupp.prod_fintype`.
No scalar-valued pointwise function is silently substituted for an L²
equivalence class; the last target gives the exact almost-everywhere relation.

## M4b: Gram equality, norm, and faithfulness

For all actual polynomials `p q`, prove

```lean
spherePolynomialLp_inner (hm : 0 < m) (p q : KoszulPolynomial m) :
  inner ℂ (spherePolynomialLp hm p) (spherePolynomialLp hm q) =
    inner ℂ (polynomialHardy m p) (polynomialHardy m q)
spherePolynomialLp_norm (hm : 0 < m) (p : KoszulPolynomial m) :
  ‖spherePolynomialLp hm p‖ = ‖polynomialHardy m p‖
spherePolynomialLp_injective (hm : 0 < m) : Function.Injective (spherePolynomialLp hm)
```

`ContinuousMap.inner_toLp` uses the order `g u * conj (f u)`, precisely
the M3 Gram convention. For monomials with left coefficient `c` and right
coefficient `d`, both sides give `d * star c * (hardyMonomialNorm a)^2`
when their exponents agree, and zero otherwise. Use the actual N2
`lp.single` formula and `lp.inner_single_left`. Double
`MvPolynomial.induction_on'` then extends to arbitrary polynomials by
additivity. Equal self-inner products give the norm equality; N2's
injectivity gives faithfulness. Inner-product or norm preservation is a
proved conclusion, not an assumption supplied to these declarations.

## M4c: actual closed sphere Hardy subspace and its unitary

Seven public targets are fixed:

1. `sphereHardySubmodule hm` is `(spherePolynomialLp hm).range.topologicalClosure`
   in the same ambient L² space.
2. `SphereHardySpace hm` is the actual subtype of that submodule, with the
   inherited norm and inner product. Completeness comes from the existing
   `Submodule.topologicalClosure.completeSpace` instance.
3. `sphereHardyPolynomialMap hm` is `spherePolynomialLp hm` codomain-restricted
   to that submodule using its true range witnesses.
4. `sphereHardyPolynomialMap_denseRange hm` follows from the inclusion of a
   range into its closure and the actual surjective range factorization.
5. `sphereHardyCoefficientUnitary hm : SphereHardySpace hm ≃ₗᵢ[ℂ] HardySpace m`
   is `(LinearEquiv.refl ℂ (KoszulPolynomial m)).extendOfIsometry`, using
   the previous density, N2 density, and M4b's exact norm equality.
6. `sphereHardyCoefficientUnitary_polynomial hm p` evaluates that unitary
   at `sphereHardyPolynomialMap hm p` to `polynomialHardy m p`.
7. `sphereHardyCoefficientUnitary_symm_polynomial hm p` gives its inverse
   at the same coefficient vector as the original sphere polynomial image.

Only the actual polynomial-image closure is claimed dense in itself.
No density in the whole ambient sphere L² space is asserted. The unitary
is constructed for the same measure and normalization throughout; it is
not a free Hilbert-space isomorphism chosen from abstract dimensions.

Coordinate multiplication on the full closed subspace, Toeplitz compression
and norm estimates, Hilbert Koszul harmonic exactness, equivariant index and
the global embedding theorem remain separate subsequent obligations.
M4 production sources are excluded from the frozen M2/M3/K5 verification
scope and require their own strict, combined and native axiom evidence.
