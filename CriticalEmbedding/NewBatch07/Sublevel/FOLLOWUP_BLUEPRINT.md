# Follow-up graph: actual ordinary area and polynomial specialization

Baseline: main cbe58c89cdbd7a95fc9e9820a1951bf76a8c25e6.
All 284 Issue 1 comments through 7443469029 were reviewed; 194 newly
changed foreign blobs were synchronized exactly. Existing own paths,
public root, Lake and dependency pins were unchanged. New code remains
only under CriticalEmbedding/NewBatch07/Sublevel.

## Fixed boundaries and owners

| Node | File | Dependencies | Implementer |
|---|---|---|---|
| HD4a/b | OrdinaryHostMeasure.lean | published B01 ActualHosts.OrdinaryImmersion, HD3 actual compact image comparison | existing definitions_reuse |
| C4a/b | TopCoefficient.lean | MvPolynomial totalDegree_coeff_finSuccEquiv_add_le, totalDegree_eq_zero_iff_eq_C | existing proof |
| C5a–d | BivariateSpecialization.lean | two actual finSuccEquiv maps, eval₂Hom, C4, existing Polynomial map/eval identities | root |
| audit | ChecksBridge.lean and BRIDGE_AUDIT.md | complete types, axioms, outer/inner coordinate orientation, real geometry boundary | existing independent_audit |

No new agents or compilers. These three production sources and the new
check file are excluded from the fixed 111 and pending 119-declaration
packets. B01 retains AH9/AH12/AH13 graph selection, germs, compact guards
and original quadratic estimates. Original Q02.04 retains the actual
determinant, physical frame, polynomial representation, degree proof and
Hessian identity. No probability distribution is replaced.

## HD4: exactly the original ordinary chart

Use the original H,S,hfirst,row,col,seed,hH,hH' arguments, in the order
of B01's `ordinaryImmersionChart_split_derivative`. Retain its real
normed spaces E,F and k,r. Add only Borel structures for E,F and finite
dimensionality of F, which makes the actual model
`Z = RectPivotData k 2 2 × F` finite dimensional. Keep
`open scoped Matrix.Norms.Frobenius` so the original chart instances agree.

The arguments after those original data are
`(μ : Measure Z) [Measure.IsAddHaarMeasure μ]`,
`(K : Set Z) (hK : IsCompact K)`, and
`(hKS : K ⊆ (ordinaryImmersionChart H S hfirst row col seed).source)`.

The first public theorem is
`ordinaryImmersionChart_hausdorff_bounds`. Write the actual maps
`e = ordinaryImmersionChart H S hfirst row col seed`,
`σ u = (e u).val`, and `Ψ = ordinaryImmersionRead H row col`.
Its conclusion is precisely

```lean
∃ C D : ℝ≥0, 0 < C ∧ 0 < D ∧
  (μ.restrict K).map σ ≤ (C : ℝ≥0∞) •
    (Measure.hausdorffMeasure (Module.finrank ℝ Z : ℝ) : Measure E).restrict (σ '' K) ∧
  (Measure.hausdorffMeasure (Module.finrank ℝ Z : ℝ) : Measure E).restrict (σ '' K) ≤
    (D : ℝ≥0∞) • (μ.restrict K).map σ
```

`ordinaryImmersionChart_weighted_hausdorff_bound` adds
`(ρ : Z → ℝ≥0) (hρ : ContinuousOn ρ K)` and concludes the same
one-sided comparison for
`((μ.restrict K).withDensity (fun u => (ρ u : ℝ≥0∞))).map σ`.

The C¹ germs and guarded left-inverse identity are outputs of the real
B01 producer, not extra inputs. For the forward map use analyticity at
every source point, then `AnalyticOnNhd.contDiffOn` on the actual open
source, avoiding an unnecessary completeness assumption on E. The inverse
readout targets finite-dimensional Z, so its analytic germ yields C¹
directly. The actual eventual identity gives Ψ(σ u)=u at each guarded u.
Call HD3 for these same maps and K. No new chart, host or compact guard is
chosen, and no measure is placed on the rank subtype itself.

## C4: two selected degrees exhaust the total degree

Namespace `CriticalEmbedding.NewBatch07.Sublevel`.

```lean
theorem two_coeff_eq_C_of_totalDegree_le
    {R : Type*} [CommSemiring R] {k : ℕ}
    (Q : MvPolynomial (Fin (k+2)) R) (j i : ℕ)
    (hdeg : Q.totalDegree ≤ j+i) :
    let H := (MvPolynomial.finSuccEquiv R (k+1) Q).coeff j
    let B := (MvPolynomial.finSuccEquiv R k H).coeff i
    B = MvPolynomial.C (B.coeff 0)
```

`two_coeff_eval₂_eq_of_totalDegree_le` uses the same arguments,
then `{S : Type*} [CommSemiring S] (φ : R →+* S)
(u v : Fin k → S)`, and concludes with the same H,B
`B.eval₂ φ u = B.eval₂ φ v`.

If the selected B is zero the claim is immediate. Otherwise both relevant
coefficients are nonzero, so two uses of Mathlib's actual coefficient degree
bound give totalDegree B+i+j≤totalDegree Q≤i+j. Hence B has total degree
zero and is its actual constant coefficient. No homogeneity, field,
nontriviality, char-zero or geometric assumptions are needed. The same φ is
essential in the second statement.

## C5: actual bivariate partial evaluation, with fixed orientation

For R,S commutative semirings, Q as above, φ:R→+*S and v:Fin k→S, define
the noncomputable public `partialEvalBivariate Q φ v` by

```lean
let O := MvPolynomial.finSuccEquiv R (k+1) Q
let P := O.map (MvPolynomial.finSuccEquiv R k).toRingHom
P.map (Polynomial.mapRingHom (MvPolynomial.eval₂Hom φ v))
```

The result is `Polynomial (Polynomial S)`. Original variable 0 is the
outer vertical variable y; original variable 1 is the inner horizontal x.
This agrees with the existing C3 convention: coefficient indices are
outer j, then inner i. It differs from the unpermuted
`Polynomial.Bivariate.equivMvPolynomial` variable order.

Public theorems:

1. `eval_partialEvalBivariate`: for all x,y:S,
   `((partialEvalBivariate Q φ v).map (Polynomial.evalRingHom x)).eval y
     = Q.eval₂ φ (Fin.cons y (Fin.cons x v))`.
2. `coeff_partialEvalBivariate`: for every j,i,
   `((partialEvalBivariate Q φ v).coeff j).coeff i
     = ((MvPolynomial.finSuccEquiv R k
         ((MvPolynomial.finSuccEquiv R (k+1) Q).coeff j)).coeff i).eval₂ φ v`.
3. `coeff_partialEvalBivariate_eq_of_totalDegree_le`: if
   `Q.totalDegree ≤ j+i`, then for all u,v:Fin k→S the two actual
   `(coeff j).coeff i` values of `partialEvalBivariate Q φ u`
   and `partialEvalBivariate Q φ v` agree.

Reuse Polynomial coefficient-map and bivariate evaluation identities;
a private one-variable peeling identity may be proved with
MvPolynomial.ringHom_ext on C and X. Do not re-prove general polynomial
evaluation or rename the original determinant.

## Independent edge cases

Check k=0, j=i=0, degree smaller than j+i, zero polynomial and trivial
coefficient semirings without new hypotheses. If the degree bound is omitted,
Q=X0^j X1^i X2 retains its last variable and refutes specialization
invariance. For a real asymmetric polynomial, verify the difference between
outer2/inner1 and outer1/inner2 so an accidental coordinate swap fails.

HD4 uses the actual source of the same e and the same σ''K. It neither
asserts material-uniform constants nor identifies the paper's preselected
coordinate sampling density with normalized Hausdorff area. All observed
compiler failures and every remaining actual geometric obligation remain
explicitly recorded.
