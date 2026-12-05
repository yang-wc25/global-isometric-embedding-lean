# Follow-up graph: degree control and uniform radial sublevels

Frozen before code on 2026-12-05, after synchronizing main
`221eb7596850b2416b6cf672b6581335b1846b23` and reviewing all 303 Issue 1
comments through `7443752243`. The 70 new foreign blobs were matched to
their immutable Git blob IDs. No owned path, public coordination file,
root entry point, Lake configuration or dependency pin changed upstream.
The global DAG is still a draft; this is the explicit local auxiliary DAG.

## Boundaries and owners

| Node | New production file | Exact dependencies | Existing direct owner |
|---|---|---|---|
| C6 | BivariateSpecializationDegree.lean | C5 actual partialEvalBivariate, Mathlib natDegree_map_le, natDegree_finSuccEquiv, degreeOf_coeff_finSuccEquiv, degreeOf_le_totalDegree | definitions_reuse |
| C7 | UniformRadialSublevel.lean | C6, C5 same-coefficient and same-value identities, published C3 volume_bivariate_polynomial_sublevel_le | proof |
| audit | ChecksRadial.lean, RADIAL_AUDIT.md | exact types, coefficient order, zero/trivial and tail edge cases | independent_audit |

Only these paths under `CriticalEmbedding/NewBatch07/Sublevel/` are new.
The three existing direct agents remain the whole team; only the root runs
the shared compiler queue. No shared API, global DAG or dependency pin is
edited. Original Q02 retains actual determinant/frame/polynomial and Hessian
identities; B01 retains actual ordinary host/guard production.

## C6: degree bounds for the actual specialized polynomial

Namespace `CriticalEmbedding.NewBatch07.Sublevel`.

```lean
theorem partialEvalBivariate_natDegrees_le_totalDegree
    {R S : Type*} [CommSemiring R] [CommSemiring S] {k : ℕ}
    (Q : MvPolynomial (Fin (k + 2)) R) (φ : R →+* S) (v : Fin k → S) :
    (partialEvalBivariate Q φ v).natDegree ≤ Q.totalDegree ∧
      ∀ j, ((partialEvalBivariate Q φ v).coeff j).natDegree ≤ Q.totalDegree
```

The outer polynomial is original variable 0 (y), and each coefficient
polynomial is original variable 1 (x). Use actual map degree bounds; no
injectivity of φ, field, nontriviality or nonzero-polynomial premise is
allowed. For the inner bound, `degreeOf_coeff_finSuccEquiv` controls the
remaining first variable by original variable 1. Both sides retain the
same Q, φ and v. The zero polynomial and a trivial coefficient semiring
are included without special assumptions.

## C7: one coefficient floor, every remaining coordinate

```lean
theorem volume_partialEvalBivariate_sublevel_le_uniform
    {k n i j : ℕ} {Rx Ry c : ℝ}
    (Q : MvPolynomial (Fin (k + 2)) ℝ)
    (hdeg : Q.totalDegree ≤ n) (hij : j + i = n) (hn : 0 < n)
    (hRx : 0 < Rx) (hRy : 0 < Ry) (hc : 0 < c)
    (hcoeff : c ≤ |((partialEvalBivariate Q (RingHom.id ℝ)
      (0 : Fin k → ℝ)).coeff j).coeff i|) :
    ∀ v : Fin k → ℝ, ∀ t : ℝ, 0 ≤ t →
      (volume.prod volume)
        {z : ℝ × ℝ | z ∈ Icc (-Rx) Rx ×ˢ Icc (-Ry) Ry ∧
          |MvPolynomial.eval (Fin.cons z.2 (Fin.cons z.1 v)) Q| ≤ t} ≤
        ENNReal.ofReal
          ((bivariateCoefficientLengthConstant n Rx Ry / c) ^
            (((2 * n : ℕ) : ℝ)⁻¹) * t ^ (((2 * n : ℕ) : ℝ)⁻¹))
```

C6 supplies both degree bounds for each actual specialization. C5, with
`hdeg` rewritten by `hij`, carries the selected coefficient floor from
zero tail to every v. C3 gives the area estimate; C5's actual evaluation
identity rewrites its set exactly. The coefficient indices must stay outer
j, inner i, and the physical variable vector must stay y, x, v.

The same positive c and rectangle are fixed before all v and t. No tail
compactness, boundedness, measurability or independence premise is needed
for this fiber estimate. It does not assert finite joint measure over an
unbounded tail domain. Positive n is explicit; n=0 requires the separate
constant-polynomial cutoff and is not included by an inverse-exponent trick.

## Independent boundary audit

Use a nonzero asymmetric polynomial to detect a coordinate swap, a trivial
coefficient semiring and a zero polynomial for C6, and an actual polynomial
with a changing lower-order tail term but fixed top coefficient for C7.
Retain the counterexample Q=X0^j X1^i X2 when the total-degree budget is
omitted. Total degree includes every variable in Fin(k+2); if angular
parameters are variables, their degrees count too. A separate frozen
coefficient specialization is required for the paper's radial polynomial.

The existing 119 declarations remain the published boundary until all new
sources, independent consumers, full Lake gate and native axiom queries
actually pass. No elapsed queue time, printed query from a failed file or
root proposition build is counted as proof completion.
