# Arbitrary polynomial coefficients and large fibers

Status: local auxiliary graph fixed before implementation, 2026-12-05.
Claim: Issue #1 comment 7442297154, against main
`a249026dce380858371e56fe2700fc467569c6f2` and the first 207 comments.
The original Q02.04 and P05.02.c owners retain the actual determinant,
Hessian coefficient, sampling, scale choices and mixed-event constructions.
All files below remain in `CriticalEmbedding/NewBatch07/Sublevel/`.

The source is the fixed manuscript commit
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX 2885–2889.
The manuscript needs a bound on an arbitrary monomial coefficient, not merely
the leading divided difference. A lower bound for one coefficient does not
give a lower bound for a derivative throughout a whole interval.

## Reuse and module boundaries

| Node | Module / owner | Inputs and actual output | Predecessors |
| --- | --- | --- | --- |
| C1 | `CoefficientInterpolation.lean` / definitions-reuse | For a real polynomial of degree at most `n`, `n+1` separated bounded nodes where its actual values are small bound every actual coefficient. | Mathlib `Lagrange.eval_iterate_derivative_eq_sum`, `Polynomial.coeff_iterate_derivative`; existing `pow_le_abs_node_product`; finite sum/product bounds |
| C2L | `CoefficientSublevel.lean` / root | A positive lower bound `L` for the outer length of a set of actual small values gives a bound on `L^n * abs (p.coeff k)`. | C1, published `exists_separated_nodes_of_length_le` |
| C2P | `CoefficientSublevel.lean` / root | A positive coefficient floor gives an actual outer-measure power bound for the polynomial's sublevel set in a bounded interval. | C2L, ENNReal/real-power algebra |
| F1 | `LargeFibers.lean` / proof | A positive lower bound for the measure of the same measurable set in a bounded rectangle gives quantitatively many fibers with quantitatively positive measure. | Mathlib `Measure.prod_apply`, `measurable_measure_prodMk_left`, lintegral inequalities |
| C3N | `BivariateCoefficientSublevel.lean` / root | Two successive applications of C1 to the same nested polynomial, allowing different vertical nodes at each horizontal node. | C1, `Polynomial.coeff_map`, `Polynomial.natDegree_map_le` |
| C3M | `BivariateCoefficientSublevel.lean` / root | Two successive applications of C2L and F1 give a measure bound with exponent `1/(2*n)` from one coefficient of the same nested polynomial. | C2L, F1, actual polynomial continuity/measurability |

Independent review checks the exact hypotheses, zero cases, same-polynomial
identities and all kernel axiom closures. Only root runs the single shared
compilation queue. No uncompiled source is a verified result.

## C1: fixed signature

The main signature uses `p : Polynomial ℝ`, `n k : ℕ`, `R δ t : ℝ`,
`p.natDegree ≤ n`, `x : Fin (n+1) → ℝ`, `0 < δ`, `0 ≤ R`, `0 ≤ t`,
`Pairwise (fun i j => δ ≤ |x i - x j|)`, `∀ i, |x i| ≤ R`, and
`∀ i, |p.eval (x i)| ≤ t`. Its conclusion is

```lean
|p.coeff k| ≤ (n + 1 : ℝ) * t * (1 + R)^n / δ^n
```

The coefficient index is arbitrary: for `n < k` the actual coefficient is
zero. Positive separation implies node injectivity, so no sorted nodes or
additional injectivity premise is needed. At `k ≤ n`, evaluate the existing
Lagrange derivative formula at zero, identify and cancel `k!`, bound its
denominator using the published node-product lemma, and bound the elementary
symmetric sum by the full nonnegative expansion `(1+R)^n`.

This includes `n=0`, `t=0` and `R=0`; no proof may divide by `t` or `R`.
For `R=0` and `n>0` the separated-node hypotheses themselves are inconsistent.
The bound uses the nodes' absolute location, not just the window's width:
translating `x-M` shows why width alone cannot bound its constant coefficient.

## C2: fixed length-to-coefficient interface

For any `S : Set ℝ`, no measurability hypothesis, assume `L>0`,
`ENNReal.ofReal L ≤ volume S`, and every `x ∈ S` satisfies
`|x|≤R` and `|p.eval x|≤t`. With the same degree and nonnegativity hypotheses,
the desired multiplied conclusion is

```lean
L^n * |p.coeff k| ≤
  (n + 1 : ℝ) * (2 * (n : ℝ) + 2)^n * (1 + R)^n * t
```

Use the published spacing `L/(2*n+2)` and C1 directly. This formulation
includes `n=0` and `t=0`. A variant for `L=0` is only unconditional when
`0<n`; for `n=0` a zero lower length says nothing about the polynomial.

For the power-bound consumer retain `0<n`, `c>0`, `c≤|p.coeff k|` and
actual sublevel membership. Treat zero measure and `t=0` explicitly; use
the bounded interval to establish finite outer measure before taking `toReal`.
The degree-zero case instead has an empty sublevel set when `t<c`.

## F1: fixed measure-theoretic interface

Let `μ : Measure Y`, `ν : Measure X`, with `[SFinite ν]`, and
`S ⊆ B ×ˢ I`. Assume `MeasurableSet S`, positive reals `W,H,L`,
`μ B ≤ ofReal W`, `ν I ≤ ofReal H`, and `ofReal L ≤ (μ.prod ν) S`.
The actual large-fiber set is

```lean
G = {y | ENNReal.ofReal (L / (2*W)) ≤ ν (Prod.mk y ⁻¹' S)}
```

Prove `MeasurableSet G`, `G ⊆ B`, and
`ENNReal.ofReal (L / (2*H)) ≤ μ G`. The same-set fiber inequality is in
the definition of `G`. Do not assume independent coordinates inside `S`,
rectangular fibers, or a measurable choice of interpolation nodes. The
bounding sets `B,I` need not themselves be measurable if the stated outer
measure bounds suffice for the lintegral argument.

## C3: preserve one polynomial in both variables

Use `B : Polynomial (Polynomial ℝ)`, with the outer variable the vertical
coordinate. For fixed horizontal `r`, its vertical polynomial is
`B.map (Polynomial.evalRingHom r)`. Thus its `j`th coefficient is exactly
`(B.coeff j).eval r`. Require `B.natDegree ≤ n` and, for the selected `j`,
`(B.coeff j).natDegree ≤ n`; no stronger all-coefficient condition is needed.

For the finite-node interface, allow `s : Fin(n+1) → Fin(n+1) → ℝ`:
vertical interpolation nodes may depend on the horizontal node. Separate
positive spacings and nonnegative radii are allowed for the two coordinates.
Apply C1 first to each actual vertical polynomial and then to `B.coeff j`.

For the measure interface, use the actual set in a positive-radius rectangle
where the nested evaluation is at most `t≥0` in absolute value. F1 and C2L
yield a bound of the form

```text
L^(2*n) * abs ((B.coeff j).coeff i) ≤ D(n,Rx,Ry) * t
```

for every positive lower bound `L` on its area. The constant is explicitly
constructed from the two C2L constants and the rectangle side bounds. With
`n>0` and a positive floor on that same coefficient, take the `1/(2*n)`
power to obtain the actual area bound. No assertion about the paper's
`p_z`, `h`, `varrho`, Hessian floor, or label distributions is part of this
general auxiliary theorem.
