# Reuse decision: physical directions and existing polarization inputs

This is a source and mathematical handoff within the current AH40 attempt. It creates **no new claim or public theorem**. The original roles reviewed whether a separate operator-norm-to-diagonal-witness producer was needed and retained the existing route.

## The actual paper route already supplies the witness

The fixed manuscript, lines 2865–2874, and B03's [SCHUR_JET_REUSE_HANDOFF.md](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/c6953b1cf3c0248e4258628adcf4c069f5687f1d/CriticalEmbedding/CompactParametrix/SCHUR_JET_REUSE_HANDOFF.md), blob `d9dba84279119d30ccd55710e54aa996f2f1257e`, lines 16–24, use one full determinant frame and an ordinary Schur direction. Their identity is

```
D²p(u)[d,d] = 2 g(u) det(DS(u) d).
```

With the actual physical direction satisfying `DS(u)d = I₂`, a positive bound `|g(u)| ≥ a` and a positive common bound `‖d‖ ≤ M`, the input to AH40 is directly `b = 2*a` and that same `M`, for `Q(v)=D²p(u)[v,v]`. This does not require a detour through the Hessian's operator norm.

If `d=R(I₂)` and `R` maps into the physical covector space, an operator bound `‖R‖≤L` in the stated Frobenius matrix norm bounds `‖d‖` by `sqrt(2)*L`; take an explicitly positive common upper bound for use as `M`. If the lift lands in angular coordinates, first apply the actual map `v ↦ e(0,v)` and include its norm in the physical bound. The existence, uniformity and exact full-determinant identity remain original P05.02.a obligations.

The Taylor radial coefficient may use `(1/2)*D²p(u)[v,v]`. Applying AH40 to that half-Hessian form halves the physical lower reading; alternatively one transports the threshold explicitly after applying it to the full Hessian. Q02.04 owns that precise coefficient identification. This factor is not removed by calling the generic estimate.

## Existing norm interfaces if another caller actually needs them

The published [Installation/NativeResidualNorm.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/c6953b1cf3c0248e4258628adcf4c069f5687f1d/CriticalEmbedding/Installation/NativeResidualNorm.lean), blob `2464c250cf9372a3b51fb829b91928cf21e4eff0`, lines 23–39, already exports `CriticalEmbedding.Installation.norm_symmetric_bilinear_le_of_diagonal`. On a real inner-product space, without completeness or finite-dimensionality assumptions, a symmetric continuous bilinear form bounded by `C*‖v‖²` on the diagonal has operator norm at most `C`. Its implementation uses the actual parallelogram law. An arbitrary normed model must not acquire an inner-product instance incompatible with its existing norm merely to call this theorem.

For a general real normed model, fixed Mathlib already has the two basic tools:

| API | Pinned file and blob | Actual contract |
|---|---|---|
| `ContinuousLinearMap.exists_lt_apply_of_lt_opNorm` | `Mathlib/Analysis/Normed/Operator/NNNorm.lean`, `00757824d7161f1ff39fdb7016a772ce528f82b8`, lines 183–188 | `r < ‖f‖` gives `∃ x, ‖x‖ < 1 ∧ r < ‖f x‖`. |
| `LinearMap.BilinForm.IsSymm.polarization` | `Mathlib/LinearAlgebra/BilinearForm/Properties.lean`, `138524f44254b4561fd289056cca708f2593974c`, lines 134–143 | The actual symmetric bilinear value is `(q(x+y)-q(x)-q(y))/2`. |
| `ContinuousLinearMap.opNorm_le_of_unit_norm` | `Mathlib/Analysis/Normed/Operator/Basic.lean`, `ffedd6397bdf56958e879e88d3866be44fc7ea2e`, lines 303–312 | A nonnegative uniform bound on vectors of norm one bounds the operator norm. |

For `β>0` and `β≤‖B‖`, two uses of the first API with the **same** threshold `β/2` give `‖x‖,‖y‖<1` and `β/2<|B(x,y)|`. The polarization identity and the triangle inequality then show that one of `x+y,x,y` has diagonal reading greater than `β/3`; all three have norm less than 2. This implies the proposed `β/4` bound. There is no attainment-of-the-norm assumption. If the tested quadratic is instead half the diagonal, taking the same threshold `3*β/4` in both applications gives the corresponding `β/4` lower bound after halving.

A second proof can use the existing unit-norm bound twice and the `x+y,x-y` identity. Neither route needs a new generic maximum or polarization theorem. The paper's informal “norm” must still be identified with the actual curried continuous-linear operator norm before either application; the source review does not supply that identification.

Root read the complete three newly examined source bodies (existing Installation theorem and the two Mathlib sources) and checked their pinned Git identities. The already read operator source supplies the last row. The proof, reuse and audit roles agreed on the mathematical estimates and on retaining the direct B03 direction route. These are source-level observations, not newly compiled consumers.

## Decision and preserved scope

The targeted review found no registered caller that needs a new public theorem for the general normed variant. AH40 already accepts the explicit physical witness on the route used by the manuscript. No new node is reserved and no extra anonymous example is added to AH40. Original #6 retains the complete Hessian, right inverse, frame identification and uniform constants; original #8 and B07 retain the radial coefficient and sampling/measurability obligations.
