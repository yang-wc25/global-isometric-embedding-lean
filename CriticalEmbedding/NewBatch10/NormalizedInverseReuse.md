# A single gap factor for the weighted inverse jets in Q03.01

Original Correction #8 can use the pinned `GlobalEmbedding.Continuation.actual_inverse_slow_weighted_jets` to bound every derivative of a given mixed-symbol inverse through a fixed grade by \(C_J/\Delta\). The application below rescales the **value of the symbol by a constant**. It supplies a route to the final order bound. The ordered-partition estimates for the individual terms of manuscript line 2952 are documented separately in #8's blueprint. This application is a source-level handoff. It has not been elaborated as a Lean specialization. [Existing scope audit](InverseDerivativeScopeAudit.md) · [Q03.01](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/68fdb24509ff610194b2356d2b1e81c59b97f8b8/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L83) · [Ordered-partition route](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/68fdb24509ff610194b2356d2b1e81c59b97f8b8/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L124)

## Inputs on the same open guard

Use the module `Smoothing.WeightedActualInverse` at GlobalEmbedding revision `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, source Git blob `bd0cf1d7793ba87d0efa8f5a040382e5ab96b9e2`. Its domain \(D\) is a real normed vector space. Its range \(A\) has `[NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]`; multiplication may be noncommutative. A complex matrix realization must supply this real Banach-algebra structure and express the same symbol in it. All spatial derivatives below are `iteratedFDeriv ℝ`. [Exact theorem and assumptions](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Analysis/Smoothing/WeightedActualInverse.lean#L81-L92)

Fix \(J\in\mathbb N\), an open set \(O\subseteq D\), a symbol \(P:D\to A\) smooth on \(O\), and \(\mathrm{IsUnit}(P(x))\) for every \(x\in O\). Use positive constants \(d=\sqrt w\), \(b\) (the coframe scale) and \(\Delta\) throughout this guard. Choose a uniform \(B\ge0\) with \(\|P(x)^{-1}\|\le B/\Delta\), using the actual inverse. Put \(\widetilde P=\Delta^{-1}\!\cdot P\). A nonzero real scalar acts through a central unit, so \(\widetilde P(x)\) is a unit and \(\widetilde P(x)^{-1}=\Delta\cdot P(x)^{-1}\) on \(O\). In Lean the inverse is `Ring.inverse`. The unit formula and constant scalar derivative rule apply on neighborhoods inside \(O\). [Ring.inverse on units](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/GroupWithZero/Units/Basic.lean#L83-L92) · [Constant scalar and native derivatives](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Operations.lean#L659-L677)

## Paying for the input derivatives

For each \(1\le k\le J\), write \(C_k\ge0\) for the constant in the actual \(k\)-th derivative estimate, uniform in \(x\in O\) and in the scales over which the final estimate is to be uniform.

| Actual coframe bound on \(O\) | Bound for \(d^k\lVert D^k\widetilde P(x)\rVert\) |
| --- | --- |
| \(\lVert D^k P(x)\rVert\le C_k b^{1-k}\) | \(C_k(d/\Delta)(d/b)^{k-1}\) |
| \(\lVert D^k P(x)\rVert\le C_k b^{-k}\) | \(C_k(d/(b\Delta))(d/b)^{k-1}\) |

Both rows follow by multiplying the input bound by \(d^k/\Delta\). Uniform bounds for the displayed ratios on the pretested guard give one \(M_J\ge0\) dominating the right-hand side for all \(1\le k\le J\). The choice may depend on \(J\), on the \(C_k\) and on the fixed ratio bounds. A uniform \(C_J/\Delta\) conclusion requires \(B\) and \(M_J\) independent of the shrinking scales. For \(J=0\) the positive-order premise is vacuous. [Actual symbol, guard and coframe prices in the manuscript](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2931-L2959)

Apply the theorem with its arguments `j = J`, `ell = d`, its inverse-bound parameter `b = B`, its jet-bound parameter `M = M_J`, and its field \(\widetilde P\). The `hval` premise now costs \(B\); `hjet` uses precisely the positive orders in the table. Taking its outer index \(k=J\) gives, for every \(0\le r\le J\) and \(x\in O\),
\[
 d^r\bigl\|D^r(P^{-1})(x)\bigr\|
 \le \Delta^{-1}\,\mathtt{slowInverseMajorant}(B,M_J,J).
\]
The same constant \(\Delta\) relates both inverse fields before differentiating, so recovering \(P^{-1}\) costs one factor \(\Delta^{-1}\) at every order. The majorant is the existing recursive function of its three displayed arguments. [Majorant definition](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Analysis/Smoothing/WeightedActualInverse.lean#L61-L65)

Q03.01 still owns the construction of the actual field \(M_x(\kappa(x))\) in compatible coordinates, its invertibility and inverse norm from the determinant floor and adjugate control on that same guard, the chain-rule estimates establishing the applicable row of the table, and the strict support inequalities. Recovering the physical mixed step also uses the projected forcing, normal reconstruction, extension and iteration. This handoff adds zero B10 mathematical claims. [Original mixed-step contract](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/68fdb24509ff610194b2356d2b1e81c59b97f8b8/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L79-L85)
