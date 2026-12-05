# Exact scalar correspondence with the finite intensity construction

This note maps the W5 declarations to the fixed manuscript
[`critical-dimension-prescribed-metric.tex`, lines 3049–3079](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3049-L3079).
It records a data correspondence, not a claim that the geometric input
coefficients or the full correction theorem have been constructed by B08.

## The same intensity, entry by entry

Fix a broad patch i and an entry j of its actual finite menu. The paper
starts with `t_(i,0) = C zeta_i^2 q_i + chi_i^2 R_i P_K T` and sets
`t_i = sum_(a <= Q0) d^a t_(i,a)`. W5 uses the following scalar data:

| W5 input | Entry of the actual paper data |
| --- | --- |
| `zeta` | The nonnegative broad guard `zeta_i` |
| `Q` | `C * (q_i)_j` |
| `e0` | The j-th entry of the signed intensity term `chi_i^2 R_i P_K T` |
| `r a` | The j-th entry of `t_(i,a)`, for the selected positive correction degree a |
| `degree a` | The positive integer correction degree, ordinarily a itself |
| `finiteInnerCorrection I degree d e0 r` | The signed inner contribution `e0 + sum_(a in I) d^(degree a) r_a` |
| `guardedIntensity zeta Q (finiteInnerCorrection ...)` | The j-th entry of the same full finite intensity `t_i` |

The names `e0` and `e` in the scalar W5 API do **not** denote the paper's
normal coefficients `e_a = (B^t)^+ w_a / 2`. Those normal coefficients enter
the separate actual position `EAe` at lines 3077–3079. W5 does not replace
or discard that position or any of its derivatives.

## Inputs that upstream producers still have to supply

The actual common plateau is supplied by the paper's broad guard, which is
one on a neighborhood of the closed support of `chi_i`. Every inner term
has a factor `chi_i^2`, so each nonzero selected scalar input is on that
same plateau. W5 proves that the actual finite combination retains this
plateau even when its terms cancel. It does not construct the masks.

The original coefficient construction must produce a positive lower bound
`m` for `Q+e0` on the active guard support, along with the actual derivative
tables of Q, e0 and the higher coefficients. The positive kernel vector,
right inverse, projected global tensors and the recursion for these
coefficients retain their original owners and hypotheses.

For each selected positive degree, W5 receives a raw price
`ell^(degree a) * ell^k * norm(D^k(r_a)(x)) <= C_a`. With `ell>0`, `d>=0`
and `d/ell<=1`, it derives the actual finite-tail price
`(d/ell) * sum C_a`. If this same budget is at most `m/2`, the actual
coefficient `Q+e0+sum d^(degree a) r_a` is at least `m/2`. The required
scale election from attained prices is not hidden in the hypotheses of a
claimed global existence theorem; it remains an explicit upstream edge.

## What the W5 endpoints produce

`finite_guarded_sqrt_recoverOn` proves that the canonical nonnegative root
squares to the same displayed intensity, and that its intensity has the
funded half-margin on the unit plateau. It does not substitute an
independently chosen smooth amplitude with the same approximate square.

`finite_guarded_sqrt_contMDiffOn` proves smoothness of that root across
vanishing shoulders on the stated manifold subset. The coefficient Q is
required to be smooth only at points in the closed guard support. In the
support complement, the actual root has zero germ relative to S, namely
at `nhdsWithin x S`, since these plateau assumptions are only made on S.
The guard must be
nonnegative; a signed smooth guard would produce its absolute value.

`finite_guarded_sqrt_scaled_jets` chooses its output constant before the
finite correction menu, degrees, price list, domains, functions and scales.
Its dependencies are the requested grade j and the fixed budgets
`m,Z,A,B`. The same tail smallness gives an assembled correction price
`B+m/2`; the fixed positive-reserve square-root export is then applied.

`finite_guarded_sqrt_scaled_jets_of_localQ` uses that same constant while
restricting Q, e0 and the selected r(a) to smoothness on `O intersect U`.
The guard remains smooth and nonnegative on O, and each coefficient's
plateau implication holds on O. All guard and coefficient derivative
tables are priced only on `S intersect tsupport zeta`. Here O is open and
contains S, so the root has an ambient zero germ off its closed guard
support. Its inputs are total representatives with local regularity.
The separate qualitative chart
endpoint in `GuardedSqrtChart` accepts a genuine function on an open
subtype and builds the representative using `Function.extend`.

These statements impose no connectedness, orientability or nonempty-source
condition. They remain scalar local estimates. They do not produce the
global mean recursion, its order-Q0 remainder, physical response inversion,
the full installed displacement, or an inhabitant of Theorem 1.

## Verification boundary

Actual compilation and axiom status is recorded separately in
`SHOULDER_AUDIT.md` and the compiler receipts. This correspondence note
does not certify a source merely because its intended declaration is named.
