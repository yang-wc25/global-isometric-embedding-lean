# W5 scalar square-root shoulders: contract before implementation

Registered in [Issue 1, comment 7441287282](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7441287282)
after checking all 132 then-existing comments and the actual Correction sources.
The pinned TeX lines 3049–3075 use a nonnegative broad guard zeta, an inner
correction supported where zeta=1, a positive kernel component q, and a finite
higher correction. The output is the canonical nonnegative square root of
the actual intensity. No premise may assume that this output is smooth.

## Boundaries and reuse

Only the files in this directory are owned by B08. The original Q03.04 owner
retains global mean recursion, actual positive q, true tensor coefficients,
entry margins and budgets. `Incidence.exists_nested_site_selectors` and
`Incidence.selector_mul_site_eq` already supply the smooth nested guard and
the plateau multiplication identity; they are not reimplemented.

The pinned public export already proves
`GlobalEmbedding.Paper.increments_sqrt_reserve_scaled_jets` in
`IncrementsPositiveReserveAmplitude.lean` (blob
`106110bd86a6dc4f21eafe158e45ab0c2d6a7d12`). For a finite grade j, positive
lower bound c and input jet budget M, it supplies a constant before quantifying
over the domain, scale and function, and bounds every scaled derivative of
the positive square root through j. Reuse this theorem for the positive
branches. Its existing supported-amplitude glue is a different zero-extension
statement and does not give the shoulder value below.

## Fine graph and file owners

| Node | Owner/file | Exact objective and dependencies |
|---|---|---|
| W5a | theorem_proof / GuardedSqrt.lean | If e is zero off the plateau zeta=1, factor t=zeta^2*Q+e as zeta^2*(Q+e). For zeta>=0 and Q+e>=0, identify the canonical sqrt with zeta*sqrt(Q+e), including zeta=0. |
| W5b | theorem_proof / GuardedSqrt.lean | Prove smooth canonical sqrt on a set from smooth inputs, zeta>=0, Q>0 off tsupport e and t>0 on tsupport e; outside the support use the exact local identity sqrt t=zeta*sqrt Q. Give square recovery and the shoulder identity. |
| W5c | reuse_bridge / GuardedSqrtJets.lean | Reuse the export's positive sqrt estimate and weighted Leibniz to turn input finite jet tables and actual positive floors into a uniform finite table for sqrt t. Constants are selected before the scale, chart and functions. |
| W5d | root / FiniteCorrectionTail.lean | For a finite family of positive integer degrees a, derive the actual absolute tail bound from ell^a*abs(r_a)<=C_a and 0<=d/ell<=1; preserve half a positive baseline margin when (d/ell)*sum C_a<=m/2. |
| W5e | independent_audit / GuardedSqrtChecks.lean | Independent consumers at zeta=0, empty tail, and nontrivial plateau; query every new public declaration. Audit the need for nonnegative zeta and local positive margins. |

## Qualitative signature contract

For a real smooth model-with-corners source M, an arbitrary subset S and a
finite or infinite differentiability order k, let zeta,Q,e:M->R be C^k on S.
Assume zeta(x)>=0 for x in S,
`0<Q(x)` for x in S outside `tsupport e`, and
`0<zeta(x)^2*Q(x)+e(x)` for x in S inside `tsupport e`.
The canonical function `x |-> Real.sqrt (zeta(x)^2*Q(x)+e(x))` is C^k on S,
is nonnegative, and its square equals that actual intensity. Outside
`tsupport e` it equals `zeta(x)*Real.sqrt(Q(x))` locally on S. Restricting
to an open coordinate patch requires no smooth extension of q beyond that
patch. A stronger local-support variant may remove regularity/positivity of
Q where both masks vanish, provided its precise germ hypotheses are recorded.

The plateau factorization gives an alternative particularly suited to the
paper: if e(x)!=0 implies zeta(x)=1 and the active baseline dominates e,
then `Q+e` is strictly positive and the same root equals `zeta*sqrt(Q+e)`.
Nonnegative zeta is essential: zeta(x)=x, Q=1, e=0 would give abs(x).

## Quantitative signature contract

Fix j, nonnegative input budgets and strictly positive floors. On an open
real normed coordinate domain O, with S contained in O and scale ell>0,
assume actual scaled input derivatives through j and actual pointwise lower
bounds on the indicated positive branches. Constants depend only on j,
budgets and floors, not on ell, the number of charts or the actual functions.
The desired output table bounds `ell^k*norm(iteratedFDeriv R k sqrt_t x)`
for k<=j and x in S. Any restriction of the profile's smoothness to O stays
explicit; the theorem does not assert uniform prices from smoothness alone.

For a finite tail indexed by a in I with 1<=degree(a), let ell>0, d>=0,
d/ell<=1 and ell^degree(a)*abs(r(a))<=C(a). Then

`abs(sum a in I, d^degree(a)*r(a)) <= (d/ell)*sum a in I, C(a)`.

If the baseline is at least m>0 and the right side is at most m/2, the
assembled baseline plus the actual tail is at least m/2. Empty I is allowed.
This provides the positive margin used by W5b/W5c; the hypotheses never
contain the desired derivative bound or smoothness of the square root.

## Verification and integration

Every final source is compiled by the pinned Lean 4.35.0 with warnings as
errors, and its public declarations are checked with `#print axioms`.
All Lean/Lake processes use the voluntary shared build lock. These modules
are integrated only after direct validation; first-packet results remain
frozen while this next subgraph is developed.
