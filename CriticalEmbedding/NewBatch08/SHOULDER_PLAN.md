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
| W5f | root / FiniteCorrectionTailJets.lean | Reuse W3's actual finite-sum derivative rule and W5d to price every genuine derivative of the same finite tail from scaled input derivatives. |
| W5g | root / FiniteGuardedSqrt.lean | Assemble actual finite correction functions with W5b: smooth canonical root, actual square recovery and a surviving margin for the same displayed finite intensity. |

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

The localized qualitative signature requires Q to be smooth within S only
at x in S intersect tsupport(zeta), and positive there off tsupport(e).
No assumption on Q is required outside that closed support; the product with
zeta squared vanishes on a neighborhood there. The quantitative broad-patch
variant is frozen in `SHOULDER_API.md`: it uses an actual open neighborhood U
of the active guard support, not a presumed common neighborhood from isolated
infinite-order germs.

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

## Finite actual assembly signatures

For the same finite degrees and scale assumptions, an open set O, x in O,
and r(a):E->R of class k on O, suppose
`ell^degree(a) * (ell^k * norm(iteratedFDeriv R k (r a) x)) <= C(a)`.
W5f concludes

`ell^k * norm(iteratedFDeriv R k (fun y => sum a in I, d^degree(a)*r(a,y)) x)
 <= (d/ell) * sum a in I, C(a)`.

The derivative is of the actual finite sum; no derivative table for that
output is a premise. The proof consumes the already-published finite-sum
jet lemma, the constant scalar derivative rule, and the scalar small-tail
bound. All finite k and empty families are allowed.

For W5g let e0 be a smooth signed base correction and r(a) smooth signed
higher corrections on S. Their nonzero values lie where zeta=1. Assume
zeta>=0 on S, Q>0 on S, and Q+e0>=m on the relevant support, with m>0.
Assume the actual coefficient prices and smallness above at every relevant
point. Put e=e0+sum d^degree(a)*r(a) and t=zeta^2*Q+e. The theorem proves
the actual intensity is nonnegative, its canonical sqrt is smooth on S,
and the square recovers t; on the active inner support the m/2 reserve is
retained. Support conditions must include the closed support when invoking
the qualitative theorem, or be handled through the exact plateau
factorization. The same r(a), e0 and zeta occur in every conclusion.

W5g also has a quantitative consumer in the same source. Fix grade j,
positive baseline margin m, guard budget Z>=0, Q budget A and base-correction
budget B. Select the output constant before the finite family, its degrees
and prices C(a), as well as before O,S, functions and scales. From actual
`ell^degree(a)*ell^k` coefficient derivative prices, derive every derivative
of the inner correction at budget `B+(d/ell)*sum C <= B+m/2`, using the same
smallness premise that funds the positive margin. Its zeroth grade supplies
W5d's value prices, so the real m/2 floor is derived for that same correction.
Then call `guardedSqrt_scaled_jets` with floor m/2 and input budget B+m/2.
No separate sign assumption on the prices is needed. The constant is also
independent of the family cardinality and degrees. No output-floor or
output-derivative premise is added. This strengthened quantifier order was
recorded before implementation after the independent audit pointed out the
same-budget improvement.

The chart/compact-support handoff and the support-local quantitative wrapper
are specified in `SHOULDER_CHART_PLAN.md` and `SHOULDER_API.md`; their new
files preserve the queued core sources while shared compilation proceeds.

### W5g2: support-local finite quantitative assembly

This refinement was reviewed independently before implementation. Its only
new file is `FiniteGuardedSqrtLocalJets.lean`, owned by root. The public
endpoint is `finite_guarded_sqrt_scaled_jets_of_localQ`.

It chooses the same constant R from `finite_guarded_sqrt_scaled_jets` before
the finite menu, prices, domains, scales and functions. Let O,U be open,
S be a subset of O and `O intersect tsupport zeta` be a subset of U.
Require zeta smooth and nonnegative on O; require Q,e0,r(a) smooth only on
`O intersect U`. The plateau conditions for e0 and each selected r(a)
hold on O. All derivative tables, including the guard table, are required
only on `S intersect tsupport zeta`. The same positive baseline, positive
integer degrees and small finite-tail budget apply there.

Apply the existing finite quantitative theorem with observation set
`S intersect tsupport zeta` and open domain `O intersect U`. At every
other point of S, the guard vanishes on a neighborhood. Its plateau
conditions then force e0 and every actual selected coefficient to vanish
there, so the same displayed canonical root has zero germ and every
derivative, including grade zero, vanishes. No new square-root or finite-sum
calculus is proved. The dependency edge is W5g -> W5g2, with the existing
support/germ lemmas from W5a.

These are total representatives with local smoothness: Q can be arbitrary
off U; e0 and r(a) have no smoothness assumption there, but their values on
O outside U are forced to zero by the plateau hypotheses. This is distinct
from the genuine subtype-valued baseline supplied by the already specified
qualitative chart theorem. The wrapper adds no smooth positive extension
assumption and does not produce geometric guards or coefficient prices.

## Verification and integration

Every final source is compiled by the pinned Lean 4.35.0 with warnings as
errors, and its public declarations are checked with `#print axioms`.
All Lean/Lake processes use the voluntary shared build lock. These modules
are integrated only after direct validation; first-packet results remain
frozen while this next subgraph is developed.
