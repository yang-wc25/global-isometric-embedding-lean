# Quantitative budgets for the actual in-image normal coefficients

This graph precedes implementation. Intake read all 324 Issue #1 comments
through 7444064104 and synchronized main
`5141253d4fad314a0e434eb17ea376110eb2055b`: 75 exact new foreign Git blobs
after the fully read-back B09 fifth publication. No existing Lean source,
shared configuration or B09 input changed. The IL five-source batch remains
frozen in the single root compiler queue; it has not yet been certified.

Only `CriticalEmbedding/NewBatch09/` is writable. The same three direct
agents continue. No descendant, separate compiler queue, branch, timer,
scheduled report or wake-up is introduced.

## Mandatory reuse and ownership boundary

The pinned `Smoothing.WeightedActualGram` has Git blob
`a39da6d5fbd719f0a4c4ba13d1e5e4834e28fdcb`. Its existing
`actual_freeGramRightInverse_slow_jets` supplies the full actual inverse
jet price, and `actual_adjoint_slow_jets` transfers that price to the actual
adjoint with no norm loss. `freeGramRightInverse_adjoint` identifies the
same IL half coefficient. The existing `scaled_clm_apply` supplies the
operator/forcing Leibniz estimate. Do not reprove any inverse calculus,
Gram coercivity, adjoint construction or bilinear derivative estimate.

Mathlib's fixed-CLM derivative bound, `PiLp.norm_apply_le`,
`norm_smulRightL_le`, and B08's already-published finite-sum jet bound
convert the actual individual row tables to the actual full entry-operator
table. Reuse the literal original `Installation.WeightedJetBound`.

Original Installation.TangentLift pays the opposite map
A(A* A)^-1 applied to a raised tangent covector. B08 retains the stress-metric
row inverse, covector/forcing cutoff and physical-placement interfaces.
This graph only quantifies the actual finite ordered-entry operator used
by IL and the IL-generated half coefficient. It does not identify an
off-image Euclidean projection with a chosen stress-metric projection.

## Fixed DAG and module boundaries

| Node | Sole file / owner | Contract |
|---|---|---|
| CB1 | `Normal/ShapeRowJetBudgets.lean` / reuse | Produce the actual forcing-entry and shape-entry operator tables from the original full-tensor tables. |
| CB2 | `Normal/HalfCoefficientJets.lean` / proof | Identify the same half coefficient using the actual free Gram adjoint and directly consume the published uniform inverse and application estimates. |
| CB3 | `Normal/InImageCoefficientBudgets.lean` / root | Apply CB1/2 to the actual IL coefficient, and combine its generated budget with IL's same-field negative forcing strain identity. |
| CB4 | `Normal/CoefficientBudgetChecks.lean`, `COEFFICIENT_BUDGET_AUDIT.md` / independent audit | Full signatures, every exact axiom query, factor one half, numerical-class quantifiers, zero dimensions and the explicit remaining gap/image producers. |

Edges: IL1/2 + Mathlib + B08 sum -> CB1; IL3 + pinned actual inverse calculus
-> CB2; CB1/2 + IL4 -> CB3; all actual declarations -> CB4.
All new source is separately unverified until its own real Lake and fresh
strict Lean runs complete.

## CB1: actual tensor tables produce the actual operator table

Let rho = norm(bilinearEntries n), S_i(x) be the actual
normalizedNormalShapeRow mu F (U_i) x, and
A(x) = normalRowEntryMap mu F U x.

`bilinearEntries_weightedJetBound` has inputs n, J, positive delta,
open O, actual W of class J on O, and the original
WeightedJetBound J delta O W T. It concludes the same predicate for
x -> bilinearEntries n (W x), with budget rho*T.

`normalRowEntryMap_weightedJetBound` has the same open O, J and delta,
actual row regularity of class J for every i, and actual
WeightedJetBound J delta O S_i R_i for every finite label. It concludes
WeightedJetBound J delta O A (rho * sum_i R_i).

The coordinate functional of E q has norm at most one, including when
other dimensions are zero. The rank-one insertion has operator norm at most
one. The fixed postcomposition by the faithful entry map costs rho exactly
as an upper bound; its norm is not assumed to equal one. Each row and every
ordered tensor slot are retained. The full operator's input table is a
conclusion, not an independently supplied desired estimate.

## CB2: explicit coefficient budget from the actual reserve

For natural J and real a, M, W define

```text
L(J,a,M) =
  2^J * M * slowInverseMajorant ((a^2)^-1) (2^J * M^2) J
halfCoefficientJetBudget J a M W = (1/2) * 2^J * L(J,a,M) * W.
```

The four public names are `halfCoefficientJetBudget`,
`halfCoefficientJetBudget_nonneg`,
`halfFrameCoefficient_eq_adjoint_freeGram`, and
`halfFrameCoefficient_weightedJetBound`.

The nonnegativity result needs only M,W nonnegative; a may be arbitrary.
The identity, under actual A injective, is

```text
halfFrameCoefficient A w = (1/2) • (freeGramRightInverse A).adjoint w.
```

The main result has arbitrary real normed parameter domain D, finite-dimensional
real Hilbert coefficient domain E, and complete real Hilbert entry target H.
Its exact inputs are open O, A and w C-infinity on O, J, positive delta,
real B,a,M,W, a>0, the actual class condition

```text
forall x in O, A(x) in FirstJetClass.firstJets B a,
```

and the original grade-J weighted tables for A with M and w with W.
It returns C-infinity of the same halfFrameCoefficient field and its actual
WeightedJetBound with the explicit displayed price.

The class lower inequality a*norm(v) <= norm(A(x)v), squared, gives the
original producer's reserve c=a^2. Its output is the true map
G=A(A* A)^-1. The actual adjoint preserves the jet price L. Applying G.adjoint
to w costs the second 2^J, and multiplication by one half occurs once.
Equality with the IL coefficient is used on the true open set, so no
injectivity outside O is required. No image condition is needed for the
auxiliary coefficient budget; exact forcing reconstruction separately uses it.

## CB3: the same actual generated coefficient and strain

`inImageNormalCoefficient_weightedJetBound` takes the real F,U,W and open O,
the actual rows and W C-infinity, their original grade-J tensor tables R_i
and T, positive delta, and the actual A class condition above with a>0.
It produces the same IL coefficient field C-infinity and its original
WeightedJetBound with price

```text
halfCoefficientJetBudget J a (rho * sum_i R_i) (rho * T).
```

In particular it does not require a new supplied coefficient budget or a
supplied full entry-operator budget.

`inImage_normal_strain_with_coefficient_budget` adds F C2, actual U_i
differentiable and normal on O, and entries(W(x)) in the actual range of A(x)
at every point of O. It gives both that same coefficient budget and IL's
whole-tensor EqOn for the same literal generated field N=sum_i c_i U_i:

```text
mu^-1 • normalMixedTensor F N = -W on O.
```

This is a local generated coefficient budget plus the existing exact strain
identity. A budget for the displacement or its velocity additionally requires
the true column-field tables and their relevant derivative order. The
historical cross term and quadratic self-Gram remain separate.

## Quantifier and degeneracy audit

The price depends only on J, a, the numerical input budgets and the fixed
entry norm. It does not depend on the observation point, particular
coefficient field or the positive scale once those actual weighted input
tables have been paid. B belongs to the class input but need not occur in
this particular formula.

A positive common a is an explicit numerical-class premise. Pointwise
injectivity alone does not provide it uniformly across data. The existing
compact fixed-data lower-bound theorem has different quantifiers and is
not substituted for this premise. For the actual rows diag(1,0) and
diag(1,epsilon), forcing diag(0,1) has half coefficients
(-1/(2 epsilon),1/(2 epsilon)) even though the row and forcing norms stay
bounded. Hence no uniform coefficient price independent of a follows.

C-infinity is retained because the reused quantitative inverse export
requires it. This new result does not claim to lower that requirement to the
finite-order regularity sufficient for IL. The scale delta is any positive
number; there is no delta<=1 assumption. Empty O, n=0 and q=0 remain allowed,
and table nonnegativity is preserved even for empty windows. q=0 gives
sum_i R_i=0 and a zero coefficient price. The target's original operator
norm is never equipped with an invented Hilbert inner product.

The actual image condition, a class lower reserve in these same entry norms,
any conversion from the manuscript's stress-fiber metric, the original
frame/strength fields, localization, global means and Q04 are not produced
by this package. No end-to-end Theorem 1 conclusion is claimed.
