# Exact norm comparison for the actual full ordered tensor entries

This graph is fixed before any of its five Lean files is created. All 374
Issue #1 comments through 7444875334 have been read. Main
`72b57b61356d763029a4da446841def3339f924e` is synchronized: all 66 foreign
changes after `50c28530118568bcde126f9ff333e96c4bf8db12` match immutable
Git blobs, with no existing Lean, B09 source, root, Lake file or pin changed.
The same three direct agents continue; only the root runs the single
finite shared-lock compiler queue. Only B09 paths are writable.

## Reuse before implementation

The published IL `bilinearEntries n` reads every ordered pair of Euclidean
unit basis vectors into the original `EuclideanSpace ℝ (Fin n × Fin n)`.
Its source remains `Form n := E n →L[ℝ] E n →L[ℝ] ℝ` with its existing
nested continuous-linear-map operator norm. No Hilbert structure or new
norm is declared on Form. The target already has its genuine Euclidean
inner product and norm.

The pinned Mathlib export `OrthonormalBasis.norm_dual`, in
`Analysis/InnerProductSpace/Dual.lean`, directly identifies a real strong
dual norm squared with the sum of squared readings on an orthonormal
basis. Reuse it on each actual row of T with `EuclideanSpace.basisFun`.
`EuclideanSpace.real_norm_sq_eq`, `Fintype.sum_prod_type`, the existing
`bilinearEntries_apply`, and `basisFun_apply` turn the target squared norm
into that row sum. No Riesz representation or Parseval theorem is reproved.

For the lower bound, the same existing `basisFun.sum_repr`, finite sum
norm inequality and scalar Cauchy--Schwarz (`Real.sum_mul_le_sqrt_mul_sqrt`
or the equivalent finite squared inequality) bound the actual operator
on any vector. For the upper bound, each basis row is bounded by the
original T operator norm; the row-square sum costs n, not n squared.

The sharp reading-operator norm uses the real `innerSL` with the existing
`innerSL_apply_norm` and `norm_innerSL_le`. This works also at n=0; no
nonzero-vector choice or division by dimension is needed.

The pinned `GlobalEmbedding.Paper.hilbertSchmidt_coordinate_norm` is a
related column-square identity for another operator target and a Fin(n*n)
flattening. It is not identified definitionally with this curried dual
space and product index. Using the existing dual-norm theorem directly
avoids a new encoding or incompatible matrix norm instance.

The original `Installation.FirstJetClass.firstJets B a` is exactly
`norm S <= B` together with `forall v, a*norm v <= norm(S v)`, for arbitrary
real normed source and target. The same original predicate is transported
through the actual entries composition. No new numerical-class predicate
or generic compactness theory is introduced.

## Fixed DAG and sole file owners

| Node | Sole file / owner | Public output |
|---|---|---|
| EN1 | `Normal/BilinearEntryNorms.lean` / reuse | Exact actual row-square identity and the sharp pointwise upper estimate. |
| EN2 | `Normal/BilinearEntryLower.lean` / proof | Actual full operator-norm lower estimate and exact norm of the reading operator. |
| EN3 | `Normal/ShapeEntryReserve.lean` / root | Transport a genuinely supplied full-form numerical class to the actual entries class with the same lower reserve. |
| EN4 | `Normal/ShapeFloorCoefficients.lean` / root | Generate the actual coefficient price from a true full-form lower floor and existing row/forcing tables, without a separately supplied entry class or upper reserve. |
| EN5 | `Normal/EntryNormChecks.lean`, `ENTRY_NORM_AUDIT.md` / independent audit | Six full signatures, every public axiom query, zero dimension and literal normalRowEntryMap application. |

Edges: IL1 + original dual-norm/Euclidean exports -> EN1;
EN1 + original finite Cauchy--Schwarz/basis/innerSL -> EN2;
EN2 + original FirstJetClass/CLM composition -> EN3;
EN2 + existing CB1 row table + CB3 coefficient producer -> EN4;
all actual declarations -> EN5. EN is independent of SP and PB, and can
directly calibrate the already-published CB formulas through its exact
reading norm. Six production theorems, no new public definition. The EN4
refinement was fixed before registration or any new source creation.

## Exact EN1 contracts

For every n : Nat and every actual T : Form n:

```text
norm_bilinearEntries_sq (n) (T) :
  norm(bilinearEntries n T)^2 =
    sum i : Fin n, norm(T (EuclideanSpace.single i 1))^2

norm_bilinearEntries_le (n) (T) :
  norm(bilinearEntries n T) <= Real.sqrt (n : Real) * norm T
```

The norm of each row on the right of the first theorem is its original
strong-dual operator norm. These statements concern every bilinear T, not
only symmetric forms. The finite-sum identity must retain the entire
ordered-pair target and its existing Euclidean norm.

## Exact EN2 contracts

```text
norm_le_bilinearEntries (n : Nat) (T : Form n) :
  norm T <= norm(bilinearEntries n T)

norm_bilinearEntries (n : Nat) :
  norm(bilinearEntries n) = Real.sqrt (n : Real)
```

The first bound is on the complete nested operator, not a maximum of
individual entries. The second norm is the actual continuous linear map
from the original Form norm to the existing entries norm. To prove its
lower bound, the actual T0=innerSL has entry norm sqrt n while norm T0<=1.
Only `norm_innerSL_le` is needed, so n=0 is included without a separate
Nontrivial premise. No new inner product on Form appears in this proof.

## Exact EN3 contract

For arbitrary D with `[NormedAddCommGroup D] [NormedSpace ℝ D]`:

```text
bilinearEntries_comp_mem_firstJets
  (n : Nat) (S : D ->L[Real] Form n) (B a : Real)
  (hS : S in Installation.FirstJetClass.firstJets B a) :
  (bilinearEntries n).comp S in
    Installation.FirstJetClass.firstJets (Real.sqrt (n : Real) * B) a
```

The CLM composition bound and EN2's exact reading norm give the upper
price. The lower inequality is `a*norm v <= norm(S v) <= norm(entries(S v))`.
There is no additional B>=0, a>0, finite-dimensionality, completeness,
injectivity or nonempty-space premise. Any needed nonnegativity comes
from the original norm and square root, or the genuinely supplied class.

EN5 must instantiate this actual generic result with
`S = normalRowSynthesis μ F U x`. By the already-published definition of
`normalRowEntryMap`, its conclusion is precisely that actual entry map
in `firstJets (sqrt n * B) a`, with the same μ,F,U,x. This is an anonymous
consumer, not another public wrapper. In particular it does not assume
the desired entry-map class itself.

## Exact EN4 actual coefficient contract

`inImageNormalCoefficient_weightedJetBound_of_shape_floor` has the actual
μ,F,U,W of published CB3, implicit O and hO : IsOpen O, natural J, positive
δ, real a,T, R : Fin q -> Real and ha : 0<a. Its remaining inputs are:

```text
hrow   : forall i, ContDiffOn Real infinity
           (normalizedNormalShapeRow mu F (U i)) O
hW     : ContDiffOn Real infinity W O
hfloor : forall x in O, forall e : E q,
           a * norm e <= norm(normalRowSynthesis mu F U x e)
hR     : forall i, WeightedJetBound J delta O
           (normalizedNormalShapeRow mu F (U i)) (R i)
hT     : WeightedJetBound J delta O W T
```

There is no input B, no supplied desired entry-operator class, and no
supplied coefficient or position table. Its exact output is

```text
ContDiffOn Real infinity (inImageNormalCoefficient mu F U W) O and
WeightedJetBound J delta O (inImageNormalCoefficient mu F U W)
  (halfCoefficientJetBudget J a
    (Real.sqrt (n : Real) * sum i, R i)
    (Real.sqrt (n : Real) * T)).
```

The already-published CB1 row-table producer supplies the actual entry
operator table. Its zeroth order gives the whole operator upper bound,
using `norm_iteratedFDeriv_zero` and delta^0=1. EN2 transfers hfloor to
the same actual entry-map lower inequality. Together these produce the
true `firstJets` premise for CB3, which is then invoked once; EN2 replaces
rho by sqrt n in the output. Thus only the genuinely geometric lower floor
remains to be supplied, with the existing full-tensor input tables paying
the upper side. The lower floor is not inferred from injectivity alone.

## Boundaries and independent checks

All n including zero are admitted. The upper factor is sharp: the identity
inner-product form has operator norm at most one and entry norm sqrt n.
For n>0 a rank-one coordinate form also shows that the lower constant one
is sharp. No symmetry restriction is required for either bound.

CB's rho is therefore the concrete sqrt n; this can be substituted directly
in its already-proved price. The class bridge preserves a genuinely given
full-form lower reserve and pays sqrt n in the upper price. It does not
manufacture a common reserve from pointwise injectivity, prove the actual
geometric row map belongs to that class, or produce image membership.

The manuscript's separately chosen stress-fiber metric still needs its
own real comparison with these native coordinate/operator norms. Even a
one-dimensional fiber can be rescaled by an arbitrary positive factor;
these entry bounds cannot identify that changed metric automatically.
No off-image projector or cross-chart isometry follows from them.

The exact proof objects and numerical factors are not certified until the
new scope's actual Lake, fresh strict Lean and independent standard-only
axiom checks pass. SP and PB have passed their separate runtime and audit
scopes; their proofs do not certify this new scope. Theorem 1 remains open; work continues after
publication and no new team, descendant, branch, schedule or timer is used.
