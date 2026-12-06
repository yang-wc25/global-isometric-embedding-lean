# C02.3.G9 · Real affine Gram incidence on a parameter chart

G9 consumes the seven Gram regularity declarations planned in commit
`24609a3d7ce70f92c946130ae7989a41a3e6feb6` and the existing original window
4 avoidance machinery. It extends the existing `ThirdBatch04/GramRegularity/`
scope. The new public declaration is `gramAffineBadProjectionNull`. Its full
proposed statement and imports appear in `incidence-declaration.txt`.

## Source and conclusion

The manuscript is `yang-wc25/global-isometric-embedding` at
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, file
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`,
blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. Lines 1026–1031 specify
where the projected columns vary. Lines 1038–1049 give the real affine
level, its rank and the subsequent charge for marked variables. Lines
1200–1230 use ancillary-preserving directions in parameter avoidance.

Let P be the real parameter coordinates and X the finite-dimensional real
space of all marked variables in one chart. On an open subset U of P × X
the data consist of smooth maps Y and anc = (D,G). Let R consist of exactly
the points of U at which D is symmetric, det G is nonzero and Y D Yᵀ = G.
For each z in R and every rectangular variation Z, the input must exhibit
a direction δ in P such that d(anc) at z kills (δ,0) and dY at z sends
that same direction to Z. Under this hypothesis and dim X < a(a+1)/2,
the outer volume of the parameter projection of R is zero. U may couple
the parameters with the marks. D and G can both depend on the parameters.
There is no measurability input on R or its projection.

## Proof graph

| Step | Existing inputs | Proposed work |
| --- | --- | --- |
| Smooth chart equation | Finite real matrix coordinates | Prove smoothness of E((D,G),Y) = Y D Yᵀ − G by its polynomial entries. Take its window to be the entire ambient matrix space. |
| Vertical kernel | G7 `gramFDeriv_finrank`, finite-dimensional rank–nullity | Restrict dE at ((D,G),Y) to (0,Z). The restriction is the derivative of the fixed D Gram map at Y, since the translation by fixed G has zero derivative. Its kernel is the inverse image of ker dE along the right inclusion. On R, G7 yields the required vertical codimension a(a+1)/2. |
| Parameter projection | Original `ancillaryIncidenceProjectionNull` | Supply the actual R, both actual smooth families on U, the kernel of dE, the proved vertical codimension, the same ancillary-preserving parameter lift and the strict host dimension bound. |

The first two steps can be private in `Incidence.lean`. G9 needs a separate
strict build, a frozen-signature check and a fresh `#print axioms` query.
This phase contains the statement and dependency plan only.

## Published dependency closure

On the target at `24609a3d7ce70f92c946130ae7989a41a3e6feb6`, the only
additional target modules below G9, beyond the preceding Gram packet, are
the following two.

| Module | Git blob |
| --- | --- |
| `CriticalEmbedding.Coefficients.Continuation.AncillaryIncidenceNull` | `f14064543b49acddf286bbadcc618947b8d1e773` |
| `CriticalEmbedding.Coefficients.Continuation.VerticalFiberCodimension` | `d221da6c8b960bb58312680cf2c2abf6a108e21b` |

The former imports both `GlobalEmbedding.Paper.AvoidanceEuclideanLocalNull`
and `GlobalEmbedding.Paper.AvoidanceCountableLocalNull`. The latter imports
only Mathlib. All four transitive public-export modules below are in the
existing `yang-wc25/global-embedding-lean` pin
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.

| Public export module under `GlobalEmbedding.Paper` | Git blob |
| --- | --- |
| `AvoidanceEuclideanLocalNull` | `f4018933922524a993ffc642f57fc8cbddc038b0` |
| `AvoidanceCountableLocalNull` | `291e193832e830dfc57b9943dcad15858c0ea080` |
| `RegularLevelLocalGraph` | `47549bd8825463e0667aebfefadf76709de97932` |
| `AvoidanceDifferentiableImageNull` | `2d7afeda0cfc1cbd3e2505bff4aaa41ca8bb18d0` |

## Scope and prior ownership

The direct producer for the projected measure statement is
`CriticalEmbedding.Coefficients.Continuation.ancillaryIncidenceProjectionNull`.
It accepts the derivative of the joint ancillary map on the very same
direction as the operative lift. `ActualJetIncidence.lean` provides a related
fixed-mark chart interface. `RectangularRankIncidence.lean` already applies
that interface to Schur rank-loss charts. G9 supplies the algebraic level
and the vertical kernel specific to the real affine Gram equation.

Issue #1 was checked through comment `7460587690` (622 distinct comments).
Comments `7446128860` and `7452196161` record the original numerical
specialization boundary. The new lift is an explicit input for each actual
family. In particular, a lift available in the joint numerical and raw
space (lines 1026–1031) need not survive at a fixed numerical value.
G9 yields a single null parameter projection on the indicated chart.
The original C02.4 producer still owes a common numerical open set on its
actual template graph and the required raw-fiber estimates for its allowed
patterns, as in lines 1051–1085. Application to a geometric family also
requires the stated lifts and an accounting of every marked dimension.
