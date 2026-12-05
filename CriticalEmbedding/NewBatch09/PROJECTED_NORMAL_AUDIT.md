# Independent review of the projected normal strain

The manuscript uses the second fundamental form of the attained comparison
map in the normal strain identity at lines 2575–2585 and 3529–3540. The
initial choice of scale has a separate role at lines 2284–2289. This review
uses the source pinned at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`.

## Which tensor enters the estimate

At a coordinate point $x$, write $P_x$ for the orthogonal projection onto
the complement of the image of $DF(x)$. The existing `nativeSecondFormArray`
is the full bilinear form $Q_F(x)(v,w)=P_x(D^2F(x)(v,w))$. For a genuine
normal $N(x)$, self-adjointness and $P_xN(x)=N(x)$ give

$$
\langle N(x),Q_F(x)(v,w)\rangle=\langle N(x),D^2F(x)(v,w)\rangle.
$$

This equality of contractions needs only pointwise normality. Writing the
two actual mixed differential Grams as minus twice this pairing requires
the differentiated normality equation on an open neighborhood. The two
maps, point, first derivative and two tangent arguments on both sides are
the same. [`InitialShapeRadius.lean`](../Installation/InitialShapeRadius.lean) ·
[`NormalStrain.lean`](../Installation/NormalStrain.lean).

Projection changes the price even for a smooth immersion. For
$F(t)=(e^t,0)$ and $N(t)=(0,1)$ the raw Hessian is $(e^t,0)$. It is
tangent, so both the projected array and the comparison mixed tensor vanish
on the entire real line. By contrast, for $F(t)=(t,t^2/2)$ and
$N(t)=(-t,1)$ the Hessian at zero is already normal. Projecting leaves its
unit vertical component and the mixed Gram on two unit tangent vectors is
$-2$. The Lean regressions use the literal `nativeSecondFormArray` for
both cases of membership, for arbitrary actual Hessian slots.
[`ProjectedChecks.lean`](Normal/ProjectedChecks.lean).

## Why regularity of the shape must be supplied

For $F(t)=t^2$ with range in $\mathbb R$, $Q_F(0)=2$, while $Q_F(t)=0$ at
every nonzero argument. Smoothness of the map alone allows a discontinuous
projected array at a change in rank.

A second example shows the failure of an actual derivative formula under
this weakening. Take $F(t)=(t^2/2,t^3/3)$ and $N(t)=(-t,1)$. The field is
normal for every $t$ because $F'(t)=t(1,t)$. At a nonzero argument the
vertical normal coefficient gives

$$
Q_F(t)(1,1)=\frac{t}{1+t^2}(-t,1),\qquad Q_F(0)(1,1)=(1,0).
$$

The contraction $\langle N,Q_F(1,1)\rangle$ equals $t$ everywhere, and
its derivative at zero is $+1$. The projected array itself is discontinuous
at zero, so Lean's totalized `fderiv` there is zero. Substitution into the
formal two-term product rule would give $\langle N'(0),(1,0)\rangle=-1$.
These examples concern a removed regularity hypothesis. The stated normal
strain bound uses the actual $C^k$ array on the open window. The weighted
product rule places $\delta^d$ on the order-$d$ normal jet and
$\delta^{k-d}$ on the order-$(k-d)$ shape jet, including $k=0$ and
$\delta=0$.

For a genuine immersion, smoothness follows from the existing theorem on
the chart array and its exact native rescaling. There is also a local
alternative in the pinned dependency. `smooth_normed_frame_normal_projection`
takes a $C^k$ field $A$ of linear maps on the window and injectivity of
$A(y)$ at each point. Applied to $A=DF$, it supplies the projector
regularity without a numerical lower singular-value bound.

## Radius and the prescribed class

The original finite radius theorem fixes one smooth immersion, its finite
family of charts and compact subsets of their true targets, a positive
$\mu$, a tolerance and a finite order $J$. It then chooses one positive
radius. At every smaller scale, the native array at the actual observation
point is bounded through all orders $q\le J$ after division by $\mu$.
Thus each summand for the strain at $k\le J$ uses the same radius and the
admissible shape order $q=k-d$. Every later choice of the normal field and
its open neighborhood consumes this one price. An empty finite menu makes
the universal observation condition vacuous and still admits a positive
radius. The compact set need not itself contain a neighborhood of the point.
The open set for normality must map into the chart target under $y\mapsto
c+sy$. Only the subtraction of the center value in `nativePosition` uses
the center $c$ itself.

The manuscript's $\mathcal B=AE^t\mathrm{II}/\mu$ at lines 2521–2526
also contains the attained normal frame and strength multiplier. Uniform
bounds for that full map and its inverse require their own geometric
estimates. The initial radius here depends on the chosen immersion. Its
conclusion supplies no radius uniform over unknown later comparison maps.
The unsmoothed history cross and the quadratic self-Gram still contribute
to the total metric increment.

## Build evidence

The first joint NS/PN Lake run compiled the projected Hessian pairing.
At the next step the two pointwise field values were displayed as lambda
applications, and Lean could not rewrite the projected pairing inside
them. The chart module failed independently. The run exited one after
194.53 seconds with all eight source hashes unchanged, before the strict
queries. Its raw log has SHA-256
`db923e314909e01e3fb485c4c6b42993616205bd2fd04cdab80cb2a56e06c18e`.
[Joint receipt](Logs/strain-first/receipts.json) · [Joint Lake log](Logs/strain-first/lake.log).

The second joint build compiled the repaired projected jet proof. It then
stopped in the initial-radius consumer, at two nested norm instances and
the unfolding of the centered native position as a function on the open
window. The process exited one after 57.31 seconds. Its raw log has
SHA-256 `416b94111cdf5458935ef2d41e555b75e8e7ffe18cce10722ea53f156ea5d748`.
[Second joint receipt](Logs/strain-second/receipts.json) ·
[Second joint Lake log](Logs/strain-second/lake.log).

The third joint run compiled the projected array, its local jet estimate
and its finite-radius consumer, followed by a fresh strict process for
each. The ten projected queries cover six new producers, the original
native scaling and radius results, and the tangential/normal projection
regressions. Each matched its exact Lake source line and printed the three
standard axioms in the strict transcript. That transcript has SHA-256
`3f57a75ab6ed3cf7f1364bd61bee518df9f01383423872fa07bf0e750c1e0795`.
[Strict projected checks](Logs/strain-third/strict-ProjectedChecks.log) ·
[Joint receipt](Logs/strain-third/receipts.json) · [Independent audit](Logs/strain-audit.json).
