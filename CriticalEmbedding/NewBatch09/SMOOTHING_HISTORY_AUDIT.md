# Independent audit of the smoothing price for the true history

## One smoothing operation at every order

Let `Wold` be the incoming position on the manifold, `S` its actual chart
smoothing, and `aobs` the observing chart. The norm being priced is that
of the full derivative of the coordinate history field
`z ↦ Wold(aobs.symm z) − S(aobs.symm z)`. The order `m`, smoothing width
`b`, original kernel, partition, indexed charts and cutoff functions are
unchanged over the observations and the orders `j≤J≤m`. Every active
cutoff is one on the required double-radius ball, the ball stays in its
chart target and the incoming source price is for the actual derivative
of order `m+3` there. These are genuine input conditions confined to the
requested observations. Neither a bounded number of active terms at one
point nor smoothness alone supplies a uniform overlap or source price.
[Original displacement moments](../Convergence/Smoothing/DisplacementMoments.lean).

On the observation set `Q`, the original moment estimate at order `j`
contains the factor `(δ/u)^j h^(ε(m+2−j))`. The width condition
`δ/u≤h^ε`, with positive `u,δ,h`, bounds this by `h^(ε(m+2))`. It pays
for the same power at grade zero and the largest admitted grade. The
anonymous width test sets `m=J=j=1`, `h=1/2` and `ε=1`. At ratio one,
the expression is `1/4`, whereas the desired power is `1/8`. At ratio
`1/2` it is exactly `1/8`. This compares the actual scale factors in the
estimate. It does not assert a lower bound on any smoothing error.
The original norm identity relates the order-`j` jet of the full
velocity to the order-`j+1` jet of the position discrepancy. The
common price is

```
uniformMomentCost m L CP CT 0 BW · u² · h^(ε(m+2)).
```

Here `BW` pays the incoming position and zero is the unused tensor-price
argument of the original joint cost. All position, transition, overlap,
source and width requirements are independent of the resulting history
estimate. In particular the price remains nonnegative when `Q` is empty.
[Original common cost](../Convergence/Smoothing/UniformMomentCosts.lean) ·
[Width relation](../Convergence/ErrorTransferJets.lean).

## Why both physical representatives matter

On a neighborhood of each observation, `F` represents
`(Fstar+μ Wold)∘aobs.symm` and `Fbar` represents
`(Fstar+μ S)∘aobs.symm`. The same reference and the signed nonzero `μ`
therefore give `Werr=(Wold−S)∘aobs.symm` as germs, using the actual
equation `F−Fbar=μ Werr`. Derivatives of every finite order agree at
that point. The two transfer statements need no chart regularity outside
its target. Smoothness of the supplied global Euclidean maps remains an
explicit hypothesis of the final metric consumer.
[Original physical difference](../Correction/Phase1/PhysicalDefectBounds.lean).

For a concrete failure with different references, take a real material
line, the identity observation chart, `Wold=0`, and therefore `S=0` for
the actual linear smoothing. With `μ=1`, use reference zero for the
current map and reference `−t` for the comparison. Then `F=0`,
`Fbar(t)=−t` and `Werr(t)=t` satisfy the exact difference equation.
The physical history has unit derivative while the smoothed discrepancy
has derivative zero. If the scale is zero, even a common reference and
identical physical maps permit that same arbitrary history field. The
anonymous Lean consumer also checks that equality of the zero map and
the identity merely on `{0}` leaves their derivatives different at zero.
This singleton example concerns an arbitrary observation set. For the
closed support of a smooth forcing, equality on its nonzero open set
and continuity of the relevant jets may extend equality to its closure.

The observation set lies inside the target of the actual chart. A
partial homeomorphism only prescribes smooth chart behavior there. Its
total inverse elsewhere cannot be used as a globally smooth physical
coordinate map. Local finiteness of the actual partition and a uniform
bound on the active chart count at the observed points are sufficient.
For `n>0`, finitely many compact chart cutoffs cannot have plateaux
covering all of `ℝⁿ`. No such global arrangement is an input here.

## Output for the prescribed metric

The chart smoothing supplies the history price on `tsupport W` of the
finite image forcing `W`, distinct from the incoming position `Wold`.
The same location is used in the physical germs, in the plateau and
source estimates, and in the supported history estimate fed to HC. The
original `g` remains independent of both maps. The actual update uses
`F+μN`, where the canonical displacement is generated from `Fbar`, the
actual strengthened columns and this `W`. With the original position
price `P` and the newly produced history price `H`, the full-tensor
uncompensated residual change costs `2^J((P/δ)²+2H(P/δ))` through grade
`J` on the whole Euclidean material space. A common shape floor, the
image and normality conditions, the other physical tables, and both
coordinate identifications still have to come from the construction.
This supply of `H` concerns a single actual observing chart and does not
establish the full global correction or the embedding theorem.
[Supported metric change](Normal/FrameMetricChangeBudget.lean).

## Kernel evidence

The consumer requests four complete public types and eight kernel axiom
reports, including the original moment, common-cost, width and physical
difference theorems. Two anonymous proofs exercise the nonzero-scale,
observation and width conditions. The first Lake build reached the final producer and stopped on the
partition binder `π`. That token is scoped bundle projection notation in
the opened `Bundle` namespace. The complete source difference on retry is
the consistent renaming of that binder and its dependent names to `part`
and `hpart`. The mathematical type stayed the same. The first raw log and
its four exact snapshots and driver remain available.
[First diagnostic](Logs/smoothing-history-first/lake.log) ·
[First snapshots](Logs/smoothing-history-first/source-snapshots.json).

The second Lake build completed 3,994 jobs in 32.98 seconds. Four fresh
warnings-as-errors processes then checked the sources in 6.59, 3.30, 9.42
and 6.12 seconds. All five exited zero. The independent validator rebuilt
the local project import list from the root and the consumer, using each
attempt's own four source snapshots. All 105 project hashes and the three
build controls matched the respective frozen inputs. The strict consumer
and source-located Lake reports matched all four complete types and all
eight distinct queries. Every queried declaration depends exactly on
`propext`, `Classical.choice` and `Quot.sound`. The strict consumer log has
SHA-256 `d4a4fbf02c4f5a93181939dbff8733883a0637d6b3a8502a2eeffa8f308a062c`.
[Successful receipt](Logs/smoothing-history-second/receipts.json) ·
[Strict consumer](Logs/smoothing-history-second/strict-SmoothingHistoryChecks.log) ·
[Validator](Verification/validate_smoothing_history.py) ·
[Audit](Logs/smoothing-history-audit.json) · [Per-declaration scan](Logs/smoothing-history-source-scan.json).
