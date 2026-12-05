# Independent review of the local immersion and weighted initial estimate

## The same derivative determines the normal projection

On a genuine open window $O$, a $C^{k+2}$ map $F$ has a $C^{k+1}$
first derivative and a $C^k$ second derivative. Pointwise injectivity of
$DF(y)$ on $O$ permits direct application of the pinned
`smooth_normed_frame_normal_projection` to this actual derivative field.
Composing its $C^k$ normal projector with the actual Hessian yields the
$C^k$ field `Installation.nativeSecondFormArray F`. This argument uses
no global normal frame and does not select a chart-independent positive
singular-value threshold. The numerical estimates from PN2 still use the
computed jets of this particular projected array. The rank-changing example
in the projected audit shows the role of the immersion hypothesis.
[Projected audit](PROJECTED_NORMAL_AUDIT.md).

The normal displacement $Z$ is $C^{\max(1,k)}$ on $O$ and normal to this
same $DF$ throughout $O$. At grade zero differentiability is needed even
though the numerical sum charges only $Z(y)$. For
$F(t)=(t,t^2/2)$, take $Z(t)=(1+|t|)(-t,1)$. The field is continuous,
bounded on a small interval and normal everywhere. It fails to be
differentiable at zero. Lean's totalized `fderiv Z 0` is therefore zero,
while the normal–Hessian pairing on the unit direction at zero is one.
This rules out the differentiated normality identity under the proposed
weakening to grade-zero boundedness alone.

## The initial radius precedes the weighted budget

Fix the original immersion, its finite family of compact chart observations,
$\mu>0$, the tolerance $\epsilon>0$ and the finite grade $J$. The same
positive radius supplied by PN3 precedes every later width $0<\delta\le1$,
budget $B$, normal field $Z$ and order $k\le J$. At an observed $y\in O$,
the original `WeightedJetBound J δ O Z B` supplies a numerical price
$\delta^d\|D^d Z(y)\|\le B$ for every $d\le J$. For $d\le k$,
$\delta^k\le\delta^d$. Multiplying the bound already supplied by PN3 by
$\delta^k$ and applying the binomial identity gives

$$
\frac{\delta^k}{\mu}\|D^k\operatorname{normalMixedTensor}(F_s,Z)(y)\|
\le 2\epsilon B\sum_{d=0}^k {k\choose d}=2^{k+1}\epsilon B.
$$

Here $F_s$ is the same native position used to define the normality of
$Z$. Only $c+sy\in K_i$ is required for the observed point. The open
window is mapped into the true chart target, and may extend beyond the
compact set. The estimate on such observations alone gives no bound at
points whose physical image leaves $K_i$. An empty finite material family
admits a positive radius vacuously. For an empty window the original
weighted-jet predicate is equivalent to $0\le B$. Smoothness and normality
on a window are hypotheses distinct from this budget. [Original predicate](../Installation/Bridges.lean) ·
[Independent queries](Normal/LocalChecks.lean).

## Why the upper bound on the width matters

Take the smooth immersion $F(t)=(t,t^3/6)$ on the line, the identity chart,
the compact observation $K=\{0\}$, and center zero. After any positive
native rescaling $s$ its representative is $F_s(t)=(t,s^2t^3/6)$. The
field $Z_s(t)=(-s^2t^2/2,1)$ is genuinely normal throughout the line.
The mixed tensor on two unit directions equals $-2s^2t$, with derivative
$-2s^2$ at zero. On $O=(-\delta^{-2},\delta^{-2})$, for all sufficiently
large $\delta$ one has $\|Z_s\|\le2$ and
$\delta\|DZ_s\|\le s^2/\delta\le2$. Thus the original grade-one
weighted budget holds with $B=2$. For the already selected $s$, the left
side $2\delta s^2/\mu$ exceeds $4\epsilon B$ when $\delta$ grows. This
refutes the bound extended to arbitrary positive widths with the radius
chosen first. It leaves the claimed range $0<\delta\le1$ intact.

Neither the local projection regularity nor this initial-radius estimate
establishes the uniform correction for the successive comparison maps in
TeX lines 3499–3529. The historical cross term and the normal self-Gram
retain their separate derivative costs.

## Build evidence

The second joint build compiled local regularity of the shape and the two
local normal strain bounds. The initial weighted consumer depended on the
initial-radius producer, whose elaboration failed in that run. The local
check module therefore supplied no fresh strict transcript in this attempt.
[Second joint receipt](Logs/strain-second/receipts.json) ·
[Second joint Lake log](Logs/strain-second/lake.log).

In the third joint run, the four local producers and the empty-window
regression compiled in the package build and were checked by the fresh
strict compiler. The eight local queries also include the original
projection theorem, the original `WeightedJetBound`, and `Nat.sum_range_choose`.
For each one, the independently parsed strict name and axiom list match
its Lake source line. Every list contains exactly `propext`,
`Classical.choice` and `Quot.sound`. The strict local transcript has
SHA-256 `4d40b28f9cde393c0e214109480bfd4bcc9921bd0989c576b443ab72b7a9651c`.
[Strict local checks](Logs/strain-third/strict-LocalChecks.log) ·
[Independent audit](Logs/strain-audit.json) · [Reproducible source scan](Logs/strain-source-scan.json).
