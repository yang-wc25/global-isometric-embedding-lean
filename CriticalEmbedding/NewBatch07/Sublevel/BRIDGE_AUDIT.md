# Independent audit of the ordinary-area and polynomial bridges

The graph in `FOLLOWUP_BLUEPRINT.md` was registered in Issue 1 comment `7443524185`. This review covers two uses of previously developed tools. One applies the Hausdorff measure comparison to the actual ordinary chart. The other exposes two variables of an actual multivariate polynomial and tests what happens to its coefficients after evaluating the remaining variables. The initial review is of the source and proposed checks. Strict build and axiom receipts for these eight declarations are separate from the earlier 119-root packet.

## Ordinary chart and its intrinsic area

`OrdinaryHostMeasure` uses the original `ordinaryImmersionChart H S hfirst row col seed`. Its parameter space is $Z=\mathrm{RectPivotData}(k,2,2)\times F$, the forward map is $\sigma(u)=(e(u)).\mathrm{val}$ in $E$, and the ambient readout is `ordinaryImmersionRead H row col`. The caller supplies the compact guard $K\subseteq e.\mathrm{source}$ and the original analyticity hypotheses for $H,H^{-1}$. On every guarded point the existing `ordinaryImmersionChart_split_derivative` supplies actual forward and readout analyticity and an eventual identity for their composition. Evaluating that identity at the point gives the required left inverse. The source recovers forward $C^1$ on the open source by `AnalyticOnNhd.contDiffOn` and uses the actual inverse germs on $\sigma(K)$.

Both estimates compare the pushed-forward model Haar measure and Hausdorff measure of **dimension $\dim Z$ in $E$, restricted to $\sigma(K)$**. The weighted upper bound uses the same $K,\sigma,\sigma(K)$ and the supplied nonnegative density on $K$. The chart, density, and compact guard have not been selected afresh. These estimates supply neither a Jacobian identity nor the manuscript's normalization of its physical sampling law. Their constants belong to this fixed chart and guard. Zero density and an empty guard are covered by the earlier compact comparison.

## What the degree argument gives

Let $X_0=y$ be the outer variable and $X_1=x$ the inner one. Taking the $y^j$ coefficient and then the $x^i$ coefficient of $Q$ gives a tail polynomial $B$. If $B\ne 0$, both selections are nonzero before taking the next coefficient. The two existing coefficient-degree inequalities give

\[
  \deg_{\rm tot}(B)+i+j\le\deg_{\rm tot}(Q).
\]

Thus $\deg_{\rm tot}Q\le j+i$ forces $B$ to be its own constant term, including when $B=0$. If the total degree is strictly less than $i+j$, the same inequality rules out a nonzero $B$. When $i=j=0$ the premise requires total degree zero. A zero polynomial and a trivial coefficient semiring are legitimate input cases. These arguments use natural-number degrees and hold without a division, a characteristic assumption or an assumption that a selected coefficient is nonzero.

Two evaluations of $B$ agree for different tail values and the **same coefficient ring homomorphism** $\varphi:R\to S$. For example, a polynomial in the displayed variables that is constant with value $t\in\mathbb N[t]$ can evaluate differently under the coefficient homomorphisms $t\mapsto0$ and $t\mapsto1$. The independence result keeps $Q,j,i$ and $\varphi$ fixed.

## Which coordinate is specialized where

`partialEvalBivariate` first exposes $X_0$ with `finSuccEquiv`, then exposes $X_1$ inside its coefficients, and then evaluates the tail. The resulting actual nested polynomial satisfies

\[
  \operatorname{eval}_y(\operatorname{map}(\operatorname{eval}_x)\,P_v)
     =Q(y,x,v),\qquad (P_v.\mathrm{coeff}\ j).\mathrm{coeff}\ i=B(v).
\]

The value and coefficient identities require no degree bound. The bound is needed when replacing the tail value $v$ by another $u$. In a determinant application the required total degree is in **all retained polynomial variables**, including the proposed tail coordinates. A radial degree bound after fixing the angles does not by itself prove that joint bound if angular variables are also left free in products such as $\alpha u$. The actual polynomial representation, the fixed coefficient map and the requisite total degree must be justified by the geometric producer.

`ChecksBridge.lean` contains exactly eight public axiom queries and uses private or anonymous declarations for the examples. Its real cubic is $xy^2+3x^2y$. The outer-two/inner-one coefficient is $1$ and the outer-one/inner-two coefficient is $3$. At $(x,y)=(2,3)$ its value is $54$; the reversed input gives $66$. The cubic also uses no tail variables ($k=0$). Separate anonymous instances apply the interface at $i=j=0$ to a constant over arbitrary commutative semirings, and to the zero polynomial at higher selected orders. Finally $Q=X_2$ has different zero-order coefficients at tail values zero and one. This last example exhibits precisely why a degree hypothesis is needed for tail independence.

These coefficient results identify the represented variables and give a top-degree independence property. To obtain the manuscript's particular determinant coefficient one still needs its actual representation, homogeneity or top-degree computation and the identification with $c_1^{n-2}c_2^2 D^2p_z(u)[u',u']/2$. The new general algebra does not identify the physical frames, Hessian or distribution.

## First strict run

`TopCoefficient`, `BivariateSpecialization` and `OrdinaryHostMeasure` each compiled with warnings treated as errors. Their current source hashes matched their unchanged successful records. The eight public declaration queries all printed the three standard axioms, but the aggregate check file exited 1. The initial proof script for the cubic coefficient test left two arithmetic goals and one unused simp argument; the raw output has SHA-256 `aca45f4fc6c47dbf56fd201ee26d390912c9504ba14bb7a730861a5ed416266c`. The numerical and directional assertions remain in the revised check. Its full strict verification is pending.

### Successful strict retry

The revised check first extracts the coefficients of the two outer polynomial terms, then normalizes the remaining arithmetic. `ChecksBridge` exited zero with warnings treated as errors, including all anonymous consumers of the actual cubic and degenerate cases. Its unchanged source SHA-256 was `8be0649298e1ae53f7319f26048a93292d37598cb37784876546606512479c39`. Independently parsing its complete raw output found exactly the eight queried names and exactly `Classical.choice`, `Quot.sound` and `propext` for each. The raw output SHA-256 is `288425ea7b8c889d6e531e78dc50569dfee79c708e9eb912785b6425da7fb137`.

## Combined bridge and radial verification

The corrected eight-query bridge check passed again through the combined ten-query check. All 14 explicit bridge/radial gate commands exited zero. The native cumulative check obtained the three standard axioms for all 129 public declarations. The independent dependency traversal reached both ordinary chart bounds through the actual chart-germ helper and their respective compact immersed comparison. It also reached the private single-head evaluation helper from the bivariate specialization. Source hashes, raw outputs and scope are recorded in `Verification/run-bridge-radial-2026-12-05/INDEPENDENT.md`.
