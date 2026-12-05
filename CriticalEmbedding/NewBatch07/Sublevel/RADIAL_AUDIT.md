# Independent audit of a common radial estimate over every tail value

The C6–C7 signatures in `RADIAL_BLUEPRINT.md` were registered in Issue 1 comment `7443772892`. This initial review covers the specified mathematical interfaces and the independent consumer source. Compilation of the new declarations and the check file must be verified separately.

## Degrees and the uniform constant

Fix a polynomial $Q$ in $k+2$ variables with commutative semiring coefficients, one coefficient homomorphism $\varphi$, and a tail assignment $v$. The polynomial $B_v=\mathrm{partialEvalBivariate}(Q,\varphi,v)$ has outer variable $y=X_0$ and inner variable $x=X_1$. The degree of its outer polynomial and the degree of **each** inner coefficient polynomial are at most the total degree of $Q$. Ring homomorphisms may annihilate coefficients, so they can lower these degrees. C6 needs neither injectivity of $\varphi$ nor a nonzero polynomial. In particular, input zero has outer and inner natural degrees zero. A subsingleton coefficient semiring makes every input polynomial zero.

For C7 take real coefficients and the identity coefficient map. Fix $n>0$, $R_x,R_y,c>0$ and $i,j$ with $j+i=n$. Assume $\deg_{\mathrm{tot}}Q\le n$ and that the **actual** outer-$j$, inner-$i$ coefficient of $B_0$ has modulus at least $c$. All tail assignments have that same coefficient by the top-degree result, including assignments arbitrarily far from the anchor. C6 supplies the two degree inequalities for each $B_v$. The rectangular estimate gives, for every $v$ and every $t\ge0$,

\[
 \left|\{(x,y)\in [-R_x,R_x]\times[-R_y,R_y]:|Q(y,x,v)|\le t\}\right|
 \le \left(\frac{D(n,R_x,R_y)}{c}\right)^{1/(2n)}t^{1/(2n)}.
\]

The vertical coordinate is first in the argument of $Q$. The same $c$, two radii, degree and constant $D$ work before quantifying over $v$ and $t$. The measured set is a subset of the real two-coordinate radial plane for a fixed tail. A possibly infinite total reference measure on the tail is irrelevant to this estimate, and integrating over tails would need its own measure and finite mass or a suitable density. At $t=0$ the radial sublevel has measure zero. At $n=0$ the displayed inverse exponent is undefined mathematically. A nonzero constant polynomial instead has empty sublevel at $t<c$. If the total degree is strictly below $j+i$, the selected coefficient vanishes and cannot satisfy the positive-floor premise.

## Independent examples

* The actual real family $Q(y,x,s)=2y+x+s$ distinguishes both coordinates: the outer first-order coefficient is $2$ and the inner one is $1$. Its constant term ranges over all of $\mathbb R$. The anonymous C7 consumer in `ChecksRadial.lean` fixes $n=j=1$, $i=0$, $c=2$ and the unit square, and asks for the area bound on the literal set $|2y+x+s|\le t$ for any $s,t$ with $t\ge0$.
* The zero polynomial and arbitrary polynomials over a subsingleton source coefficient semiring are separate anonymous C6 consumers. They compare all inner coefficient degrees to zero, including coefficients outside the support.
* Removing the total-degree premise while retaining a positive coefficient at tail zero can invalidate the area bound. Take $Q(y,x,s)=(1-s)x$ and test outer order zero and inner order one. At tail zero the coefficient is one. At tail one the polynomial vanishes on the entire unit square, of area four, even at threshold zero. The total degree is two while the selected orders sum to one. The check file contains the two exact specializations. Likewise, $X_0^jX_1^iX_2$ retains a tail coordinate after selecting the specified powers.

Applying this result to the paper requires the actual determinant as a common polynomial, with the indicated total-degree budget on all retained variables and the actual anchored coefficient floor. Holding angular parameters in a fixed coefficient ring may be appropriate if the geometric construction proves it. A bound on the two radial degrees after freezing other data does not on its own yield the required total-degree bound. The result supplies neither the Hessian identity nor a physical law for the angular or tail variables.

## First strict attempt

`BivariateSpecializationDegree` exited 1 when identifying the selected polynomial coefficient. After two coefficient-of-map rewrites, Lean still required identification of the `Polynomial.mapRingHom` application with the corresponding `Polynomial.map` expression. The `UniformRadialSublevel`, `ChecksRadial` and combined check commands were skipped because of that failed dependency. This attempt admits no C6 or C7 declaration. The successful separate bridge check concerns the eight preceding declarations.

## Corrected production and consumer verification

After the `mapRingHom` correction, both production sources passed strict Lean checking. The first executed `ChecksRadial` then failed in three consumer expressions, where normalization of a finite index hid the explicit successor form needed to evaluate a tail coordinate. That attempt is archived in `Verification/attempt-radial-retry1/`. The revised check expands `finSuccEquiv` and `Fin.cons` at their explicit successor indices before ordinary simplification. It passed strict Lean checking at source SHA-256 `3fd3ffc7c515d0c132960aff8f6c1179a2dac62411ee398de60e959327c0101b` with all four original consumers, including the varying-tail family and the example isolating the total-degree assumption.

All 14 bridge/radial gate commands exited zero. The two radial queries and the combined ten bridge/radial queries report exactly `Classical.choice`, `Quot.sound` and `propext`, as do all 129 cumulative public queries. The verified dependency graph includes direct edges from C7 to the actual specialization identities, the degree bound and the bivariate area estimate. The independent check is recorded in `Verification/run-bridge-radial-2026-12-05/INDEPENDENT.md`.
