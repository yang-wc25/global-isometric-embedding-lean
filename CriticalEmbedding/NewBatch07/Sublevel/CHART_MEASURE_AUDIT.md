# Independent audit of inverse-chart measure bounds

The proposed CH1–CH3 interfaces in `CHART_MEASURE_BLUEPRINT.md` give the claimed inequalities under their stated assumptions. This initial review checks the mathematics and the fixed Mathlib APIs. Compilation and declaration-level checks for the new modules require their own receipts.

## Direction of the two comparisons

Let $d=\dim_{\mathbb R}E=\dim_{\mathbb R}F$ and let $H_E,H_F$ denote the top-dimensional Hausdorff measures. Both are additive Haar measures in the given norms, including in dimension zero. For a map $v:E\to F$, write $\nu=a H_F$ and $H_E=b\mu$, using the positive finite Haar normalization factors. On any subset $S\subseteq E$ where $v$ is $L$-Lipschitz,

\[
 \nu(v(S))\le ab L^d\mu(S).
\]

The Hausdorff image inequality is an outer-measure inequality and accepts arbitrary $S$. The normalization $ab$ depends only on the spaces, norms and two measures. In the pushforward application the Lipschitz map goes **from the target back to the source**. One uses CH1 with the spaces and measures interchanged, equivalently $\mu=a' H_E$ and $H_F=b'\nu$, giving $\kappa=a'b'$. Both normalization factors are fixed before choosing a chart, a guard or a Lipschitz constant.

For a forward map $f:E\to F$ and left inverse $g$ on $K$, test the measure inequality on a measurable target set $T$. The exact identity is

\[
 K\cap f^{-1}(T)=g\bigl(f(K)\cap T\bigr).
\]

Indeed each point on the left is $g(f(x))$, and any point on the right comes from some $x\in K$ with $f(x)\in T$. Thus the inverse bound on $f(K)$ gives $(\mu|_K).\mathrm{map}(f)(T)\le\kappa L^d\nu(T)$. No measurability of the image $f(K)\cap T$ is needed for this step. `Measure.map_apply_of_aemeasurable` only requires forward measurability with respect to the restricted source measure. `Measure.restrict_apply'` uses measurability of $K$ and applies even if the total extension of $f$ outside $K$ makes $f^{-1}(T)$ nonmeasurable. An open partial homeomorphism supplies the needed restricted measurability by continuity on its source and `ContinuousOn.aemeasurable`.

For a density bounded by $D$ almost everywhere on $\mu|_K$, the weighted measure is $(\mu|_K).\mathrm{withDensity}(\rho)$. It is at most $D(\mu|_K)$ and is absolutely continuous with respect to $\mu|_K$. This gives forward measurability for its pushforward and multiplies the coefficient by $D$. A nonnegative real-valued continuous density on a compact guard has a finite choice of $D$, including when the guard is empty.

## Compactness, regularity and edge cases

For a compact $K\subset e.\mathrm{source}$, continuity of $e$ on its source makes $e(K)$ compact. Its points belong to the open target. At each such point the assumed $C^1$ regularity of $e^{-1}$ gives a Lipschitz bound on a neighborhood by `ContDiffAt.exists_lipschitzOnWith`. Restricting these neighborhoods to $e(K)$ and applying `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` gives a single $L$ on the image. This argument also applies to disconnected guards. Requiring the same local Lipschitz property on the image itself already suffices. Compactness is used to produce the common constant and the measurable guard. The explicit-$L$ interface needs only the local inverse law, an actual bound on the image and restricted forward measurability on the measurable guard.

| Case | Required behavior |
|---|---|
| $K=\varnothing$ | The restricted source and its pushforward are zero. The existential positive coefficient can be chosen freely. |
| $d=0$, including $L=0$ | The natural power is $L^0=1$. Both spaces consist of one point. The ratio of their positive Haar masses can still be arbitrary. |
| $d>0$, $L=0$ | The inverse takes a single value on $f(K)$. Its left inverse law forces $K$ to contain at most one point. Its Haar mass is zero, consistent with the exact coefficient $\kappa L^d=0$. |
| A strictly positive coefficient is requested | Enlarge the nonnegative coefficient, for example to $1+\kappa L^d$. This avoids a positivity claim about $L$ or the guard. |

## What a chart caller still has to establish

* **Regularity.** On $K=[-1,1]$ the homeomorphism $e(x)=x^3$ pushes Lebesgue mass $2t^{1/3}$ into $[-t,t]$ for $0<t\le1$. Its ratio to the target mass is $t^{-2/3}$, which is unbounded. A mere homeomorphism can therefore fail the domination conclusion on a compact guard.
* **Scale uniformity.** For $e_h(x)=hx$ and $0<h\le1$, with the same guard and usual Lebesgue measures, the test set $[-h,h]$ receives mass $2$. Every domination coefficient must be at least $1/h$. All the inverses are smooth. A common bound across a family requires actual family-level control.
* **Normalization.** For the identity chart on a positive-measure guard and $\mu=N\nu$, $N>0$, every domination coefficient is at least $N$. The comparison constant can reflect both chosen Haar normalizations. The case of a single space with the same two measures admits the normalization factor one.
* **Intrinsic dimension.** CH1 and CH2 compare two Haar coordinate models of the same dimension. Suppose a $d$-dimensional ordinary host lies in a $D$-dimensional ambient space with $D>d$. Its sampling law can charge a set of zero ambient $D$-dimensional Haar measure. For instance, the inclusion $x\mapsto(x,0)$ sends Lebesgue measure on $[0,1]$ to a line segment of mass one and two-dimensional Lebesgue measure zero. Applying the chart bound requires the actual intrinsic $d$-dimensional reference measure and its chart representation. The manuscript's geometric construction must establish that representation, or the corresponding surface-measure comparison, for its actual host.

These comparisons identify the chart, guard, and common parameter or scale estimates that a geometric application must supply. They provide no law for the original sampled parameters.

## Review of the implemented declarations

The three draft modules contain seven public declarations. CH1's `exists_haar_lipschitz_image_factor` places its normalization before every map, set and Lipschitz constant. `haar_lipschitz_image_le_self` proves the exact factor one for a single Haar measure. CH2's `exists_inverse_map_haar_factor` calls CH1 with the measures and dimension equality reversed. The separate weighted pushforward lemma applies to the very same measurable map and transports its restricted-source measurability by absolute continuity.

CH3's private helper obtains a neighborhood from each actual inverse $C^1$ germ on the compact image and uses the compact local-to-global Lipschitz theorem. `exists_compact_inverse_chart_bound_of_germs` chooses $1+\kappa L^d>0$. `exists_compact_inverse_chart_bound` obtains these germs from the open target. `exists_compact_inverse_chart_weighted_bound` uses the identical source guard and chart, bounds $\rho$ on that guard, and chooses $1+DC>0$ even when the density vanishes. These conclusions follow the declared source interfaces. Their strict Lean results are separately checkable once the build and axiom receipts exist.

## Subsequent strict verification

All three chart modules passed strict Lean compilation. Each current source hash matched its unchanged successful receipt. The final CH3 SHA-256 is `a14789091301a296a4c4f6b3124ab60d9ef2454abad3aae8a701fb83054664aa`. The `ChecksFourth` raw output contained all seven manifest declarations. Each reported exactly `Classical.choice`, `Quot.sound` and `propext`. Its SHA-256 is `27e9eeb5f41569716a603eba9661071478239ede661b1fee6834abc16819dd19`. Independent parsing of the combined 111-root `AllChecksNext` log found the same three axioms at each declared root. Its raw output has SHA-256 `484c61260499ba0d7629127e4dbcf19654e2452f327cfce2020f4567886271b2`.
