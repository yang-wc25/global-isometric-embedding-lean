# One successful tuple for both widths

The local-lemma argument in lines 2910–2927 elects a single tuple of raw angular and radial draws. Its conditional-probability induction is valid because a bad event is independent of the **whole block** of raw variables used by its nonneighbors. The induction also proves that every avoidance event on which it conditions has positive probability. This handoff concerns original Correction #8's Q02.05, whose recorded inputs are Q02.02–.04 and Q04.04. It adds no Lean declaration, claim or node. The checked manuscript is commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. [Local lemma and election](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2910-L2927) · [Original dependency record](../Correction/Phase1/dependencies.json)

## Which events form the finite graph?

Fix \(h\), the finite strata and the buffered grid at both widths. Each raw label includes its chart, site, window, width and cubature stratum. Distinct labels have independent draws, even at one spatial site. Each draw may have a joint angular/radial density. No factorization within that draw enters the graph argument. The computed cubature weights can depend on several draws from a site. They, the fitted amplitudes and the later target \(-E_{40}/A_0\) do not occur in these bad events. See lines 2801–2830. [Normalized cubature audit](NORMALIZED_CUBATURE_CONDITIONING_AUDIT.md)

* For each label \(\ell\), take **one** event that some \(j\ge1,\ i\in\mathbb Z\) violates the Diophantine inequality for \(r_\ell\). This is a countable union of measurable interval preimages in the single raw coordinate. Grouping all failures at \(\ell\) preserves the estimate \(C_P h^{\eta-\sigma}\) of lines 2846–2851 and gives one graph vertex per label.
* For each preassigned nearby signed tree with at least two distinct surviving labels, test its nominal determinant at the deterministic reference point. The finite leaf list, signs, enlarged cluster and buffers are chosen before sampling, including trees whose eventual forcing support is empty. The nominal determinant is a measurable function of the listed raw labels. A reference spatial point supplies fixed geometry, without a new random angular draw. The four units of weight allow at most four leaves, hence four raw coordinates. Canceled and repeated labels may be kept in this upper bound. Lines 2882–2894 bound the probability by \(C_P h^{c_*\eta-2d_v\sigma}\). The transfer in lines 2896–2908 then supplies the actual support gap under its separate strict margin. [Preassigned tests and transfer](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2832-L2908)

For each event \(A_i\) let \(L_i\) be its finite raw-coordinate support, with a measurable event on this block whose pullback equals \(A_i\). Join distinct vertices when their supports intersect. If \(R\) is any set of nonneighbors of \(i\), then \(L_i\) is disjoint from \(\bigcup_{j\in R}L_j\). The product law makes the two coordinate blocks independent. In particular \(A_i\) is independent of \(\bigcap_{j\in R} A_j^c\), including when the sets \(L_j\) overlap each other. This is exactly the joint statement needed below.

## How to condition without assuming a denominator is positive

Take any finite such family. Write \(p\) for a common upper bound on the bad-event probabilities, \(D\ge1\) for an integer upper bound on vertex degree, and \(x=1/(D+1)\). From \(e p(D+1)<1\) and \((1+1/D)^D<e\) one gets
\[
 p < \frac{1}{e(D+1)} < \frac{1}{D+1}\left(\frac{D}{D+1}\right)^D
     = x(1-x)^D.
\]
Only the resulting weak inequality is used in the induction, together with \(0<x<1\).

Let \(H_S=\bigcap_{j\in S}A_j^c\). By induction on \(|S|\), prove both
\[
 \Pr(H_S)\ge(1-x)^{|S|}>0,\qquad
 i\notin S\ \Longrightarrow\ \Pr(A_i\mid H_S)\le x.
\]
At \(S=\varnothing\) these follow from total mass one and \(p\le x\). For \(S\ne\varnothing\), remove one vertex \(j\). Positivity at the preceding size allows multiplication by \(\Pr(A_j^c\mid H_{S\setminus\{j\}})\ge1-x\), which establishes the first inequality at the new size before any division by \(\Pr(H_S)\).

For the second inequality, split \(S=R\sqcup N\) into nonneighbors and neighbors of \(i\). If \(N\) is empty, the joint independence just proved gives \(\Pr(A_i\mid H_S)=\Pr(A_i)\le p\). This case requires no invocation of the induction hypothesis at the current size. Otherwise enumerate \(N=\{j_1,\ldots,j_b\}\), \(1\le b\le D\). In the chain rule for \(\Pr(H_N\mid H_R)\), every conditioning set \(R\cup\{j_1,\ldots,j_{r-1}\}\) has size strictly less than \(|S|\). Each factor is well-defined and at least \(1-x\). Hence
\[
 \Pr(A_i\mid H_S)
 =\frac{\Pr(A_i\cap H_N\mid H_R)}{\Pr(H_N\mid H_R)}
 \le \frac{\Pr(A_i\mid H_R)}{(1-x)^b}
 \le \frac{p}{(1-x)^D}\le x.
\]
Taking \(S\) to contain every vertex proves positive probability of avoiding the entire finite collection. In the no-edge case the same joint independence yields the exact product \(\prod_i (1-\Pr(A_i))\), positive whenever each \(\Pr(A_i)<1\). An empty event family has avoidance probability one. These cases require no maximum over an empty family and avoid the choice \(x=1\) when \(D=0\).

## Where the local count and the strict power are used

The geometric work at lines 2832–2844 confines all leaves, including canceled ancestors, to a cluster of diameter \(C d_1h^{-\nu}\). The fine-grid spacing is \(d_2h^\delta\), and \(d_1/d_2=h^{-\beta}\). A ball of the enlarged cluster size contains at most \(N_{\rm loc}=C_P h^{-n(\beta+\delta+\nu)}\) labels after counting chart overlap, windows and strata. To count neighbors, pin one of the at most four raw labels of the first event. Every tree containing it has its remaining leaf positions in a ball of this same order around that label. Ordered leaves, tree shapes and signs, a cluster center and a possible reference site can be overcounted there. Cluster localization and the grid count give the manuscript's conservative bound \(D_h\le C_P N_{\rm loc}^{12}\).

Put \(\alpha=\min(\eta-\sigma,c_*\eta-2d_v\sigma)\) and \(\lambda=12n(\beta+\delta+\nu)\). Lines 3225–3235 choose \(\alpha>\lambda\). With the late orders and \(P\) fixed, \(p_h\le C_P h^\alpha\) and \(p_h(D_h+1)\le C'_P(h^\alpha+h^{\alpha-\lambda})\to0\). For all sufficiently small \(h\) the local lemma applies. Its success probability may depend on \(h\) and on the number of vertices. Positive mass for each such finite construction supplies one tuple at both widths, before the old quartic demand is evaluated. [Election of exponents and late orders](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3222-L3250)

## Why a check of pairwise independence would fail

Give \(\mathbb F_7^2\) the uniform law and take the eight lines through the origin as bad events. Each has mass \(7/49=1/7\), and two different lines meet only at the origin, of mass \(1/49\). They are pairwise independent. Every vector belongs to at least one of the lines, so the probability of avoiding all eight is zero. An empty dependency graph inferred from pairwise tests would even pass the numerical criterion with upper bound \(D=1\), since \(2e/7<1\). The manuscript obtains joint independence by restricting the original independent coordinates to disjoint blocks. The example exhibits the error in weakening that hypothesis.

## Direct Mathlib inputs

At Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, three declarations in `Probability/Independence/Basic.lean` supply the coordinate argument. `ProbabilityTheory.iIndepFun_pi` takes a finite index type, a probability law per index and an a.e.-measurable map on each coordinate. Taking identity maps gives joint independence of raw coordinate evaluation. `iIndepFun.indepFun_finset` (line 803) takes two disjoint finite index sets, a jointly independent family and measurable coordinate maps. It gives independence of the two restricted tuple maps. `IndepFun.measure_inter_preimage_eq_mul` (line 651) then factors the probability of the intersection of their measurable preimages. For the second preimage use the intersection of the nonneighbor complement events pulled back to their common union of coordinates. Original #8 still owns the application to actual labels, guards, degrees and margins. B07's mixed probability estimate is one input to that application. [Product coordinates](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Probability/Independence/Basic.lean#L889-L899) · [B07 scope](../NewBatch07/Sublevel/MIXED_POWER_BLUEPRINT.md)
