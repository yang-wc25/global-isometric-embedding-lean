# Which phase data survive the fourth-order average?

The fourth-order calculation uses two operations on the same realized packets. To compute the old neutral tensor \(E_{40}\), a finite product of cyclic groups extracts the coefficient whose **integer** label vector is zero. To solve the remaining pure forcings, the one-site operator needs the actual signed integer \(m\) and the associated spatial phase. Two terms in the displayed fine forcings show exactly where reducing this information modulo three would fail. The manuscript already distinguishes the two operations. This is a mathematical handoff to original Correction #8 for Q04.01–.03. It adds no Lean declaration or project node. The paper revision is `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. [Integer product rule](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2832-L2844) (neutral projection at lines 3119–3127).

## What the sampled phase average determines

Fix the jointly successful sites at both widths. Write \(I_o,I_f\) for their old and fine label sets. A label includes chart, site, window, width and cubature stratum. A word carries \(k\in\mathbb Z^{I_o}\oplus\mathbb Z^{I_f}\). Conjugation gives \(-k\), multiplication adds vectors, and the chosen complex-linear response at a given signed carrier commutes with multiplication by a constant auxiliary phase. Observation differentiation also commutes with that constant. A canceled ancestor may still restrict the envelope or its support. Multiplication of the actual spatial scalars accounts for their quadratic chirps after chart pullback. See lines 2801–2807. [Returning to an anchor, lines 3129–3148](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3129-L3148)

For a finite expression \(F(s)=\sum_k T_k s^k\), average over \(G=\mu_5^{I_o}\times\mu_3^{I_f}\), with one independent constant per label. The coefficient multiplying \(T_k\) is
\[
 |G|^{-1}\sum_{a\in G} a^k
 =\prod_{i\in I_o}\mathbf1_{5\mid k_i}
  \prod_{f\in I_f}\mathbf1_{3\mid k_f}.
\]
Through weight four, an old primary costs one and a fine primary costs two. Thus each old coordinate has magnitude at most four and each fine coordinate at most two. Within those bounds the displayed product equals \(\mathbf1_{k=0}\). For any unit phases \(s\), finite linearity with tensor coefficients gives
\[
 |G|^{-1}\sum_{a\in G}F(sa)=T_0.
\]
Indeed each averaged monomial acquires the fixed multiplier \(s^k\), which is one for the surviving integer vector. Translation invariance of the finite group alone would prove invariance only for \(s\in G\).

The same bounds allow nonzero coordinates to collide on restriction to \(G\). For a fine coordinate \(a\in\mu_3\), \(a^2=a^{-1}\). The Laurent polynomial \(s^2-s^{-1}\) vanishes on this finite set and has value two at \(s=-1\). Both exponents lie within the fine bandwidth. Thus all values on the averaging group together still cannot reconstruct these two signed coefficients. The zero test above remains exact.

## Two different signed carriers in the actual forcing

Set \(t=\sqrt h\). The single position in lines 3103–3114 is \(tX+t^2(Y+P)+t^3(Z+R)+t^4U\). The fine primary \(P\) and the old correction \(Y\) each enter with weight two. Write \(Y_0\) for the global old mean normal position contained in \(Y\). It is neutral under auxiliary old phases. Its velocity contributes whenever the relevant pairing is nonzero. For a fixed fine label \(f\), write \(P_f\) and \(\overline{P_f}\) for the two signed components, absorbing the fixed real-part normalizations into them. [Three actual forcings, lines 3180–3193](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3180-L3193)

| Word | Source | Weight | Integer tag |
|---|---|---|---|
| \(-G(dP_f,dP_f)\) | Bilinear self-double in \(-G(dP,dP)\) | \(2+2=4\) | \(+2e_f\) |
| \(-2G(dY_0,d\overline{P_f})\) | Old mean velocity paired with the negative fine component in \(-2G(dY,dP)\) | \(2+2=4\) | \(-e_f\) |

Spatial differentiation preserves the constant auxiliary tags of the displayed positions. Both rows use the **same** fine label, chart and anchor guard. The second product is further restricted by the support of \(dY_0\). No disjointness is given, and neither simultaneous nonvanishing nor a positive lower bound for either product is required. At a point where both can contribute they carry the same restricted finite character. Grouping by finite character there loses the data needed to select a pure equation. The manuscript says explicitly that each middle word retains one fine label and that the same-site bilinear double is a genuine pure return. The Hermitian same-site term in the last forcing is neutral.

For an explicit scale test take one chart direction, a linear phase \(\phi(x)=x\), and an envelope equal to one near an interior point of a cutoff plateau. Set \(u=e^{ix/w_2}\) with \(w_2=d_2^2\). Factoring the actual \(u^2\) as if it carried the integer \(-1\) leaves \(u^3\) in its envelope. On this plateau,
\[
 \big|(d_2\partial_x)^j u^3\big|=(3/d_2)^j .
\]
Already at \(j=1\) this is unbounded as \(d_2\to0\), whereas stripping the actual \(m=2\) leaves the constant envelope. The cutoff derivatives vanish there. This example tests a mistaken choice of carrier at one anchor. The primitive solver's separate localization estimate treats the derivatives on its cutoff and retains its elected integer. Indeed its operator starts with \((im/d)M_0\), its next term also contains \(im\), and negative \(m\) is obtained by conjugation. [Scales and pure equation, lines 2597–2628](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2597-L2628) (conjugation at line 2709).

## Fitting the neutral demand on the fixed sites

Apply the zero-coefficient identity to the complete old expression \(G(dY,dY)+2G(dX,dZ)\), retaining the old slow normal velocity, its square and its pairing through \(Z\). The result \(E_{40}\) is real by conjugate pairing and invariant under arbitrary auxiliary old retwists by the monomial calculation above. On the preselected sites fit \(-E_{40}/A_0\), where \(A_0=w_1^{-3}h^{-a/32}\). Fix the selected fine coefficients and global normal, with their prescribed factors \(\sqrt{A_0}\) and \(A_0\). Then carry auxiliary phases on the resulting primaries and their already specified signed linear responses. The same fit witnesses remain available because the old neutral target is unchanged. There is no reason to impose equivariance on a rule selecting witnesses, or to select new nodes or rerun the amplitude fit for each auxiliary twist. The finite average is over bookkeeping phases on one realization. See lines 2925–2927 and 3094–3099. [Fine fit, lines 3167–3178](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3167-L3178)

## Existing interfaces and the remaining obligation

Original #8's `actual_quartic_strain_expansion` proves the actual tangent-bilinear-form identity, with `quarticLowStrain` retaining the quadratic weight-two position at weight four. Substituting \(A=X,\ B=Y+P,\ C=Z+R,\ D=U\) recovers the metric terms above. Its input consists of smooth real positions. The separate Q04.01 DAG entry proposes `productPhaseAverage 5 3 f = coeff 0 f` on a finite expression with integer bandwidth bounds. Q04.02 and Q04.03 concern the neutral estimate and actual quartic balance. B08's `realCarrier_inner_split` already identifies the Hermitian and \(u^2\) pieces of a real one-carrier pairing. B10's checked source interfaces `hermiteWickEquiv_mem_restrictTotalDegree_iff` and `totalDegree_bind₁_le` concern polynomial occupation cutoffs and substitution degree. In the inspected Correction and B10 source I found no prior treatment of this \(2,-1\) collision. The present test specifies what must survive when #8 connects the planned expression to the actual physical responses. The manuscript's integer-vector product rule and neutral-only average satisfy it. [Correction algebra](../Correction/Phase1/QuarticCorrection.lean) · [Q04 dependency records](../Correction/Phase1/dependencies.json) · [Q04 blueprint](../Correction/Phase1/PROOF_BLUEPRINT.md) · [Real-carrier pair](../NewBatch08/ComplexNeutralPair.lean) · [B10 Wick coordinates](../NewBatch10/HermiteWickCoordinates.lean) · [B10 substitution bound](../NewBatch10/PolynomialSubstitutionDegree.lean)
