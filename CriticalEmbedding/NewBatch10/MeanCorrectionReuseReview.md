# Actual mean correction: positive-menu reuse and finite budgets

This source and mathematical handoff continues B10's existing reuse review. Original Correction #8 retains Q03.02–05 and Q04; B01 retains its Poisson/center-transport work and B08 its named local consumers. No new implementation node or accepted Lean declaration is introduced. Theorem 1 remains OPEN.

The project reference is `f9cbb57245578c8924a6bed61de2acfb2804b579`. The paper is fixed at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`; the already configured `globalEmbedding` dependency is `yang-wc25/global-embedding-lean@3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, and Mathlib is `56a005855ea17e0b0958f73ec801ae140b0a1679`. All assertions about existing declarations below concern these fixed sources. No new native compilation or axiom query has been performed for this handoff.

## 1. Updated reuse decision: the exponential coefficients already exist

B10's earlier `SignedMenuReuseReview.md` described a valid construction using a positive kernel vector at one point, a smooth Gram right inverse, and convex gluing. The configured global library also contains a more direct implementation of the paper's exponential-moment construction, including the named coefficients themselves. Reuse it before planning another minimizer, positive-kernel, or smooth-selection wrapper. The earlier review remains a historical document and an alternative argument. [Earlier review](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f9cbb57245578c8924a6bed61de2acfb2804b579/CriticalEmbedding/NewBatch10/SignedMenuReuseReview.md)

Use a fixed finite nonempty label type \(I\) and a fixed finite-dimensional real inner-product space \(E\). For columns \(v:I\to E\), the actual premise in the upstream sources is
\[
 \forall u\in E,\quad u\ne0\ \Longrightarrow\
       \exists j\in I,\quad \langle v_j,u\rangle>0.
 \tag{1}
\]
It is not an unnamed replacement menu or a surjectivity assumption alone.

| Existing declaration in `GlobalEmbedding.Paper` | Exact role |
|---|---|
| `matrixExponentialMoment` | The literal map \(u\mapsto\sum_j e^{\langle v_j,u\rangle}v_j\). |
| `matrixExponentialHessian_quadratic` | Identifies its actual quadratic form as \(\sum_j e^{\langle v_j,u\rangle}\langle v_j,w\rangle^2\). |
| `matrixExponentialMoment_existsUnique` | Under (1), every target \(y\in E\) has a unique actual preimage. |
| `matrixExponentialMomentInverse_moment` | The defined inverse function solves that same moment equation. |
| `matrixExponentialMomentInverse_contDiffOn` | The same inverse is smooth on an open finite-dimensional real parameter domain with smooth columns, smooth target and pointwise (1). |
| `matrixDensityCoefficient` | The actual named coefficient \(e^{\langle v_j,\operatorname{momentInverse}(v,y)\rangle}\). |
| `matrixDensityCoefficient_contMDiff` | Smoothness of those same coefficients on its stated finite-dimensional manifold domain. |

The five directly checked files—calculus, minimizer, smooth inverse, positive density and compact positive-operator bound—have a combined 44093 bytes. The minimizer file proves coercivity and a unique global minimum, so the application need not assume the existence of a critical point. [Actual moment and Hessian](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/MatrixExponentialMomentCalculus.lean#L22) · [Existence and uniqueness](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/MatrixExponentialMomentMinimizer.lean#L142) · [Chosen inverse and smoothness](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/MatrixExponentialMomentSmoothInverse.lean#L120)

For material parameters \(p\) in an open set \(P\subset B\), let \(v_j(p)\) be the actual column coordinates and take the moment target \(y(p)=0\in E\). Then
\[
 u_*(p)=\operatorname{momentInverse}(v(p),0),\qquad
 q_j(p)=e^{\langle v_j(p),u_*(p)\rangle}>0
\]
satisfy
\[
 \sum_jq_j(p)v_j(p)=0.
 \tag{2}
\]
The material domain \(P\) and the target fiber \(E\) are different types. No premise \(0\in P\) is needed. The target is zero; the multiplier \(u_*\) generally is not. Nor are the coefficients assumed to sum to one. For example, \(v_1=1,v_2=-2\) in \(\mathbb R\) give \(u_*=(\log2)/3\), not zero.

For a local open parameter chart, use the `contDiffOn` theorem and compose with the real inner product and exponential, or restrict to the corresponding open submanifold before using the manifold coefficient theorem. Do not extend an invalid menu outside its actual window merely to obtain a globally stated hypothesis. The generic coefficient section does not require the Hopf-orbit, bump-family or density data used by later specialized results in the same file. [Coefficient definition and generic smoothness](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/MatrixPositiveMomentDensity.lean#L87)

## 2. An ordinary local trivialization is enough

Let \(K_p=\ker\mathcal B_p\) with the actual tensor inner product. First form the actual projected columns
\[
 v_j(p)=P_{K_p}P_j(p)\in K_p.
\]
Only then apply a smooth local linear trivialization
\[
 T_p:K_p\simeq_L E,\qquad \widetilde v_j(p)=T_pv_j(p).
\]
There is no need to create an orthonormal frame. For \(u\in E\),
\[
 \langle \widetilde v_j,u\rangle_E
   =\langle v_j,T_p^*u\rangle_{K_p},\qquad
 u=(T_p^{-1})^*T_p^*u.
 \tag{3}
\]
Thus a nonzero \(u\) gives a nonzero \(T_p^*u\), and (1) transports to the fixed model.

Apply the existing inverse and coefficient functions to \(\widetilde v\). Equation (2), linearity of \(T_p\), and its injectivity imply the original fiber identity \(\sum_jq_jv_j=0\). The actual projection has not been moved through a nonorthogonal ambient coordinate change.

For quantitative estimates, suppose the original columns have norm at most \(B_0\) and directional margin \(c>0\). Choose a common positive \(L\) with \(\|T_p^{-1}\|\le L\). On the fixed-model unit sphere, (3) gives
\[
 \max_j\langle T_pv_j,u\rangle\ge c/L,\qquad
 \|T_pv_j\|\le\|T_p\|B_0.
 \tag{4}
\]
Using a positive upper bound \(L\), rather than dividing without qualification by \(\|T_p^{-1}\|\), also covers a zero-dimensional fiber. In dimension zero the unique multiplier is zero and all weights on the nonempty index set equal one.

The source APIs already provide the ingredients: `ContinuousLinearMap.adjoint_inner_right`, `adjoint_comp` and `adjoint_id` identify (3); adjoint is an isometry, so it preserves operator norm. A bundle trivialization has its actual `continuousLinearEquivAt`, and `contMDiffOn_section_iff` or `contMDiffOn_section_baseSet_iff` converts smoothness of the given sections into smoothness of their coordinate readings. These APIs do not substitute a different spanning family for the paper's named menu. [Adjoint formulas](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L111) · [Actual fiber coordinate equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Basic.lean#L449) · [Smooth section readings](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/Basic.lean#L555)

If two charts describe the same ordered menu with transition \(A\), so that \(v'_j=Av_j\), then
\[
 u_*'=(A^{-1})^*u_*,\qquad
 \langle v'_j,u_*'\rangle=\langle v_j,u_*\rangle.
\]
Indeed the new moment at the displayed multiplier equals \(A\) times the old zero moment; uniqueness identifies it with the chosen new inverse. Therefore every \(q_j\) agrees on the overlap. A permutation of the menu permutes the weights. Added, removed or genuinely different columns do not give a componentwise comparison. Separate broad patches may use separate menus, as in the paper. No global frame, orientability or connectedness premise has been introduced.

## 3. What the existing positive-kernel theorems do not price automatically

In a chosen fixed model, let \(J=\#I\ge1\), assume \(\|v_j\|\le B\), and suppose every unit vector has a positive reading at least \(c>0\). This count includes zero columns; it is the full original index count. Define
\[
 F(u)=\sum_je^{\langle v_j,u\rangle}.
\]
At the selected zero-moment point, strict convexity and stationarity identify the global minimum. Comparing it with \(F(0)=J\) gives
\[
 \|u_*\|\le\frac{\log J}{c},\qquad
 J^{-B/c}\le q_j\le J.
 \tag{5}
\]
For every \(w\),
\[
 \langle H_*w,w\rangle
 =\sum_jq_j\langle v_j,w\rangle^2
 \ge(\min_jq_j)c^2\|w\|^2.
 \tag{6}
\]
Use the standard Euclidean coefficient space \(\ell^2(I)\), represented in Lean by \(\operatorname{EuclideanSpace}\ \mathbb R\ I\) (or the corresponding \(\operatorname{PiLp}\ 2\) model). The ordinary function type with its default supremum norm is not directly this inner-product instance. The column operator \(C:\ell^2(I)\to E\) then satisfies \(CC^*\ge c^2I\). These are statements about the same menu and the same coefficient selection. The source `compact_positive_operator_inverse_bound` alternatively supplies a positive common lower bound and bounded actual inverses on a specified compact parameter set, once continuity and positive definiteness of the actual operator are proved. [Compact positive-operator bound](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/MatrixCompactPositiveOperatorBound.lean#L89)

The required smooth right inverse of \(C\) can also be reused. Apply `freeGramRightInverse_spec` to the injective map \(C^*:E\to\ell^2(I)\). It gives
\[
 R=C^*(CC^*)^{-1},\qquad CR=I_E.
\]
`freeGramRightInverse_contMDiffOn` concerns the same smooth operator family. Its injectivity premise is paid by the actual directional margin; it is not a replacement for constructing the menu. [Gram right inverse and smoothness](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/FreeGramRightInverse.lean#L19)

Keep the type of this right inverse explicit when returning to the actual stress fiber. If \(C_p:\ell^2(I)\to K_p\), \(\widetilde C_p=T_pC_p\), and \(\widetilde R_p:E\to\ell^2(I)\) is the fixed-model inverse above, the actual right inverse is
\[
 R_p=\widetilde R_pT_p=C_p^*(C_pC_p^*)^{-1},
 \qquad C_pR_p=I_{K_p}.
 \tag{6a}
\]
Indeed
\[
 \widetilde C_p\widetilde C_p^*=T_p(C_pC_p^*)T_p^*,\qquad
 \bigl(T_p(C_pC_p^*)T_p^*\bigr)^{-1}
   =(T_p^*)^{-1}(C_pC_p^*)^{-1}T_p^{-1}.
\]
The equality uses the same coefficient Hilbert norm in both coordinates. Thus applying \(R_p\) to an actual \(P_KT\in K_p\) means applying \(\widetilde R_p\) to \(T_p(P_KT)\). On a coordinate overlap \(T'_p=A_pT_p\), the model inverses satisfy \(\widetilde R'_pA_p=\widetilde R_p\), and the resulting actual \(R_p\) agrees. This is separate from, and compatible with, the coefficient invariance in §2.

Slow material derivative estimates require more than a pointwise application of these theorems. One needs a common controlled menu class, the actual coordinate-column derivative tables, and uniform inverse-Hessian bounds. Differentiating the same equation \(\Phi(p,u_*(p))=0\) gives
\[
 D_pu_*=-H_*^{-1}D_p\Phi.
\]
At every fixed higher order the repeated product and chain rules then use those same input tables and inverse. If material derivatives of the coordinate columns cost \(b^{-|\alpha|}\) and angular derivatives add only constants, the claimed matching bounds require this induction with uniform zeroth-order data. Smoothness on one open set alone does not supply prices uniform over all moving incoming comparisons.

A simple limiting family separates the requirements: in \(E=\mathbb R\), take \(v=(\varepsilon,-1)\), \(0<\varepsilon\le1\). It positively spans at every parameter, and its ordinary column Gram has lower bound one. Yet
\[
 q_2=\varepsilon^{1/(1+\varepsilon)}\longrightarrow0.
\]
Thus full linear rank, a bounded linear right inverse and bounded columns do not replace a common positive directional margin for a common positive lower bound on all of these kernel coefficients. The upper bound in (5) still holds. This family approaches a menu that violates (1), so it is not a counterexample to the paper's controlled-window assumptions.

## 4. The actual mean is linear on signed test intensities

Fix the same comparison map, windows, angular laws, center measures, reconstruction factors and physical primary family used by the paper. If \(L\) is the complete complex velocity of a unit primary after stripping its real carrier, its self-pairing splits into
\[
 \frac12\operatorname{Re}(\overline L^{\,t}L)
 +\frac12\operatorname{Re}(e^{2i\phi/w}L^tL).
\]
Only the first term enters the continuous mean; the second is a genuine doubled carrier. The complete \(L\) includes all actual frame, reconstruction, amplitude and cutoff derivatives. B08's `realCarrier_inner_split` and `realCarrier_inner_jet_split` are exact component consumers for this split. [Paper, 2968–2985](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2968) · [Complete carrier split](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f9cbb57245578c8924a6bed61de2acfb2804b579/CriticalEmbedding/NewBatch08/ComplexNeutralPair.lean#L47)

With that fixed kernel, define the same integral operator \(\mathcal H_d(t)\) for real signed test intensities \(t\), using \(t(z)\) times the kernel. Each originating chart supplies the native center measure \(d^{-n}dz\); a center chart change contributes its absolute Jacobian inside the center derivatives. Tensor transport at the observation point is a separate operation, performed before sums across charts. The identification with a physical wave amplitude \(h^{n\delta/2}\sqrt{t(z)\omega}\) is used only for the final nonnegative intensity.

This distinction is needed because the coefficients \(t_a\) of a formal finite correction may be signed. A mean API restricted to a positive-intensity subtype cannot be applied separately to every \(t_a\) without first using the linear signed extension defined by the same kernel. No individual square root of \(t_a\) is asserted.

Once every actual summand is integrable, `MeasureTheory.integral_finsetSum` and `integral_smul` provide the finite linear identities. The tensor-valued finite convolution can be grouped by `Finset.Nat.sum_antidiagonal_eq_sum_range_succ`. It involves applications \(\mathcal H_j(t_a)\) between different input and output types, so an unrelated polynomial coefficient-multiplication theorem should not be substituted for the operator identity. [Bochner finite sums and scalar factors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L248) · [Antidiagonal finite sums](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/BigOperators/NatAntidiagonal.lean#L57)

## 5. Form each full tensor globally, then fit its kernel part

Let \(\mathcal B\) and \(K=\ker\mathcal B\) be those of the same actual comparison map and tensor metric. Write \(C_i:\ell^2(I_i)\to K\) for the columns \(P_KP_{ij}\) of broad menu \(i\), \(R_i:K\to\ell^2(I_i)\) for its actual right inverse (6a), and \(q_i\) for its strictly positive kernel vector. Choose the paper's real masks \(\sum_i\chi_i^2=1\) and nonnegative guards \(\zeta_i=1\) on neighborhoods of their closed supports.

For a bounded full tensor \(T\), choose one sufficiently large positive \(C_0\) and put
\[
 t_{i,0}=C_0\zeta_i^2q_i+\chi_i^2R_iP_KT.
\]
The first term contributes zero after projection, while the second gives \(\chi_i^2P_KT\). Consequently
\[
 P_K\mathcal H_0(t_0)=P_KT.
\]
For every higher coefficient \(a\ge1\), first form the full tensor in the common observation fiber,
\[
 H_a=-\sum_{j=1}^a\mathcal H_j(t_{a-j}),
\]
and only then set \(t_{i,a}=\chi_i^2R_iP_KH_a\). This gives \(P_K\mathcal H_0(t_a)=P_KH_a\). Forming a different \(H_a\) on each patch before summation would not be the stated recurrence. [Projected menus and global recurrence](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3036)

Put \(H_0^{\rm target}=T\), and use \(H_a^{\rm target}=H_a\) for \(a>0\). The same full remainder
\[
 w_a=\mathcal H_0(t_a)-H_a^{\rm target}
\]
lies in \(K^\perp=\operatorname{im}\mathcal B^t\). Set
\[
 e_a=+\frac12(\mathcal B^t)^+w_a.
 \tag{7}
\]
The actual normalized linear strain of the normal position \(EAe_a\) is
\[
 \mathcal L_{\bar F}(EAe_a)=-2\mathcal B^te_a=-w_a.
 \tag{8}
\]
Thus the zeroth full-tensor coefficient is \(T\), and every coefficient through the chosen positive order cancels. The plus sign in (7) cancels the positive definition of \(w_a\); reversing it leaves \(2w_a\). The native displacement is \(\mu EAe_a\). The normalization in the divided shape and in \(\mathcal L_{\bar F}\) already accounts for \(\mu\); \(e_a\) must not be divided by another \(\mu\). The physical normal strain's injectivity is what identifies these actual normal lifts on overlapping charts. [Actual strain, scale and uniqueness](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2575)

B08's projected-row identities keep the unmatched component explicitly as the reading on the actual kernel projection. They are useful consumers of the existing row data, but they do not construct the signed physical mean or its geometric menu. [Projected-row residual](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f9cbb57245578c8924a6bed61de2acfb2804b579/CriticalEmbedding/NewBatch08/ProjectedCovectorCutoff.lean#L26)

## 6. The finite derivative budget is already identified by B01

Fix the output observation order \(l\) and the mean expansion order \(Q\). The paper's operator table has the form
\[
 \ell^j\|\mathcal H_j u\|_{\ell,r}\le C\|u\|_{\ell,r+j},
\]
and an order-\(m\) expansion has remainder
\[
 \left\|\mathcal H_d(u)-\sum_{j=0}^m d^j\mathcal H_j(u)\right\|_{d,l}
 \le C(d/\ell)^{m+1}\|u\|_{\ell,l+m+1}.
 \tag{9}
\]
Reserve \(r_a=l+Q-a+1\) derivatives for coefficient \(a\). The source needed to form \(\mathcal H_j(t_{a-j})\) has exactly the available order because
\[
 r_a+j=r_{a-j}.
\]
With the corresponding actual mask, projection, right-inverse and normal-lift tables, the recurrence yields \(\|\ell^at_a\|_{\ell,r_a}=O(1)\), and the analogous normal-coefficient bound.

For
\[
 t=\sum_{a=0}^Qd^at_a,
\]
apply (9) to \(t_a\) only through order \(Q-a\). Its weighted remainder is
\[
 d^a(d/\ell)^{Q-a+1}\|t_a\|_{\ell,l+Q-a+1}
 \le C(d/\ell)^{Q+1}.
 \tag{10}
\]
There are finitely many such terms, and their constants may depend on the already chosen \(Q\). The last coefficient \(a=Q\) needs only order \(l+1\) for this continuous Taylor estimate. Expanding every coefficient to the common top order \(Q\) would unnecessarily demand additional derivatives.

B01's existing `poisson-mean-review-03/HANDOFF.md` already gives this exact reserve and the necessary combined budget when discrete quadrature requires \(M=N+n+1\) derivatives:
\[
 R_0=Q+\max(M,l+1),\qquad R_a=R_0-a.
\]
Then \(R_a\ge M\), \(R_a\ge l+Q-a+1\), and \(R_a+j=R_{a-j}\). Reuse that contract; it also explains that the underlying primary and geometric jets have their own additional finite reserves. This review does not establish the actual Gaussian Taylor remainder (9). [Existing B01 budget](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f9cbb57245578c8924a6bed61de2acfb2804b579/CriticalEmbedding/NewBatch01/StressChartTransport/Logs/poisson-mean-review-03/HANDOFF.md#L157) · [Paper's operator and coefficient estimates](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3030)

## 7. Positivity and square roots concern the assembled intensity

Choose \(C_0\) first so that the leading intensity has a positive floor on the closed support of all signed inner corrections. The higher terms, after multiplication by \(d^a\), have size controlled by \((d/\ell)^a\); then choose \(d/\ell\) small enough to preserve the floor.

Outside the support of the inner correction, the exact square root is
\[
 \sqrt{C_0}\,\zeta_i\sqrt{q_i}.
\]
It extends smoothly across the shoulder because \(\zeta_i\ge0\). One does not infer smoothness of the square root of an arbitrary nonnegative smooth function. If the baseline \(q_i\) is defined only on a broad chart, the topological support of \(\zeta_i\) must lie in that valid chart; the baseline's zero-default extension itself need not be smooth.

B08 already exports `guardedSqrt_contMDiff_of_openBaseline` with precisely local-baseline and guard-support data. Its `finite_guarded_sqrt_recoverOn`, `finite_guarded_sqrt_contMDiffOn` and `finite_guarded_sqrt_scaled_jets` consume finite signed corrections and the required positivity/derivative tables. They preserve the chosen square root and actual intensity. [Local baseline theorem](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f9cbb57245578c8924a6bed61de2acfb2804b579/CriticalEmbedding/NewBatch08/GuardedSqrtChart.lean#L40) · [Finite corrections and square roots](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f9cbb57245578c8924a6bed61de2acfb2804b579/CriticalEmbedding/NewBatch08/FiniteGuardedSqrt.lean#L68)

## 8. Dependence on the old sample uses a deterministic universal estimate

The good joint sample is chosen for both widths and all allowed signed response trees. Once it is fixed, form on those same actual fields
\[
 E_{40}=[G(dY,dY)+2G(dX,dZ)]_0,\qquad
 A_0=w_1^{-3}h^{-e_*},\quad e_*=a/32.
\]
The zero coefficient is unchanged by the auxiliary constant phase shifts used in §9. Hence the fine intensity and its chosen square root, selected from this \(E_{40}\), remain fixed during that subsequent label expansion. Obtain the actual finite derivative table for \(E_{40}/A_0\), and use the preceding mean construction for the fine target \(-E_{40}/A_0\).

The normalized fit must then be restored to the actual scale. For this fixed step, \(A_0\) is a positive material constant. If \(P_{\rm unit}\) and \(N_{\rm unit}=EAe_{\rm unit}\) are the normalized outputs for the divided target, use
\[
 P=\sqrt{A_0}\,P_{\rm unit},\qquad
 N_{\rm fine}=A_0N_{\rm unit}.
 \tag{11}
\]
Consequently
\[
 [G(dP,dP)]_0+\mathcal L_{\bar F}N_{\rm fine}
   =-E_{40}+A_0\,\mathrm{Err}_{\rm unit}.
 \tag{12}
\]
Here \(\mathrm{Err}_{\rm unit}\) includes the actual finite mean and same-sample quadrature errors for the normalized target. Their norms are multiplied by \(A_0\) too. These are normalized positions as in §5; the native displacements have the common additional factor \(\mu\). Omitting either scale in (11) would not give the required four-order cancellation. [Actual neutral tensor and averaging](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3115) · [Normalization and restored amplitudes](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3167)

The continuous-to-discrete comparison must hold deterministically for every admitted smooth intensity with the same tables. It can then be applied to the intensity depending on the old sample. A statement holding with high probability separately for each predetermined intensity would not justify this substitution.

At a fixed sampled center, observation derivatives see the intensity as a fixed scalar. After passing to the center integral and substituting \(z=x-dY\), a \(Y\) derivative hitting \(t(x-dY)\) gives \(-d\,\partial t\) and costs \(d/\ell\). An ordinary \(x\) derivative at fixed \(Y\) costs \(\ell^{-1}\); the weighted observation derivative \(d\,\partial_x\) costs \(d/\ell\). The selected angular nodes and cubature weights are not differentiated in the site variable. Every angular stratum of a window at that center uses the same scalar intensity. B01's center-transport and quadrature review retains these distinctions. [Deterministic quantifier and fixed-site derivatives](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3081) · [Existing Poisson and transport handoff](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f9cbb57245578c8924a6bed61de2acfb2804b579/CriticalEmbedding/NewBatch01/StressChartTransport/Logs/poisson-mean-review-03/HANDOFF.md)

## 9. Zero-label extraction does not reconstruct the nonzero carriers

Through weight four, each original old integer phase exponent has absolute value at most four, and each fine exponent at most two. Independent fifth- and third-root averages therefore retain exactly the coefficient whose original integer labels are all zero. They do not reconstruct all nonzero signed labels.

For a fine label, \(-1\) and \(+2\) define the same character on the third roots:
\[
 \omega^{-1}=\omega^2\quad(\omega^3=1).
\]
Thus the restricted values of \(az^{-1}+bz^2\) see only \((a+b)z^2\), although its mean is correctly zero. In the actual quartic list, take the fine conjugate component of \(2G(dN_{\rm old},dP)\) and the positive self-double of \(G(dP,dP)\). The old normal has no old phase tag, so their full characters are respectively \(-e_f\) and \(2e_f\), which coincide on the finite tag group. Both can be pure returns; their original signed multiplicities, \(-1\) and \(+2\), require different actual carriers and responses. A word involving other old labels keeps those extra labels when deciding whether its return is pure or mixed. Retain the full original integer tags and signed trees when constructing nonzero returns; use the finite group average only for the neutral projection. This is the paper's existing division of responsibilities, not a counterexample to its argument. [Phase averaging](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3119) · [Separate actual returns](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3180)

The old normal belongs to the second-order position \(Y\). Its square contributes to \(E_{40}\), and its effect through the third-order response can contribute to the other neutral pairing. The fine normal is chosen after \(E_{40}\), belongs to the fourth-order position \(U\), and contributes linearly at weight four. Its velocity pairings with the first-, second- and third-order positions have weights five, six and seven; its self-pairing has weight eight. Placing the fine normal's square into \(E_{40}\) would be a different, circular construction.

The already published `actual_quartic_strain_expansion` gives an equality of complete tangent bilinear forms for the same four actual positions. Its `quarticRemainder` explicitly retains weights five through eight. This exact expansion does not price the actual response trees or supply their localized derivative estimates. [Full quartic expansion](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f9cbb57245578c8924a6bed61de2acfb2804b579/CriticalEmbedding/Correction/Phase1/QuarticCorrection.lean#L81)

## 10. Remaining actual producers and verification boundary

The positive kernel weights for an already supplied finite sign-spanning menu, and the associated smooth moment inverse, are existing upstream results. The application still needs the actual projected columns from the comparison geometry, their signed angular margins after contraction, their smooth readings in the chosen local frames, and their common low-class derivative tables.

The complete signed mean, its actual kernel and Gaussian Taylor remainder, center measure and observation-fiber transport, the exact normal lift, and deterministic same-sample quadrature estimates must all be assembled for the same geometric family. The leading coefficient identities and general Bochner APIs do not supply that family. The resulting actual normal positions and their full derivatives must remain in the later quadratic expressions. Original Q03.02–05 and Q04 continue to list these obligations. [Original contracts](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f9cbb57245578c8924a6bed61de2acfb2804b579/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L83) · [Original independent audit](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f9cbb57245578c8924a6bed61de2acfb2804b579/CriticalEmbedding/Correction/Phase1/INDEPENDENT_AUDIT.md#L65)

This packet is a source-level reuse and mathematical review. It does not add native Lean acceptance, rename a conditional consumer as a producer, or change Theorem 1's manifold, metric or dimension quantifiers. B10's already accepted name count remains 106. Historical R3/R4 remain UNKNOWN, original full-main R5 remains UNEXECUTED, and the current original execution entry is still unavailable as recorded in the preceding publication. Work continues on the actual construction and its estimates.
