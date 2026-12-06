# The fixed first immersion as a marked zero set

**Conditional integration draft for original Reference L16, L19–L21.** The geometric conclusion sought here is one relative perturbation of the second map for which the difference with the same first immersion is transverse at every ordered coincidence. The first map, the stationary endpoints, the marked source points and the elected parameter all matter. The manuscript subsequently uses the compact regular zero manifold to count its boundary. This draft stops at the transversality assertion. [Manuscript, lines 84–125][paper] · [Original Reference obligations L16, L19–L21][leaves]

The route below uses the registered B10 T25 statement as a **conditional input**. Its contract is the Euclidean implication from parameter submersivity of the actual value/first-derivative pair at bad zeros to a single almost-everywhere parameter conclusion for all material points of an open set. The review pin contains the plan; a successful T25 Lean build is not an input to this draft. The existing second-sheet quotient-rank argument remains available independently. This is a mathematical and source-level handoff to the original owners, with zero new Lean execution, public names or claims; it does not add an AH39 consumer. [T25 contract][t25] · [T25 registration][t25issue] · [Previously published second-sheet quotient calculation][older]

## 1. Fix the geometric endpoints before choosing a parameter

Let \(M\) be the compact Hausdorff smooth boundaryless material manifold, with full real \(n\)-dimensional model, and \(i:M\to Y=\mathbb R^{2n}\) the already elected smooth immersion. For a componentwise parity statement take \(M\) to be the component under consideration and both marked points in that component. The construction below makes no choice of global orientations. The self-intersections of the elected \(i\), the transverse normal section \(s\), and the following endpoint facts are genuine upstream data.

First complete the L19–L20 push-off argument and choose a common sufficiently small \(\epsilon>0\). Write \(b_-(y)=i(y)+\epsilon s(y)\) in ambient coordinates. At every solution \(i(x)=b_-(y)\) its **spatial** difference differential \((u,v)\mapsto Di_xu-Db_{-,y}v\) is onto. L19 identifies and controls the diagonal solutions; L20 continues the finitely many original transverse ordered off-diagonal pairs and excludes any extra roots on the compact remainder. The original reversal involution is on the original ordered double-point set. These facts concern this very \(b_-\). A generic interior parameter or a time derivative supplies none of the endpoint hypotheses. The prior review gives the windows, the common \(\epsilon\) and their quantifier order. [Manuscript, lines 111–125][paperpush] · [Prior push-off assembly][push]

Choose one far translation \(d\in Y\) with \(d\notin i(M)-b_-(M)\); for nonempty \(M\) a vector longer than the bound on this compact difference set suffices in the paper's positive ambient dimension. Thus \(b_+=b_-+d\) is disjoint from \(i(M)\). Fix \(0<c_0<c_1<1\), and define actual smooth real functions on the real line by
\[
 \lambda(t)=\mathrm{smoothTransition}\!\left((t-c_0)/(c_1-c_0)\right),
 \qquad \eta(t)=\lambda(t)(1-\lambda(t)).
\]
Then \(\lambda=0\) on \(t\le c_0\), \(\lambda=1\) on \(t\ge c_1\), and \(0<\lambda<1\), \(\eta>0\) on \(J=(c_0,c_1)\). The closed support of \(\eta\) lies in \([c_0,c_1]\); the interfaces may belong to that support. The base family is \(F_0(t,y)=b_-(y)+\lambda(t)d\). The complete perturbed family below equals the push-off and its translate on their respective stationary collars, including the actual endpoints. At either collar, spatial transversality or disjointness is known independently. No lower bound for \(\eta\) over all of \(J\) is needed. If \(M\) is empty the universal point assertions are vacuous. [Cutoff and its strict inequalities, lines 147–206][cutoff] · [Prior relative-collar construction, lines 64–91][collar]

## 2. Produce a defining function and an inverse mark for one actual sheet

Fix \(x_0\in M\). Let \(\kappa=\mathrm{extChartAt}(I,x_0)\), \(u_0=\kappa(x_0)\), \(m=i(x_0)\), and \(f(u)=i(\kappa^{-1}u)\) on the true chart target. Its source and target are open in the present boundaryless model, the inverse chart is smooth on its target, and \(Df_{u_0}\) is injective. In Lean, the extended chart is a PartialEquiv. Its actual source, target, inverse identities and the open sets on which the smoothness is asserted must accompany applications of its total function. The published fixed-chart derivative result takes the actual manifold derivative of \(i\) at the corresponding material point as input. [Extended chart source and inverse][ext] · [Open target for this chart][boundary] · [Smooth inverse chart][atlasInv] · [Fixed chart derivative injectivity][derInj]

Fix once for this sheet
\[
 T=\operatorname{range}Df_{u_0},\quad N=T^\perp,\quad
 p:Y\to T,\quad q:Y\to N
\]
with \(p,q\) the target-subtype-valued orthogonal projections. Write \(\iota_T,\iota_N\) for their subtype inclusions. Then \(p\iota_T=1,\ q\iota_N=1,\ p\iota_N=q\iota_T=0\) and \(\iota_Tp+\iota_Nq=1\). Define
\[
 \alpha(u)=p(f(u)-m),\qquad \beta(u)=q(f(u)-m).
\]
Since \(Df_{u_0}\) is injective, \(D\alpha_{u_0}=pDf_{u_0}\) is its linear equivalence onto its image, made continuous using finite dimensionality. This is an equivalence from the material model to \(T\). [Actual projections, lines 120, 203, 277, 316][projections] · [Linear equivalence onto the range][rangeEquiv] · [Finite-dimensional continuous equivalence][contEquiv]

Apply the ordinary inverse function theorem to \(\alpha\) at \(u_0\), obtaining an OpenPartialHomeomorph \(e\) whose forward function is \(\alpha\). On its intersection with the original chart target, \(\alpha\) is smooth; \(D\alpha\) is continuous at \(u_0\) and the invertible operators form an open set. Choose an open \(S\ni u_0\) inside this intersection and \(e.\mathrm{source}\) so that \(D\alpha_u\) is invertible for every \(u\in S\). Set
\[
 e'=e.\mathrm{restrOpen}(S),\quad V=e'.\mathrm{source},\quad
 O=e'.\mathrm{target},\quad \psi=e'.\mathrm{symm}.
\]
Then \(0=\alpha(u_0)\in O\), both \(V,O\) are open, and \(\psi\) and \(\alpha\) are the actual two inverse functions on them. For **every** \(a\in O\), \(u=\psi(a)\in V\). At that \(u\) choose the continuous linear equivalence whose underlying map is \(D\alpha_u\). Smoothness of \(\alpha\) there gives its HasFDerivAt with this equivalence. Apply OpenPartialHomeomorph.contDiffAt_symm to the very same \(e'\) at \(a\). Restrict the result at each \(a\) to obtain ContDiffOn of \(\psi\) on all \(O\). The center-only conclusion for a local inverse would not justify this step. The cited regular-level source exhibits this pointwise argument in its proof; its public theorem starts with a given submersion, so it does not produce a defining function for the present immersed sheet. [Inverse function theorem][ift] · [Openness of invertibility][invertible] · [Restriction preserves both functions][restrict] · [Pointwise smooth inverse][smoothInv] · [Existing shrink-and-invert proof, lines 56–87][level]

Define \(b(z)=p(z-m)\), \(g=\beta\circ\psi\), and the actual open sets and functions by
\[
 U=\kappa.\mathrm{source}\cap\{x:\kappa x\in V\},\qquad W=b^{-1}(O),
 \qquad \Pi(z)=\kappa^{-1}(\psi(b(z))),\qquad
 \rho(z)=q(z-m)-g(b(z)).
\]
Here \(x_0\in U,\ m\in W,\ \Pi:W\to U,\ \rho:W\to N\). The same formulas using total coordinate representatives can be used in Lean, with conclusions restricted to these sets. Openness of \(U\) follows from continuity of the chart on its open source; \(W\) is an open cylinder. The functions are smooth on these open domains. Projection onto \(T\) of \(z-i(\Pi z)\) vanishes; projection onto \(N\) is \(\rho z\). Therefore
\[
  z=i(\Pi z)+\iota_N\rho z\quad(z\in W),\qquad
  \Pi(i x)=x,\quad \rho(i x)=0\quad(x\in U).
\]
In particular \(W\cap\rho^{-1}\{0\}=i(U)\); for each \(x\in U,\ z\in W\),
\[
 z=i(x)\quad\Longleftrightarrow\quad \rho(z)=0\ \text{and}\ \Pi(z)=x. \tag{1}
\]
Other branches of \(i\) can pass through \(W\); the uniqueness in (1) is for marks in \(U\). Compactness is used on the **source** cover by these \(U\)'s. Covering only the image \(i(M)\) would discard possible marks. [Open preimage on an open source][openpre] · [Actual inverse identities][leftRight] · [Finite subcover][compact]

On all of \(W\),
\[
 D\rho_z=q-Dg_{b(z)}\circ p,\qquad D\rho_z\iota_N=1.
\]
Its kernel is \(\{\iota_T h+\iota_N Dg_{b(z)}h:h\in T\}\). For \(u=\kappa(x)\in V\), differentiate
\(f(u)=m+\iota_T\alpha(u)+\iota_Ng(\alpha(u))\) on \(V\). Since \(D\alpha_u\) is onto, the displayed graph at \(z=i(x)\) is precisely \(\operatorname{range}Df_u\). The actual marked manifold statement uses the ambient tangent-space cast:
\[
 \ker D\rho_{i(x)}
   =\operatorname{range}\!\left(
       \mathrm{tangentSpaceCastModel}_{Y,i(x)}\circ\mathrm{mfderiv}\,i_x
     \right).
 \tag{2}
\]
The pointwise pushforward formula and invertible chart differential give this last range identity. The existing normal-range module proves its orthogonal version and contains the same range calculation in its proof. There is no need to assert a global embedding of \(i\). An important exact identity for the construction below is that \(W\) contains every translate \(z+\iota_Nv\) of \(z\in W\), and
\[
 \Pi(z+\iota_Nv)=\Pi(z),\qquad \rho(z+\iota_Nv)=\rho(z)+v
 \quad(v\in N).
 \tag{3}
\]
These identities use a fixed complement for this sheet. [Pushforward with the target cast][pushfwd] · [Chart differential invertibility][chartder] · [Fixed-chart range identification, lines 30–49][normalrange] · [Ordinary derivative chain rule][chain]

## 3. One global coefficient space for all sheet and material charts

Choose a single subordinate FiniteJetAtlas \(\mathcal A\) on \(M\), its scalar coefficient space, and the finite array
\[
 P=\mathrm{FiniteJetParameters}\!\left(\mathcal A,\ \mathrm{Fin}(2)\times\mathrm{Fin}(2n)\right).
\]
Fix one real continuous linear equivalence \(e_A:A=(\mathrm{Fin}\,p\to\mathbb R)\simeq_L P\) with \(p=\dim P\). Use one fixed basis for the ambient \(Y\) to assemble the named scalar outputs into two smooth fields \(U_a,V_a:M\to Y\), using \(e_Aa\) throughout. The scalar slot evaluation is linear in its coefficients, the fields are jointly smooth in coefficient and material point, and the scalar atlas realizes all named first jets simultaneously at each point. The atlas, \(p\), \(e_A\), and the family are chosen once before the marks. The first-sheet complements \(N_i\) may differ. [Finite atlas, parameter array and field][atlas] · [Linear parameter lines and simultaneous first jets][atlasline] · [One submersive atlas at every point][globaljet] · [Joint field smoothness and actual chart jets][affinejet]

Set, for every \(a\in A\),
\[
 F_a(t,y)=F_0(t,y)+\eta(t)\big(U_a(y)+tV_a(y)\big).
 \tag{4}
\]
For a coefficient direction \(h\in A\) the whole field difference satisfies
\(F_{a+s h}(t,y)-F_a(t,y)=s\,L_h(t,y)\), where \(L_h=\eta(U_h+tV_h)\). This uses the coefficient-line identity and the linear coordinate change \(e_A\); the base map cancels.

For a fixed first sheet with complement \(N\), the **same** \(A\) contains directions for which both \(U_h,V_h\) are globally \(\iota_N(N)\)-valued and whose desired jets at one marked \(y\) are arbitrary \(N\)-valued jets. To see the global part, choose a basis \(n_\ell\) of this sheet's fixed subspace \(N\). Write arbitrary intrinsic \(N\)-jets in that basis, and use the very same scalar atlas and its scalar coefficient arrays to realize their components in each of the two slots. For ambient component \(j\), chart center \(c\), and slot \(s=0,1\), form the actual coefficient
\[
 d_{c,s,j}=\sum_\ell (\iota_N n_\ell)_j\,d_{c,s,\ell}^{\,N}
 \quad\text{in the scalar coefficient space},\qquad h=e_A^{-1}(d).
\]
Linearity in the coefficients and independence of the names in the definition of finiteJetField imply at **all** \(y'\) that the ambient fields are the corresponding sums of the fixed vectors \(\iota_N n_\ell\) times their scalar fields. The arrays \(d^{N}\) are only witnesses used to fill the already fixed parameter array \(d\). One can equivalently project an ambient coefficient array slotwise by the fixed matrix of the orthogonal projection onto \(N\). A direction with the prescribed normal value only at \(y\) would not yield the neighborhood identity used in (6) below. [Slotwise definition and actual one-chart realization, lines 38–70][atlas] · [Linear coefficient identity][atlasline]

Fix one second-sheet material chart \(z\mapsto y=\gamma^{-1}z\), a free time \(t\in J\), and \(Q=\mathbb R\times E_n\) as its space-time model; write \(q_*=(t,z)\). For any desired \(v\in N\) and \(K:Q\to_L N\), put \(k_t=K(1,0)\), \(k_z(\xi)=K(0,\xi)\). The following are attainable jets of the intrinsic \(N\)-valued slots, expressed in this chart at the given \(y\):
\[
 V_h(y)=k_t/\eta-\eta' v/\eta^2,\qquad U_h(y)=v/\eta-tV_h(y),
 \qquad D_zV_h=0,\qquad D_zU_h=k_z/\eta .
\]
Here and in this formula alone suppress \(\iota_N\) in the slot values. The fixed material chart and its invertible differential transport the requested \(z\)-derivatives to the true material tangent jets; the atlas property applies to those jets. Substitution into (4) gives
\[
 (\iota_N^{-1}L_h(q_*),\
  D_q(\iota_N^{-1}L_h)(q_*))=(v,K).
 \tag{5}
\]
The time derivative uses both \(\eta'(U_h+tV_h)\) and \(\eta V_h\). This computation only divides by the value \(\eta(t)>0\) at the chosen free point. The witness \(h\) can depend on that point and the requested jet; the family and its parameter type do not change. [First jets on the actual chart][affinejet] · [Previous two-slot calculation][collar]

## 4. Apply the Euclidean contract on joint open domains

Take a finite source subcover \(U_i\) of the first sheet from §2 and a finite material atlas for the second copy of compact \(M\). A countable material atlas also suffices. Let \(Z_j\) be the actual open target of its \(j\)-th chart, \(y=\gamma_j^{-1}z\). Write \(\widehat F_j(a,t,z)=F_a(t,\gamma_j^{-1}z)\). On the open domain \(D=A\times(J\times Z_j)\) this is smooth. For the \(i\)-th first sheet choose
\[
 S_{ij}=D\cap\widehat F_j^{-1}(W_i),\qquad
 H_{ij}(a,q)=\rho_i(\widehat F_j(a,q)),\quad q=(t,z)\in Q .
\]
These are the actual T25 source and output types \(A\times Q\) and \(N_i\). The set \(S_{ij}\) is jointly open by continuity on \(D\) and openness of \(W_i\), even if a total chart representative is discontinuous elsewhere. Restricting \(A\) to an open coefficient window in \(D\) would also work, provided every later election is inside that window. Each \(\widehat F_j(a,q)\) is the same ambient family (4) before the different readouts \(\rho_i\). [Open intersection/preimage][openpre] · [Actual T25 assumptions][t25]

**Joint smoothness of the requested first jet.** Fix \(s=(a,q)\in S_{ij}\). The ordinary joint map \(H=H_{ij}\) is smooth at \(s\) by open-domain composition. Put \(k(s',r)=H(s'.1,r)\), \(g_0(s')=s'.2\). The map Function.uncurry \(k\) is smooth at \((s,s.2)\) by composing the ordinary joint map with \((s',r)\mapsto(s'.1,r)\). ContDiffAt.fderiv, applied with this \(k\), the smooth \(g_0\), and the infinite order inequality, gives smoothness at \(s\) of
\[
 s'\longmapsto \operatorname{fderiv}_{\mathbb R}(r\mapsto H(s'.1,r))(s'.2)
      \quad\text{with values in } Q\to_L N_i .
\]
Pair this with \(H\) and restrict at each point to get exactly the T25 ContDiffOn hypothesis \(h_J\) on \(S_{ij}\). If one computes the total derivative of \(H:A\times Q\to N_i\) instead, the material derivative is that operator composed with the inclusion of the second factor. [Parameter-dependent slice derivative, lines 709–711][sliceder] · [Derivative of the fixed-parameter inclusion][inr] · [Chain rule][chain]

**The finite difference realizes exactly the requested point jet.** For any \((a,q_*)\in S_{ij}\) and test \((v,K)\), take \(h\) from (5) for this sheet and mark. Let \(\ell_h(q')=\iota_{N_i}^{-1}L_h(t',\gamma_j^{-1}z')\); it is smooth and \(N_i\)-valued. In a material neighborhood of \(q_*\) the original \(\widehat F_j(a,q')\) lies in \(W_i\). By the cylinder identity (3), the entire normal-translated argument also belongs to \(W_i\). Thus, using the same fixed parameter direction \(h\) and the same material points,
\[
 H(a+s h,q')=H(a,q')+s\,\ell_h(q').
 \tag{6}
\]
For \(D\) as displayed this identity holds for every real \(s\) on that material neighborhood. If an open parameter budget is included in \(D\), take \(s\) sufficiently close to zero. Differentiating (6) in \(q'\) at \(q_*\) and evaluating its two components there gives, for \(\mathcal J_{q_*}(a)=(H(a,q_*),D_qH(a,q_*))\),
\[
 \mathcal J_{q_*}(a+s h)=\mathcal J_{q_*}(a)+s(v,K).
\]
The field \(\ell_h\) can be nonlinear in \(q'\): (5) identifies its jet only at \(q_*\). There is no requirement that its germ equal the affine function \(v+K(q'-q_*)\). Since the actual parameter-slice map \(\mathcal J_{q_*}\) is differentiable by \(h_J\), differentiating this coefficient line at zero yields \(D_a\mathcal J_{q_*}(h)=(v,K)\). It proves surjectivity on \(S_{ij}\), in particular at the bad zeros required by T25. This accounts exactly for (3); dropping the derivative of \(D\rho_i\) for a general defining function would not justify the calculation. [Linear parameter lines][atlasline] · [Derivative chain rule][chain] · [T25 bad-zero hypothesis][t25]

## 5. Elect once and return to each original marked pair

Conditional on the B10 T25 theorem at its registered signature, apply it with \(X=Q,\ F=N_i,\ S=S_{ij}\) and the just-computed \(h_J,h_{\rm sur}\). The result for this fixed chart pair is
\[
 \forall^{\rm ae} a\ \partial\mathrm{volume}_A,\quad
   \forall q,\ (a,q)\in S_{ij}\ \land\ H_{ij}(a,q)=0
       \ \Rightarrow\ D_q H_{ij}(a,q)\ \text{is onto }N_i .
 \tag{7}
\]
The quantifier over **all** material points is already inside the parameter AE statement. Intersect these conclusions over the finite or countable collection of chart pairs, using the same parameter space and volume even when the codomains \(N_i\) vary. To choose the parameter in a prescribed nonempty open region \(B\subset A\), use existsCommonInPositive with that region and the good properties in (7). The volume of \(B\) is positive; a positive-radius ball follows also from Metric.measure_ball_pos. Even for \(p=0\) the product-volume formula gives ball volume one. If the budget is a nonempty open ball in the original normed coefficient space \(P\), use its nonempty open preimage under \(e_A\); a preimage of its center witnesses nonemptiness. The linear equivalence serves to encode the coefficients. Every AE statement and this election uses volume on \(A\), so no volume-preserving property of \(e_A\) is needed. [Countable AE intersection][ae] · [One witness in a positive region][election] · [Nonempty open sets and balls][measureopen] · [Finite product ball including dimension zero][ballvol]

Fix the resulting single \(a\). For a marked coincidence with free time \(t\in J=(c_0,c_1)\)
\(\Delta_a(t,x,y)=i(x)-F_a(t,y)=0\), choose \(i_{\rm ch}\) with \(x\in U_{i_{\rm ch}}\), and a material chart containing \(y\). Then the ambient point \(z_{\rm amb}=F_a(t,y)=i(x)\) lies in \(W_{i_{\rm ch}}\), (1) says \(\rho_{i_{\rm ch}}(z_{\rm amb})=0\) **and** \(\Pi_{i_{\rm ch}}(z_{\rm amb})=x\). Thus (7) applies to this actual \(q\). Write \(R=D\rho_{i_{\rm ch},z_{\rm amb}}\), \(D=D_q\widehat F_{j,a}\). By the chain rule \(RD\) is onto, and by (2) the kernel of \(R\) is the image of this particular \(Di_x\). For any ambient \(w\), solve \(RDh=-Rw\); then \(w+Dh\in\ker R\), so there is a material \(u\) with \(Di_xu=w+Dh\), using the target tangent cast. This proves \(Di_xu-Dh=w\), exactly the surjectivity of the derivative of the original marked difference. Conversely, composing a surjective \((u,h)\mapsto Di_xu-Dh\) with the surjective \(R\) gives surjectivity of \(RD\). The material chart derivative is an isomorphism, so this is the required space-time/material statement. At a self-intersection one must choose the chart containing the specified \(x\). Different first-sheet preimages of the same ambient point are all covered, and the argument includes \(x=y\). [Same-point differential transport][pushfwd] · [Original quotient criterion][older]

On the stationary collar \(0\le t\le c_0\), the difference equals the spatial push-off difference and L19–L20 supply its onto spatial differential at every zero. On the stationary collar \(c_1\le t\le1\), the translated image is disjoint and there are no zeros. These cases include \(c_0,c_1\) where division by \(\eta\) cannot be used. Thus the same \(a\) gives the required relative family on the entire interval and the prescribed intersections at its ends. The compactness of the actual zero set, its manifold and boundary charts, and its boundary-parity count are the separate original L21 obligations. [Original L21 and endpoints][leaves] · [Prior zero-curve and boundary discussion][endpoints]

## 6. Formalization boundary

| Part | Source-backed input | Assembly still required for this application |
|---|---|---|
| Endpoints | Original obligations for the normal section, local push-off and finite transverse ordered pairs; prior local inverse/chord analysis | Produce one actual \(\epsilon\) with all of L19–L20; use that push-off and a disjoint translate in (4). |
| Marked sheet | Fixed-chart differentiation, orthogonal projections, \(\alpha\)-IFT, same inverse smooth at every point of its reduced target | Construct \(U,O,W,\Pi,\rho\) simultaneously; prove (1)–(3) including the ambient tangent cast. |
| Relative family | Published finite scalar atlas, joint affine family and its actual first-jet surjection | Assemble both ambient slots, mix *coefficient arrays* into fixed-\(N_i\) directions, and verify (4)–(6) in the true time/material chart. |
| AE election | B10 T25 is a registered conditional contract; countable AE intersection, positive volume and common election are available | Supply the actual functions, domains, \(h_J\) and bad-zero surjectivity; consume a verified T25 result when one is available, then transport the chosen parameter back to every marked pair. |

The published regular-level graph is also available downstream **after** a valid regular difference map is supplied. Its graph-image equality by itself gives neither this first-sheet defining function nor the original parameter/election. This draft records no B10 execution, new claim, change of ownership, or completed Lean proof of the horizontal-start geometry or Theorem 1.

## Pinned sources

The manuscript revision, the project review revision, the upstream globalEmbedding revision and the Mathlib revision are included in the links below. Line anchors identify the beginning of a declaration or of the indicated proof fragment. The original review document and the B10 plan are status/assembly evidence; the named Lean files are source evidence for the component declarations.

[paper]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L84
[paperpush]: https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L111
[leaves]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/6b5ad23da08488310346fe7353e5a155d4806949/CriticalEmbedding/Reference/LEAF_OBLIGATIONS.md#L49
[t25]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/6b5ad23da08488310346fe7353e5a155d4806949/CriticalEmbedding/NewBatch10/first-jet-regular-zeros-plan.md#L16
[t25issue]: https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7453733453
[older]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/6b5ad23da08488310346fe7353e5a155d4806949/CriticalEmbedding/NewBatch01/StressChartTransport/Logs/reference-zero-set-review-04/HANDOFF.md#L93
[push]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/6b5ad23da08488310346fe7353e5a155d4806949/CriticalEmbedding/NewBatch01/StressChartTransport/Logs/reference-zero-set-review-04/HANDOFF.md#L228
[cutoff]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean#L147
[collar]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/6b5ad23da08488310346fe7353e5a155d4806949/CriticalEmbedding/NewBatch01/StressChartTransport/Logs/reference-zero-set-review-04/HANDOFF.md#L64
[ext]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/IsManifold/ExtChartAt.lean#L437
[boundary]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/BoundarylessChartTargetOpen.lean#L16
[atlasInv]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ContMDiff/Atlas.lean#L122
[derInj]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/FixedChartDerivativeInjective.lean#L18
[projections]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L120
[rangeEquiv]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Module/Submodule/Equiv.lean#L165
[contEquiv]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Module/FiniteDimension.lean#L368
[ift]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/InverseFunctionTheorem/ContDiff.lean#L31
[invertible]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Operator/BoundedLinearMaps.lean#L563
[restrict]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/OpenPartialHomeomorph/IsImage.lean#L216
[smoothInv]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Operations.lean#L888
[level]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/RegularLevelLocalGraph.lean#L56
[openpre]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/ContinuousOn.lean#L188
[leftRight]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/OpenPartialHomeomorph/Defs.lean#L164
[compact]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Compactness/Compact.lean#L208
[pushfwd]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/GeneralChartPushforward.lean#L15
[chartder]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/MFDeriv/Atlas.lean#L403
[normalrange]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/FixedChartNormalRange.lean#L30
[chain]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Comp.lean#L177
[atlas]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/6b5ad23da08488310346fe7353e5a155d4806949/CriticalEmbedding/Incidence/FiniteJetFamily.lean#L22
[atlasline]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/6b5ad23da08488310346fe7353e5a155d4806949/CriticalEmbedding/Incidence/FiniteJetFamily.lean#L181
[globaljet]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/6b5ad23da08488310346fe7353e5a155d4806949/CriticalEmbedding/Coefficients/Continuation/GlobalJetAtlasParameter.lean#L104
[affinejet]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/6b5ad23da08488310346fe7353e5a155d4806949/CriticalEmbedding/Coefficients/Continuation/AffineGlobalJetFamily.lean#L21
[sliceder]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Comp.lean#L709
[inr]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Prod.lean#L79
[ae]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/OuterMeasure/AE.lean#L151
[election]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/6b5ad23da08488310346fe7353e5a155d4806949/CriticalEmbedding/Coefficients/Continuation/CommonElection.lean#L20
[measureopen]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/OpenPos.lean#L47
[ballvol]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean#L273
[endpoints]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/6b5ad23da08488310346fe7353e5a155d4806949/CriticalEmbedding/NewBatch01/StressChartTransport/Logs/reference-zero-set-review-04/HANDOFF.md#L122
