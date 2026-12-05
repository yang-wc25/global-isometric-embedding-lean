# From the Schur second derivative to the full radial polynomial

At a transverse corank-two covector, the Schur complement identifies the first nonzero derivative of the determinant. At two sampled angles, the radial estimate interpolates the **full determinant polynomial in a fixed stress frame**. The same second derivative enters both steps. A frame factor that varies along a radius can preserve the local second derivative up to a nonzero multiple and still change whether the radial expression is a polynomial. The fixed manuscript makes the distinction at lines 1963 and 2861–2873. This mathematical handoff concerns original #6's P05, B01's angular hosts, B07's radial estimate and original #8's Q02.04. It adds no Lean declaration, node or claim. Manuscript commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. [Ordinary-point Hessian](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1959-L1965) · [Two radial variables](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2853-L2874)

## A quantitative statement at one angular anchor

Fix the material reference \(z\) and full frames so \(M_z(\xi)\) is an \(n\times n\) matrix linear in the covector \(\xi\). Put \(p_z(\xi)=\det M_z(\xi)\). At an ordinary point \(u\), reorder rows and columns to expose an invertible \((n-2)\)-square block \(A\). On its pivot neighborhood write
\[
 M=\begin{pmatrix}A&B\\ C&D\end{pmatrix},\qquad
 S=D-CA^{-1}B,\qquad p_z=g\det S,\qquad g=\pm\det A .
\]
The sign accounts for the two permutations. Corank two and the size of \(A\) imply \(S(u)=0\). For any covector variation \(v\),
\[
 S(u+sv)=s\,DS(u)v+O(s^2),\qquad
 \det S(u+sv)=s^2\det(DS(u)v)+O(s^3).
\]
The last equality uses the ordinary determinant of a two-by-two matrix. Hence \(p_z(u)=0\), \(Dp_z(u)=0\), and the unnormalized quadratic needed by the second angular host is
\[
 Q_u(v)=D^2p_z(u)[v,v]=2g(u)\det(DS(u)v).
\]
More generally \(D^2(bp_z)(u)=b(u)D^2p_z(u)\) for a smooth local unit \(b\). All terms differentiating \(b\) contain either \(p_z(u)\) or \(Dp_z(u)\). This identity controls the second derivative at \(u\).

Here is the size of a witness to that quadratic. Assume \(|\det A(u)|\ge\delta>0\) and \(DS(u)\) has a right inverse \(R\) with operator norm at most \(L>0\), using Frobenius norm on \(\mathrm{Mat}_2(\mathbb R)\). Set \(v=R(I_2)\). Since \(DS(u)v=I_2\ne0\), \(v\ne0\), and \(\|v\|\le L\sqrt2\). The preceding formula gives \(|Q_u(v)|=2|\det A(u)|\). Taking \(e=v/\|v\|\) yields
\[
 \sup_{\|e\|=1}|Q_u(e)|\ \ge\ \frac{2|\det A(u)|}{\|v\|^2}
 \ \ge\ \frac{\delta}{L^2}.
\]
A pointwise surjection supplies a right inverse at one point. For a bound uniform in the first angle and material data, choose smaller compact pivot guards. On a continuous family of onto \(DS\), local right inverses are continuous on smaller invertible-minor charts. A finite cover then gives a common \(L\). The same compactness and the retained pivot guard give \(\delta\). If a further frame unit is used, its absolute lower bound on the guard enters the estimate.

## Matching the normalization of the second angular host

B01's host estimate tests quadratics whose **coordinate coefficient functional has norm one**. For each elected covector frame \(T\) write \(c_u=\operatorname{homogeneousCoefficientNorm}(Q_u\circ T)\) in the affine host convention. The operator norm above and this coefficient norm are comparable on the finite-dimensional space of quadratic forms. In the direction used here, evaluation on the unit sphere gives
\[
 \sup_{\|e\|=1}|Q_u(e)|\le C_{\rm fr}\,c_u .
\]
For example, express \(e\) in frame coordinates, apply the coefficient functional to the coordinate products \(e_i e_j\), and bound the norm of this finite product vector. Continuity and bounds for the inverse frames on the same compact charts give a common \(C_{\rm fr}>0\). Thus \(c_u\ge c_0=\delta/(C_{\rm fr}L^2)>0\). Apply the host estimate to the *same* quadratic divided by \(c_u\). The raw bad set at threshold \(t\) lies in its normalized bad set at threshold \(t/c_0\). One may take \(h\) small enough for \(t/c_0\) to meet that theorem's small-threshold hypothesis when \(t=h^{\eta/2}\). This preserves the angular exponent \(s\) and pays \(c_0^{-s}\) in the constant. The unit test is on the second broad patch for the chosen first angle. The lower norm does not assert \(Q_u(u')\ne0\) for every second angle. [Coefficient norm tests](../NewBatch01/HostRefinements/QuadraticNormalization.lean) · [Physical host and normalized sublevel bound](../NewBatch01/HostRefinements/MixedStressSublevel.lean) · [Compact parameter version](../NewBatch01/ActualHosts/QuadraticFamilySublevel.lean)

## A linear pencil with two transverse ordinary points

Let the real covector variables be \((x,B)\in\mathbb R\oplus\mathrm{Mat}_2(\mathbb R)\), a five-dimensional vector space. Define a five-by-five pencil by
\[
 U(B)=\begin{pmatrix}B\\0_{1\times2}\end{pmatrix},\qquad
 V(B)=\begin{pmatrix}B&0_{2\times1}\end{pmatrix},\qquad
 M(x,B)=\begin{pmatrix}xI_3&U(B)\\ V(B)&B\end{pmatrix}.
\]
All entries are linear, \(V(B)U(B)=B^2\), and \(S(x,B)=B-B^2/x\) where \(x\ne0\). This is an example in the class of general real linear matrix pencils. \(B\) ranges over all real two-by-two matrices, including nonsymmetric ones. The example tests the algebra of replacing the full determinant and makes no assertion about realizing the manuscript's full geometric stress-row data.

Take \(u=(1,0)\) and \(u'=(1,I_2)\). At both, \(A=I_3\) and \(S=0\), so each has corank exactly two. The two Schur derivatives, on variations \((\dot x,\dot B)\), are \(\dot B\) at \(u\) and \(\dot x I_2-\dot B\) at \(u'\). Both are onto the full four-dimensional matrix space. On the two radial variables with \(\alpha,\beta>0\), \(x=\alpha+\beta,\ B=\beta I_2\), so
\[
 \det S(\alpha u+\beta u')=\frac{\alpha^2\beta^2}{(\alpha+\beta)^2},
 \qquad
 p(\alpha u+\beta u')=(\alpha+\beta)\alpha^2\beta^2.
\]
The first expression cannot equal a polynomial on any open radial rectangle: multiplying such an identity by \((\alpha+\beta)^2\) would give a polynomial identity everywhere. At \(\alpha=-\beta\ne0\) its two sides would be zero and \(\beta^4\). The full determinant has degree five and its \(\alpha^3\beta^2\) coefficient is one. Independently \(p(u+s u')=(1+s)s^2\), hence \(D^2p(u)[u',u']=2\). Thus this pair passes the nonzero angular Hessian test as well. The example isolates the failure of direct polynomial interpolation on \(\det S\).

## The polynomial passed to the radial estimate

Freeze all remaining labels and use the manuscript's original \(p_z\). In \(p_z(k_0+c_1\alpha u+c_2\beta u')\) the monomial \(\alpha^{n-2}\beta^2\) has total degree \(n\). Terms using \(k_0\) cannot contribute. Its coefficient is \(c_1^{n-2}c_2^2 Q_u(u')/2\). On the good angles its absolute value is at least \(\varrho^n h^{\eta/2}/2\). This supplies the floor for the existing nested-polynomial area estimate with inner index \(n-2\), outer index two, and the same polynomial that defines the event.

If an entire radial box has separately proved bounds \(0<a\le |g|\le b\), then \(\{|\det S|\le T\}\subseteq\{|p_z|\le bT\}\) and \(\{|p_z|\le T\}\subseteq\{|\det S|\le T/a\}\) there. Such a comparison changes sublevel thresholds. It does not turn \(\det S\) into a polynomial, and a pivot tested only at \(u\) need not remain invertible throughout the box.

Original #6 records the first Schur term and its persistence in P05.02.a–d. B01 supplies the quoted normalized host estimates. B07's radial handoff already derives the coefficient formula and the threshold ratio, and its actual `area_pow_mul_abs_bivariate_coeff_le` handles both interpolation steps. Original #8 retains Q02.04 for the common physical frame, the actual sampled event and the transfer to its support. The explicit right-inverse bound and pencil above explain this particular handoff. The calculation gives no counterexample to the fixed manuscript, which specifies the full polynomial in line 2861. [P05 dependency plan](../SignedPencils/PROOF_BLUEPRINT.md) · [B07 radial handoff](../NewBatch07/Sublevel/RADIAL_HANDOFF_AUDIT.md) · [B07 area theorem](../NewBatch07/Sublevel/BivariateCoefficientSublevel.lean) · [Q02.04 dependencies](../Correction/Phase1/dependencies.json)
