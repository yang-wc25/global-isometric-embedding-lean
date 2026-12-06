# Finite Gaussian two-row solver: reuse and proof boundaries

This is a mathematical and source review within B10's existing handoff responsibility. The finite two-row construction Q01.05p, the genuine primary waves Q02.01, and their physical estimates remain owned by original Correction #8. No new node, public Lean declaration, or implementation is claimed here. Theorem 1 remains OPEN.

The fixed project sources were read at `4399197c02501ab2f9bf7fa7001a93bbd31d182c` and, where stated in the source inventory, at its successor `4b43bf5e17bad031dba8bbac4737139e5252b038`. The latter adds only B01's AH40 candidate archive; every pre-existing blob is unchanged. The paper is fixed at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, manuscript blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. Mathlib is fixed at `56a005855ea17e0b0958f73ec801ae140b0a1679`. This review adds no Lean or Lake execution. B10's accepted total remains 106 names, from the previously completed native release.

## 1. The existing boundary and the useful simplification

The original blueprint explicitly separates a finite polynomial branch from the full Schwartz-space inverse. Its Q01.05p asks for the same pair of polynomial unknowns for the actual two rows, with degrees \(D+2\) and \(D\), for data of degree at most \(D+1\). It then selects a smooth right inverse in fixed coefficient bases. Q01.04f and Q01.05a–h retain the occupation isometry, density, completion, and physical seminorm work needed for arbitrary Schwartz input. [Original blueprint, 44–63](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L44)

There are two finite algebraic verifications:

1. **Prefer the published Wick equivalence.** Its actual multiplication and derivative identities conjugate the Gaussian polynomial curl to an ordinary first-order polynomial operator. Together with linear substitution and its degree bound, this uses the same polynomial type and existing B10 results.
2. **Use ordinary degree filtration as an independent check.** Direct expansion shows that the additional second-order term lowers degree by two. The shifted spectrum of the homogeneous diagonal blocks then proves invertibility on each fixed cutoff.

Neither verification needs a physical Schwartz function to be evaluated at complex coordinates. Neither gives a bound uniform as the cutoff tends to infinity. The first route substantially overlaps the already published `HermiteSubstitutionHandoff.md`; this document makes the finite proof and the remaining primitive, parameter, and primary-wave obligations explicit. Its historical statement that T11 awaited publication describes that older snapshot. T9–T12 are now published. [Earlier handoff](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/NewBatch10/HermiteSubstitutionHandoff.md) · [Existing ownership boundary](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7445698006)

## 2. Keep the actual rows, signs, and normalization

Work first in the paper's real variables \(Y\), after the positive real whitening of the imaginary phase matrix. Let \(m>0\), and let \(X_1,X_2\in\mathbb C^n\) be complex linearly independent. Define
\[
 \delta_j=\sum_i X_{j,i}\partial_i,\qquad
 \delta_j^*=-\sum_i\overline{X_{j,i}}\partial_i+
                   2m\sum_i\overline{X_{j,i}}Y_i.
\]
Write \(U\) for the paper's second unknown \(D\), to distinguish it from the degree cutoff. The actual equations are
\[
 \delta_j A-\delta_j^*U=g_j,\qquad j=1,2.
\]
Taking the first derivative of the second row minus the second derivative of the first row gives
\[
 \mathcal C U=\delta_1g_2-\delta_2g_1,\qquad
 \mathcal C=\delta_2\delta_1^*-\delta_1\delta_2^*.
\]
For
\[
 Z_{ij}=2i\bigl(X_{1,i}\overline{X_{2,j}}-
                    X_{2,i}\overline{X_{1,j}}\bigr)
\]
the full expansion is
\[
 \frac{\mathcal C}{im}
 =\operatorname{tr}Z+
       \sum_{i,j}Z_{ij}
       \left(Y_j\partial_i-\frac1{2m}\partial_j\partial_i\right).
 \tag{1}
\]
The scalar trace is part of the operator, including on constants. The identity \(imZ_{ij}=2m(X_{2,i}\overline{X_{1,j}}-X_{1,i}\overline{X_{2,j}})\) checks its sign. [Paper, 2643–2692](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2643)

The published Lean polynomial variables are \(t=\sqrt{2m}\,Y\). In those variables the creation operator is \(t_j-\partial_{t_j}\), and each actual row contains a factor \(\sqrt{2m}\). Thus the coefficient of the contracted second derivative in (1) becomes \(-1\). The source declaration `gaussianPolynomial_curl_trace` proves the normalized formula with the same index order: creation index \(j\), derivative index \(i\), and the full trace. The physical real dilation, its effect on the Gaussian measure, the preceding whitening, and chirped physical synthesis are additional interfaces; a normalized polynomial identity does not discharge them. [Actual row definitions and trace formula](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/Correction/Phase1/GaussianPolynomialRows.lean#L67) · [Creation definition](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/Correction/Phase1/PolynomialCurl.lean#L27)

## 3. Finite curl inversion in the existing polynomial space

Use
\[
 T_D=\{p\in\mathbb C[Y_1,\ldots,Y_n]:\deg p\le D\}.
\]
The actual type is `MvPolynomial ι ℂ` and its existing submodule `MvPolynomial.restrictTotalDegree ι ℂ D`. Mathlib already provides finite generation for finite \(ι\), homogeneous projections and their finite sum reconstruction. There is no reason to introduce another polynomial representation. [Cutoff submodule](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/MvPolynomial/Basic.lean#L164) · [Homogeneous components](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/MvPolynomial/Homogeneous.lean#L512)

### 3.1 Reuse the exact Wick identities

Let \(W\) be the published `CriticalEmbedding.NewBatch10.hermiteWickEquiv`. Its source and target share the same Lean type, but the source variables \(z_i\) are formal creator variables and the target variables \(t_i\) are normalized Hermite coordinates. For every polynomial \(p\),
\[
 W(z_jp)=\operatorname{creation}_j(Wp),\qquad
 \partial_i(Wp)=W(\partial_i p),
\]
and membership in \(T_D\) is equivalent before and after \(W\). Complex linearity therefore gives the exact whole-polynomial intertwining
\[
 \left(\operatorname{tr}Z+\sum_{i,j}Z_{ij}
             \operatorname{creation}_j\partial_i\right)W
 =
 W\left(\operatorname{tr}Z+\sum_{i,j}Z_{ij}z_j\partial_i\right).
 \tag{2}
\]
Multiplying (2) by \(im\) gives the normalized actual curl. This is a composition of the published rules, not a new accepted declaration. In particular \(W\) is not being treated as an algebra equivalence: \(W(z_i^2)=t_i^2-1\). [Wick equivalence and cutoff](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/NewBatch10/HermiteWickCoordinates.lean#L46) · [Both operator identities](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/NewBatch10/HermiteWickOperators.lean#L36)

The symbolic operator on the right of (2) preserves every ordinary homogeneous degree. A fixed invertible linear substitution preserves \(T_D\) in both directions. B10's published `pderiv_bind₁` supplies the actual chain rule, and `totalDegree_bind₁_le` gives this cutoff preservation immediately when each substituted generator has degree at most one; apply it also to the inverse substitution. [Substitution derivative](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/NewBatch10/PolynomialSubstitutionDerivative.lean#L17) · [Substitution degree bound](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/NewBatch10/PolynomialSubstitutionDegree.lean#L16)

### 3.2 The left eigenforms fix the transpose

Let \(Zv_k=\lambda_kv_k\) be a Hermitian orthonormal eigenbasis, and write \(V_{\rm eig}=[v_1\ \cdots\ v_n]\) for its matrix. The required polynomial linear form is
\[
 \ell_k(Y)=v_k^*Y.
\]
Its coefficient column is \(\overline{v_k}\), satisfying \(Z^\top\overline{v_k}=\lambda_k\overline{v_k}\). For a row covector \(c\), the operator \(\sum Z_{ij}Y_j\partial_i\) sends \(cY\) to \((cZ)Y\). Consequently the products \(\ell^\alpha\) form a basis of each symbolic homogeneous block, with shifted eigenvalues
\[
 \operatorname{tr}Z+\sum_k\alpha_k\lambda_k.
 \tag{3}
\]
Using (2), the actual curl has \(im\) times the shifted eigenvalues in (3). The map \(Y\mapsto V_{\rm eig}^*Y\) here collects these left eigenforms and is formal substitution of complex polynomials. It is not a change of real integration variables or an operation on an arbitrary Schwartz function.

For the paper's rank-two Hermitian matrix the only nonzero eigenvalues are \(\lambda_+>0>\lambda_-\). Hence (3) becomes
\[
 (p+1)\lambda_++(q+1)\lambda_-,
 \qquad p,q\ge0,\quad p+q\le D.
 \tag{4}
\]
Spectator occupations can account for the difference between \(p+q\) and the full degree. Nonvanishing of every value in (4), together with \(m>0\), proves invertibility of the actual restriction \(\mathcal C:T_D\to T_D\). No truncation projection is inserted into the equation.

As an independent check directly in the physical polynomial variables, the second derivative term of (1) lowers degree by two. The induced homogeneous diagonal blocks have exactly (3), so degree-by-degree elimination gives the same conclusion. Mathlib's `Matrix.BlockTriangular.det` and `Matrix.isUnit_iff_isUnit_det` are available if the owner chooses this route; they still require proof that the matrix being used is the actual operator in the chosen basis. The Wick route avoids adding a separate generic block-matrix wrapper. [Block determinant](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/Block.lean#L348) · [Matrix invertibility and determinant](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L125)

The published `physicalCurl_finiteDiagonalCurlInverse` already gives a right inverse on \(T_D\), but its premise `hdiag` says the curl matrix of the actual supplied rows is diagonal. Its following compatibility theorem uses the same inverse and the same data. Transporting this result to general rows, or using the direct construction above, remains original #8's finite branch. [Current diagonal theorem, 59–95](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/Correction/Phase1/HermiteFiniteCurlInverse.lean#L59)

For the direct Wick route, one can reuse the public `finiteDiagonalCurlInverse_basis` without first proving separate rotation identities for both Gaussian rows. If \(\sigma\) is substitution by the left eigenforms, \((W\sigma z^\alpha)_{|\alpha|\le D}\) is an actual eigenbasis with eigenvalue \(im\sum_k\lambda_k(\alpha_k+1)\). Compare on this basis with the existing diagonal inverse's reciprocal action, transporting by \(W\sigma W^{-1}\) restricted to \(T_D\). This uses the actual curl identity (2); it does not pass an unproved `hdiag` premise to the physical diagonal theorem. The older handoff obtains the same finite inverse by first transporting both rows. The direct normal-ordered-operator comparison is a shorter assembly route using those existing results. [Existing inverse on its basis](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/Correction/Phase1/HermiteFiniteCurlInverse.lean#L49)

## 4. Recover both equations with one polynomial primitive

For \(g_1,g_2\in T_{D+1}\), define
\[
 U=(\mathcal C|_{T_D})^{-1}(\delta_1g_2-\delta_2g_1),\qquad
 h_j=g_j+\delta_j^*U.
\]
The data curl has degree at most \(D\), \(U\in T_D\), and \(h_j\in T_{D+1}\). The same inverse equation gives \(\delta_1h_2=\delta_2h_1\). The existing `gaussianPolynomial_corrected_rows_compatible` has precisely this same-input requirement. [Compatibility](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/Correction/Phase1/GaussianPolynomialRows.lean#L120)

Because \(X_1,X_2\) are independent, a complex linear coordinate system on formal polynomials makes their directional derivatives \(\partial_1,\partial_2\). Perform this reduction on the corrected derivative-only equations. An arbitrary complex row operation on the original equations would transform the derivative and adjoint coefficients differently, since the adjoints conjugate their rows.

There is a short algebraic primitive in these coordinates. Decompose the corrected data by **active degree**, assigning weight one to the first two variables and weight zero to all spectator variables. Let \(u_r,v_r\) be their components of active degree \(r\). Compatibility holds componentwise. Set
\[
 A_r=\frac{y_1u_r+y_2v_r}{r+1},\qquad A=\sum_r A_r.
 \tag{5}
\]
With \(E=y_1\partial_1+y_2\partial_2\), the weighted Euler identity gives
\[
 \partial_1(y_1u_r+y_2v_r)=u_r+Eu_r=(r+1)u_r,
\]
and similarly for the second row. The sum is finite. It vanishes on the slice \(y_1=y_2=0\), fixing the arbitrary spectator-polynomial integration constant. Every operation is complex linear in the corrected data, and ordinary total degree increases by at most one. Thus
\[
 \deg U\le D,\qquad \deg A\le D+2,\qquad
 \delta_jA-\delta_j^*U=g_j\quad(j=1,2).
\]
When implementing (5) in the normalized Lean variables, the actual directions are \(\sqrt{2m}\,X_j\); use these directions in the coordinate map, or explicitly divide the corrected data by that common factor.

The needed source APIs are `weightedHomogeneousComponent`, its finite reconstruction, `IsWeightedHomogeneous.pderiv`, and `IsWeightedHomogeneous.sum_weight_X_mul_pderiv` on the existing polynomial type. The componentwise compatibility and the cutoff bound still need formal assembly. The already published `gaussianOccupationPrimitive_spec` offers the separate coordinate-occupation route, with its own stated compatibility and zero-double-vacuum convention. [Weighted decomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/MvPolynomial/WeightedHomogeneous.lean#L375) · [Weighted derivative and Euler identities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/MvPolynomial/EulerIdentity.lean#L31) · [Existing occupation primitive](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/Correction/Phase1/OccupationPrimitive.lean#L234)

An equivalent formula avoids selecting a spectator basis. Put \(B=[X_1\ X_2]\), \(S=(B^*B)^{-1}B^*\), \(P=I-BS\), and \(\tau=SY\). Then
\[
 A(Y)=\int_0^1\sum_{j=1}^2\tau_j
                      h_j(PY+sB\tau)\,ds.
 \tag{6}
\]
The integral is coefficientwise integration of a polynomial in \(s\), so it is a finite algebraic formula. Indeed \(SX_k=e_k\), \(PX_k=0\); differentiating the integrand along \(X_k\) and using compatibility gives \(\frac{d}{ds}[s\,h_k(PY+sB\tau)]\). Its boundary value is \(h_k(Y)\). The potentially complex arguments in (6) are allowed for complex polynomials; this formula is not asserted for arbitrary physical Schwartz data.

## 5. Select a smooth family and state the scale inputs

The preceding construction establishes pointwise surjectivity of the actual fixed-degree two-row map
\[
 \mathscr L_z:T_{D+2}\times T_D\longrightarrow(T_{D+1})^2.
\]
Choose fixed monomial coefficient bases and fixed Hermitian inner products after whitening. For real parameters \(z=(x,\theta)\), the matrix entries of \(\mathscr L_z\) are smooth. On its surjectivity locus set
\[
 R_z=\mathscr L_z^*
       (\mathscr L_z\mathscr L_z^*)^{-1}.
 \tag{7}
\]
Then \(\mathscr L_zR_z=I\), and \(R_z\) is a single complex-linear right inverse with real-smooth dependence. The spectral eigenforms used above establish surjectivity; they are not differentiated. The final selection (7) need not preserve the particular integration-constant convention of (5); its codomain already preserves the required degree bounds.

For the smoothness proof, complex conjugation is the real continuous linear equivalence `Complex.conjCLE`. Treat the finite complex operator algebra as a real normed algebra and apply `contDiffAt_ringInverse (𝕜 := ℝ)` at its units. A claim of complex holomorphic dependence on the adjoint would be wrong. The original blueprint already prescribes (7); this review supplies no replacement generic theorem. [Original fixed-basis construction](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L63) · [Real conjugation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Complex/Basic.lean#L246) · [Real algebra inversion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Operations.lean#L769)

Uniform estimates require a common controlled parameter class: fixed finite \(D\), the allowed positive frequencies, bounded whitening and its inverse, bounded actual row data, a nondegenerate two-direction Gram matrix, and positive finite divisor floors. On a fixed compact subfamily of this class, the smallest singular value of \(\mathscr L_z\) has a positive lower bound. For the paper's finite positive frequency set there is no frequency limit approaching zero.

For each requested mixed derivative, the actual family must also satisfy the material and angular tables
\[
 \|\partial_x^\alpha\partial_\theta^\beta\mathscr L_z\|
       \le C_{\alpha,\beta}b^{-|\alpha|},
\]
together with scale-independent bounds on the zeroth-order data and on \((\mathscr L_z\mathscr L_z^*)^{-1}\). Differentiating \(A^{-1}A=I\) gives
\[
 \partial A^{-1}=-A^{-1}(\partial A)A^{-1}.
\]
At any fixed order, the product rule distributes exactly \(|\alpha|\) material derivatives among the input factors. It therefore preserves the power \(b^{-|\alpha|}\), while angular differentiation changes only finite constants. Pointwise invertibility alone does not prove any of these uniform hypotheses. In particular a bound that already grows with a small parameter is generally raised to additional powers by inverse differentiation.

The paper fixes the transport depth first, then shrinks an open angular patch to retain the finite floors through \(p+q\le3S-2\). Its infinite Diophantine condition is imposed only at sampled sites. Requiring that infinite condition throughout the open patch, or differentiating a pointwise infinite inverse there, changes the argument. [Finite patch and derivative order](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2741) · [Actual material tables](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2563)

## 6. The primary-wave recurrence uses exactly this finite cutoff

Let \(d\) denote the paper's envelope width, and reserve capital \(D\) for polynomial degree. After freezing the center and angle and dividing by the leading \(w\) and exponential, the actual primary operator has the form
\[
 iM_{z+dY}(\xi)+
 dM_{z+dY}(\partial_Y+iHY)+d^2J_0(z+dY),
\]
where \(J_0\) is the projected connection's zeroth-order term. Its coefficient \(P_k\), for \(k\ge1\), raises ordinary polynomial degree by at most \(k\). The three sources use Taylor orders \(k,k-1,k-2\), with absent negative orders. The derivative part and the connection part actually raise degree by at most \(k-2\); multiplication by the linear \(HY\) restores the upper bound \(k\). The inherited slow tables give \(P_k=O(b^{1-k})\) on each fixed polynomial cutoff. \(P_0=iM_0\) is separately \(O(1)\); the \(k\ge1\) estimate must not be extended to \(k=0\). [Actual expansion](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2752)

Assume \(0<b\le1\), as in the small-scale construction, and suppose the earlier coefficients satisfy \(\deg C_i\le3i\) and \(C_i=O(b^{-i})\). The step has the following actual data.

| Object at step \(j\ge1\) | Ordinary degree bound | Coefficient bound |
|---|---:|---:|
| \(-\sum_{k=1}^jP_kC_{j-k}\) | \(3j-2\) | \(O(b^{1-j})\) |
| Complementary solution \(C_j^\perp\) using the inverse of \(P_0\) restricted to the chosen source complement, onto \(\operatorname{im}P_0\) | \(3j-2\) | \(O(b^{1-j})\) |
| Next left forcing from \(P_1C_j^\perp\) | \(3j-1\) | \(O(b^{1-j})\) |
| Next left forcing from \(P_kC_{j+1-k}\), \(k\ge2\) | \(3j+3-2k\le3j-1\) | \(O(b^{-j})\) |
| Curl of the combined next left forcing | \(3j-2\) | \(O(b^{-j})\) |
| Its two-row response \((A_j,U_j)\) | \(3j,\ 3j-2\) | \(O(b^{-j})\) |
| Null correction \(BA_j+\overline B U_j\) and full \(C_j\) | \(3j\) | \(O(b^{-j})\) |

The complementary forcing belongs to the image because the previous step solved its two left readings. At \(j=1\), \(C_0=B\) is constant in \(Y\), and the left readings of \(P_1B\) vanish by the actual geometric identity \(HX_a=f_a\). Thus the first step has complementary degree one, left-forcing degree two, and final degree three. The finite curl cutoff is \(D=1\).

At the top \(j=S\), solving the two left readings of order \(S+1\) does not require solving the whole order-\(S+1\) coefficient. The image component may remain. Its size is \(O(d^{S+1}b^{-S})\) before multiplication by \(w\), yielding \(O(wd(d/b)^S)\), consistent with the stated weaker \(O(w(d/b)^S)\) when \(d\le1\). No \(C_{S+1}\), no extra re-projection of the highest polynomial terms, and no divisor beyond \(3S-2\) are required by this recurrence.

The owner must still identify the actual Taylor coefficients and prove the recurrence for the same finite family \(C_j\), including all requested center and angle derivatives. Taylor remainder and Gaussian tail estimates, cutting the covector, and reconstructing with the original actual second form are later analytic steps. The finite algebra alone does not produce the full physical residual. [Top-order residual and reconstruction](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2784) · [Q02.01 contract](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L65)

## 7. Counterchecks that delimit the contract

These tests distinguish missing hypotheses from incorrect coordinate or cutoff implementations. The examples that drop independence, finite nonresonance, or uniform control violate the corresponding input contract. The coordinate and primitive checks can use admissible finite algebraic data. None establishes a counterexample to Theorem 1.

| Omitted or mistaken requirement | Explicit check | Consequence |
|---|---|---|
| Left eigenform versus right eigenvector | \(X_1=(1,0)\), \(X_2=(i/2,1)\) gives \(Z=\begin{pmatrix}2&2i\\-2i&0\end{pmatrix}\). The first-order part sends \(Y_1\) to \(2Y_1+2iY_2\). | A transpose or conjugation error changes the off-diagonal sign. |
| Finite nonresonance | \(X_1=e_1,X_2=e_2,D=0\) gives \(\operatorname{tr}Z=0\). Data \(g_1=0,g_2=Y_1\) have curl \(1\), while \(\mathcal C\) vanishes on \(T_0\). | Independence alone cannot give the required degree-zero curl inverse. |
| Complex independence of the two directions | \(X_1=e_1,X_2=i e_1\) gives \(Z=4e_1e_1^*\), whose finite shifted eigenvalues are all nonzero. Data \((g_1,g_2)=(1,-i)\) require \(\delta_1^*U=-1\). | No polynomial \(U\) exists: in the active variable its nonzero leading degree would be raised by one. Curl invertibility does not replace independence. |
| Uniform control of the actual rows | \(X_1=\varepsilon e_1\), \(X_2=\varepsilon^{-1}(i e_1/2+e_2)\) keep \(Z\), its eigenvalues \(1\pm\sqrt5\), and all finite floors unchanged. | Unit forcing in the first row needs fixed-degree coefficient norm at least \(c/\varepsilon\). Spectral floors alone do not control the two-row inverse. |
| Active degree in (5) | For \(u=y_3,v=0\), active degree is zero and \(A=y_1y_3\). Dividing by ordinary total degree plus one gives \(y_1y_3/2\). | Spectator variables cannot enter the denominator. |
| The final \(D+2\) bound | Compatible coordinate data \((y_1^{D+1},0)\) force a primitive containing \(y_1^{D+2}/(D+2)\). | A cutoff \(D+1\) for the first unknown would change the actual equation. |
| Derivative inputs behind inverse estimates | The scalar family \(L_b(x)=e^{ix/b^2}\) has unit Gram matrix but its inverse derivative has size \(b^{-2}\). | A uniform inverse norm does not imply the claimed \(b^{-1}\) material derivative scale. |

The paper's independent directions are stated in 2548–2551. For \(B_X=[X_1\ X_2]\) before whitening and \(Q=\operatorname{Im}H\), their geometric source in 1956–1957 is the positive weighted Gram matrix \(B_X^*QB_X=T\). After whitening, this becomes the ordinary Gram identity \((Q^{1/2}B_X)^*(Q^{1/2}B_X)=T>0\); the unwhitened ordinary Gram matrix is not asserted to stay unchanged. The rank-two inertia and controlled compact windows exclude the dependent and degenerating-row examples. [Geometric input](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1956)

## 8. What is still required for the same actual finite correction

The current `occupationDivision_weighted_square_sum` proves a weighted occupation-coefficient estimate under the full Diophantine lower bound and input summability. It charges two degree powers and the stated divisor factor. It does not on its own identify the resulting coefficient array with the solution of the physical rows or supply the two Schwartz seminorm comparisons. Conversely, the finite proof above does not establish that infinite weighted estimate. Both branches remain necessary where their respective consumers ask for them. [Coefficient estimate](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/Correction/Phase1/OccupationDivisionChecks.lean#L119) · [Original physical audit](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/Correction/Phase1/INDEPENDENT_AUDIT.md#L20)

The first upstream geometric obligation is still I04/P04: the actual divided second form, its kernel, controlled complement inverse, and true two-row windows of the same comparison map. Downstream Q03 must fit the mean in that same kernel and restore its normal complement in the full symmetric tensor. Q04 must use the same sampled graph and the same
\[
 V=tX+t^2(Y+P)+t^3(Z+R)+t^4U
\]
for every velocity bound and every residual term.

There is an existing algebraic consumer `materialQuartic_return_bound_of_four`: for \(h=t^2\), it accepts the four actual velocity tables and the four low-order defect bounds and gives the corresponding estimates for the same quartic position, at the specified chart, point and test vectors. It does not produce those four positions, all chart suprema, or their uniform prices. Original Q04.05 still owns that construction. The exact transfer to the unsmoothed prior map must retain the cross term with \(d(W-S_bW)\) and the same \(dV\). [Quartic consumer](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/Correction/Phase1/QuarticLowDefectBounds.lean#L83) · [Same-position finite return and transfer](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b43bf5e17bad031dba8bbac4737139e5252b038/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L89)

## 9. Verification and ownership record

This packet records source reads, mathematical arguments, and independent counterchecks. It contains no accepted new Lean proof, native build, type query, or axiom query. The original execution entry was manually retried at 14:30:57–14:31:02 UTC; it failed before process creation with HTTP 502. A redacted diagnostic and the original error string's byte count and SHA-256 are preserved separately; the original tool return remains in the conversation record. The completed native 57-target and 106-name results in `FirstJetNativeRelease.md` retain their original status. Historical R3/R4 remain UNKNOWN; the original full-main R5 remains UNEXECUTED.

The full 596-comment ledger through `7458895074` was checked for overlapping ownership. No complementary unclaimed implementation leaf was identified within the reviewed B10 handoffs. The original #8 claim and explicit B08/B10 boundaries still govern this finite solver. The broad-quadratic work in B01's new archive remains its registered AH40 scope and is marked UNCOMPILED by its owner. This review neither claims that work nor treats its candidate text as an accepted theorem.

All new documentation and records in this packet stay under `CriticalEmbedding/NewBatch10/`. Publication is a checkpoint in the continuing formalization. No fatal flaw in the paper has been established by these finite algebraic tests.
