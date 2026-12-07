# Same-comparison full and held stress rows: root review

This is a source and mathematical review inside the previously frozen TB09.PI1/PI2/PI3 scope. It changes no declaration, imports, public name, claim or frozen header. The two archived PI2 bodies and two PI3 bodies remain IMPLEMENTED_UNCOMPILED. All references below use Lean commit 7a231f9aeedc0f429717d3acd31ebbbddb7d1866 and paper commit 60a95780c6dbbfca98a43b67b6837965cf17ff1d. Python syntax checks elsewhere in this packet are not Lean verification.

## The exact missing implication

At a fixed point of the same current comparison Fbar, let S be its symmetric stress fiber, N its actual Euclidean normal fiber, T:S->N its true second form, I=range T, D:N->R^q the readings against the very same ordered columns U, and H=D T. T maps ker H onto I intersect ker D and has kernel ker T there: membership follows by D(TQ)=0; any eta in the intersection has a T-preimage Q and that preimage lies in ker H; the kernel statement is immediate. The quotient of ker H by the included ker T is therefore isomorphic to I intersect ker D.

Consequently ker H=ker T iff D is injective on I. If T is onto and U is normal, this is equivalent to the span of U being N; for arbitrary ambient columns use their orthogonal normal projections. Spanning all N is not necessary when I is proper. In finite dimension the quotient has dimension rank T-rank H. The local J in the existing PI3 body is the dual of D restricted to I, expressed in coefficient coordinates. Its injection follows there from actual native entry injection and the two chart slots. This proves rank H=q by finite-dimensional duality, but the frozen exported theorem states only q<=rank T. This review does not silently strengthen that public signature.

For critical ambient p=n(n+1)/2, an immersion has normal dimension r=n(n-1)/2. If T is onto and the held q=(n-1)(n-2)/2 rows have rank q, ker T has dimension n, ker H has dimension 2n-1, and the missing quotient has dimension h=n-1. These conclusions concern a fixed physical comparison, not an unrelated marked or installed operator.

Let ell be the actual covector of the prescribed forcing after its two specified physical chart slots. Even when ell vanishes on ker T, it need not vanish on ker H. In coordinates in which the actual full row is (H,C), assume its kernel is ker T and C0=C restricted to ker H is onto a complementary fiber E. There is a unique beta in E* with ell|ker H=beta C0. For a right inverse Rfull of that same full row, beta(e)=ell(Rfull(0,e)): subtracting Rfull(0,Cw) from w in ker H leaves a vector in ker T. This also proves independence of the chosen lift. Its norm is bounded by norm(ell)*norm(Rfull)*norm(inclusion_remaining) for the specified operator norms. The original forcing is held-compatible iff beta=0. Replacing it by ell-beta C changes the forcing unless the complementary normal strain is supplied as well.

## A genuine local immersion rules out dropping the full-count premise

For each n>=3 put r=n(n-1)/2, q=r-(n-1), and choose r linearly independent real symmetric n-by-n matrices A_a. Such a family exists because r<=dim Sym^2(R^n). On M=R^n use the smooth graph
F(x)=(x,g(x)), with g_a(x)=x^t A_a x/2,
taking values in R^(n+r)=R^(n(n+1)/2). Its first n derivative coordinates are the identity, so it is an immersion everywhere. This is a local interface example; M is not closed and no prescribed global metric from Theorem 1 is being asserted.

Write B=Dg(x), G=I_r+B B^t, and a(v,w)=(v^t A_a w)_a. The actual normal space is the graph of -B^t. G is positive definite and its inverse is smooth. Orthogonal projection of a vertical vector gives
P_N(0,z)=(-B^t G^(-1)z,G^(-1)z).
Hence the actual normal columns U_i=P_N(0,e_i) are smooth and
II_x(v,w)=(-B^t G^(-1)a(v,w),G^(-1)a(v,w)).
With e=id, c=0 and s=mu=1, the actual native position is F, and both physical chart slots are the identity. Its normalized shape readings are exactly
W_i(v,w)=<U_i,II_x(v,w)>=e_i^t G^(-1)a(v,w).

The r forms W_i remain linearly independent, because G^(-1) is invertible and the A_a are independent. Their first q forms are therefore independent as well. Since bilinearEntries faithfully records a bilinear form on the standard basis, both corresponding ordered-entry maps are injective. Each W_i is symmetric and smooth; the projected columns are actual normal fields at every point. The map T is onto the normal fiber because the forms A_a give a surjection S->R^r and z->P_N(0,z) is an isomorphism onto N.

Take W=W_(q+1). It vanishes on ker II at every point, but is nowhere in the span of the first q forms. On any open coordinate ball the local hypotheses of the PI2 consumer other than its full-count premise are satisfied by the held q-tuple. The full r-tuple satisfies the count and can represent this W. Thus the example does not contradict the frozen PI2 statement.

For n=3 choose A_i with the single diagonal entry (i,i)=1. Then r=3, q=1,
F(x)=(x_1,x_2,x_3,x_1^2/2,x_2^2/2,x_3^2/2),
U_i=(-x_i e_i,e_i)/(1+x_i^2), and W_i(v,w)=v_i w_i/(1+x_i^2).
The genuine stress Q=e_2 symmetric-product e_2 has W_1(Q)=0 but W_2(Q)=1/(1+x_2^2)>0. Any smooth held displacement c(x)U_1(x) has mixed strain zero in the (e_2,e_2) direction: d_2 U_1=0 and U_1 is orthogonal to dF(e_2), including the derivative-of-c term. It cannot yield -W_2 there. This demonstrates failure of the hypothetical weakened interface at the actual strain output, without relying on a generalized inverse formula. It is neither a closed-manifold counterexample nor an irreparable flaw in the paper.

## Exact reusable statements and their scope

Stress/KernelSurjectivity.lean supplies surjective_prod_iff_held_kernel and the literal ambientCompression_restrict for the same row fields. Foundations/Phase1/NestedKernel.lean identifies nested and joint kernels on identical source vectors and preserves any supplied continuous bilinear metric by restriction.

NewBatch05/HeldRowPrefixes.lean supplies the actual ordered prefixes and next named rows. HeldPrefixStableSplitting.lean constructs u_j in K_j with next-row value 1 and the decomposition v=(v-next(v)u_j)+next(v)u_j. Starting from ell|K_(q+h)=0, backward iteration shows ell|K_q=0 iff all h values ell(u_j) vanish. The residual-coordinate matrix of the u_j is triangular with diagonal 1; later coordinates need not vanish. Individual ell(u_j) need not equal beta(e_j), and no norm-one or mutually orthogonal axes are asserted. To read beta coordinates use Rfull(0,e_j) or solve that triangular system.

The displayed total-space stable-splitting theorem is Continuous. Smoothness of actual lifted sections requires the smooth onto row family, the supplied metric, RieszRowSplitting.contMDiff_rieszRowLift and the smooth kernel inclusion/recoordination. The remaining Euclidean bundle E in the manuscript need not admit a global ordered frame. Local beta covectors glue by their uniqueness under the real transition maps; beta=0 is intrinsic. Pointwise rank alone supplies neither smoothness data nor uniform derivative prices.

The current full-tuple PI2 consumer retains full count q=p-n, actual immersion and normals, same-window entry injection, symmetry/C1 of the forcing, differentiability of each column, C1 of its normalized rows, an open legal chart window, and the nonzero scale. When those exact hypotheses are furnished for the full tuple, it can consume annihilation of ker II directly. The partial tuple requires the extra beta tests or a direct genuine image witness. No current global installation or actual signed mean producer has been constructed by this review.

## The actual signed mean and the alternative finite-sum route

For the same signed residual ell_a=reading(H0(t_a)-Y_a), the h tests are
reading(H0(t_a))(Q_j)=reading(Y_a)(Q_j),
where H Q_j=0 and C Q_j=e_j. Here Y_0 is the prescribed target and later Y_a is the signed sum in the original mean recursion. Equality only on ker T leaves these tests open. A metric projection identity on ker H would imply them only after the same physical metric, covector identification and current row family have been supplied. The earlier global-mean audit found the Q03.02-.04 producers remained contracts; the six-file bounded follow-up supplies no new such theorem.

FrameNormalStrain.finite_normal_strain_eqOn gives an existing sufficient image witness for a finite held displacement N=sum c_i U_i. Its direct signature requires each c_i and U_i differentiable on O, true normality on O, O open, and F of class C2. Differentiability of N alone does not fill its coefficient premise. If total N is independently differentiable and normal, one may instead call normalMixedTensor_eqOn_projectedHessian and expand the Hessian pairing linearly.

In either route the actual forcing must equal the negative normalized mixed strain of that same displacement. Then W=2 sum c_i normalizedNormalShapeRow_i. Reading the rescaled chart slots L=s^(-1)D gives factor 2/(s mu) against the physical held rows; the unrescaled D slots give 2s/mu. The scales and both slots cannot be interchanged. InImageCoefficients.twice_map_halfFrameCoefficient and halfFrameCoefficient_unique both take a genuine image witness; an entry floor or full-kernel compatibility alone does not manufacture one.

The original paper uses the full current comparison shape at 2519-2527 and its complete normal correction at 2578-2595. Its marked compression at 1481-1494 and installed baseline at 2314-2318 are not automatically the moving row family at 2444-2452. The precise remaining work belongs to the existing installation and correction owners; no extra axiom, weakened theorem or new claim is introduced.

The independent graph review also checked the exact coefficient specified by PI2.C. The existing contDiffOn_inImageNormalCoefficient in InImageNormalStrain.lean (Git 271f2e18c8e814031977974148f304e672980786) assumes C1 rows, C1 forcing and entry injection, but no image condition. It makes that very coefficient C1 in this example, so the output-direction contradiction applies directly to the unchanged coefficient expression, not only to separately chosen smooth coefficients. The symmetric-square reading identity is obtained on pure symmetric products and extends by their spanning property; faithful bilinear entries require no extra Frobenius normalization.
