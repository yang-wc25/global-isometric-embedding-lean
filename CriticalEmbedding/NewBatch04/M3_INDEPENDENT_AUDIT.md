# Independent audit of coordinate rotations and sphere monomial orthogonality

Both producers passed strict compilation. The combined native axiom output
contains exactly the six public names from each source, in the order of
the queries in M3Axioms.lean and M3AxiomTargets.json. All twelve closures
contain precisely `propext`, `Classical.choice` and `Quot.sound`. The reviewer
recomputed all current source and raw-log hashes, checked each source
against both input hashes in its receipt, and read all three zero exit codes.

| Receipt | Source SHA-256 | Raw log SHA-256 |
|---|---|---|
| m3a-rotations-01 | `d9c3eaf8d93f76bc2a2605d6e61eafe3088af2b77de18def02707a8ece96c6eb` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| m3b-orthogonal-02 | `650351b65f00352094a731b2db9645fa70dfd88c753cd1aaa58e4fa4e85e0269` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| m3-axioms-02 | `bf7da4ff2939236811570ef6f65a6e440b31d61aacf20ff197223c098bcdf93e` | `10ae28ea0122997346fa25e368ed26518774000eae10291e9dff857e3a8440d7` |

The fixed manuscript is
\(\texttt{60a95780c6dbbfca98a43b67b6837965cf17ff1d}\), lines 1675–1689.

## Ambient and angular actions

SphereRotations.lean defines \(T_t\) on actual complex Euclidean space by
\((T_t x)_i=t_i x_i\), with \(t_i\in\mathrm{Circle}\). Each coordinate map
is a real-linear isometry, and its finite \(\ell^2\) product is a real-linear
isometry equivalence. The restricted homeomorphism \(R_t\) has
\((R_tu).{\rm val}=T_t(u.{\rm val})\) because \(T_t\) preserves the norm.
The source works with the same pushed-forward ambient Haar measure \(\mu\)
and surface probability \(\sigma\) constructed in M2.

1. Haar uniqueness represents \(\mu\) as \(c\) times canonical Euclidean
   volume. The real-linear isometry preserves that volume. Scaling the two
   measures by the same \(c\) preserves the equality. This argument does
   not require a value for \(c\).
2. For \(C(A)=(0,1)\cdot\{u.{\rm val}:u\in A\}\), the proved set equality
   is \(T_t^{-1}(C(A))=C(R_t^{-1}(A))\). From \(T_t x=r u\) with \(u\in A\),
   take \(R_t^{-1}u\) and apply injectivity of \(T_t\) to see
   \(x=r(R_t^{-1}u).{\rm val}\). In the other direction, apply real
   linearity to \(T_t(r v)=r T_t v\). Thus the preimage uses the inverse
   angular direction even though the operator on coordinates is \(T_t\).
3. For measurable \(A\), the genuine homeomorphism also has measurable
   preimage. Apply \(\texttt{Measure.toSphere_apply'}\) to both sets.
   The pinned \(\texttt{MeasurePreserving.measure_preimage_emb}\) applies
   to any ambient set once the transformation is a measurable embedding,
   so the cone step adds no measurable-cone premise. Multiplying by the
   inverse of the original total surface mass proves preservation of
   \(\sigma\) itself.

This module states invariance under every independent phase tuple, the
subgroup used by the orthogonality proof. Its public quantifier does
not range over all real orthogonal transformations. The ambient rotation
and its measure-preserving assertion also make sense at \(m=0\). The
surface-probability assertion requires \(m>0\), consistently with M2.

## Mixed moments and diagonal normalization

SphereMonomialOrthogonality.lean defines the scalar function
\(\phi_a(x)=\prod_i x_i^{a_i}\). Its restriction to the sphere is continuous.
The cross integrand \(g(u)=\phi_b(u)\overline{\phi_a(u)}\) is continuous on
the compact finite-dimensional sphere. Its compact support and the finite M2
probability measure give genuine Bochner integrability before any vanishing
claim. A zero Bochner integral on its own would not establish integrability.

For \(a\ne b\), choose \(j\) with \(a_j\ne b_j\). Let \(k=a_j\),
\(\ell=b_j\), \(n=\max(k,\ell)+1\), and \(\zeta=\exp(2\pi i/n)\). Then
\(n\ne0,\ k<n,\ \ell<n\). Pinned \(\texttt{Complex.isPrimitiveRoot_exp}\)
and \(\texttt{IsPrimitiveRoot.norm'_eq_one}\) put \(\zeta\) on the actual
unit circle. \(\texttt{IsPrimitiveRoot.pow_inj}\) gives
\(\zeta^k\ne\zeta^\ell\). This includes the case where one exponent vanishes.
Turning only coordinate \(j\) multiplies \(g\) by

$$c=\zeta^\ell\overline{\zeta^k}=\zeta^\ell/\zeta^k\ne1.$$

The denominator is nonzero since \(\|\zeta^k\|=1\). Invariance gives
\(I=cI\) for \(I=\int g\,d\sigma\); cancellation of \(1-c\) in
\(\mathbb C\) gives \(I=0\). When \(a=b\), the product with the conjugate
equals the real squared magnitude embedded in \(\mathbb C\). M2 gives
its integral \(d_a^2\). Consequently the verified Gram output orders
its factors as \(\phi_b\overline{\phi_a}\), as required by
\(\texttt{ContinuousMap.inner_toLp}\) for inner product inputs \(a,b\).
Constant monomials yield one and, in the disk, all diagonal entries are one.
The probability, cross integrability, orthogonality and Gram conclusions
all explicitly require \(m>0\).

The Gram equality concerns monomials and their actual complex integrals.
A polynomial-to-\(L^2\) linear map, the extension to a unitary on its
closed range, and identification of bounded coordinate multiplication
are downstream steps.
