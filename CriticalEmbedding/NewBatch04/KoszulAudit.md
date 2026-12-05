# Review of the polynomial Koszul calculation

The fixed manuscript is commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 1740–1784.
This note gives an independent mathematical check. The identities below
have no Lean verification receipt in this note. See the module-specific
build and axiom logs for the scope of formal results.

## Polynomial and Hilbert space coordinates

Fix m ≥ 1. Write α for a multi-index, k for its total degree, I for an
increasing set of distinct exterior indices and q for its size. The
ordinary coordinate monomial is z^α. Its norm for normalized sphere
measure is the positive number d(α) in the manuscript's formula,

$$
  d(\alpha)^2=\frac{(m-1)!\prod_i \alpha_i!}{(k+m-1)!}.
$$

On polynomials the coefficient-space map sends z^α to d(α)eα, where
eα is the unit vector in complex ℓ². The ratio d(α+eⱼ)/d(α) equals
wⱼ(α) = √((αⱼ+1)/(k+m)), so coordinate multiplication corresponds to
the actual weighted shift Sⱼ of HardyModel.lean. A coefficient c is sent
to c d(α)eα. The algebraic input uses a finitely supported exponent, and
the coefficient index is the function on Fin m underlying that exponent.
Pinned Mathlib supplies Finsupp.equivFunOnFinite and
MvPolynomial.basisMonomials for these coordinates. A Lean bridge must
check compatibility of adding a unit exponent and of the two degree sums. The exterior factor uses the same ordered blades,
with the increasing blades orthonormal; repeated exterior indices give zero.
Module.Basis.ExteriorAlgebra supplies the algebraic basis indexed by
finite subsets. Its Hilbert structure still needs to be specified. For
instance, transport the standard finite ℓ² inner product along that
basis and use orthogonal sums of Hardy coefficient spaces. The finite
products of MatrixBlocks.lean use the ordinary Pi topology and norm.
A bounded linear equivalence suffices there to transport compactness.
Transport of the stated Hilbert adjoint requires preserving the chosen
inner products as well.

On the unit basis, polynomial differentiation sends eα to zero for
αⱼ=0. For αⱼ>0 it sends eα to

$$
 \frac{\alpha_j d(\alpha-e_j)}{d(\alpha)} e_{\alpha-e_j}
     =\sqrt{\alpha_j(k+m-1)}\,e_{\alpha-e_j}.
$$

Consequently the transported polynomial derivative on degree k is
(k+m−1)Sⱼ*. This holds on constants as well, by the zero derivative and
the vanishing of Sⱼ* there. The formula for a nonzero predecessor only
uses a positive denominator. At k=0 and m=1 there is no predecessor.
With the orthonormal exterior basis and actual Hilbert adjoint, the
transported homotopy on bidegree (k,q) is (k+m−1)δ*. Consequently the
two terms of the algebraic anticommutator carry different factors: on
this bidegree the identity reads (k+m−1)δδ* + (k+m)δ*δ = (k+q)I,
since applying δ first raises k by one. The equality on each finite degree imposes no boundedness assumption
on the derivative or the polynomial homotopy on the full Hilbert space.

## Algebraic homotopy and the completion

Write εⱼ for exterior multiplication by the j-th coordinate vector and
ιⱼ for contraction by the j-th coordinate functional. The number operator
is Σⱼ εⱼιⱼ and acts by q on q-blades. With δ=Σⱼ zⱼιⱼ and s=Σⱼ ∂ⱼεⱼ,
the product rule and ιⱼεₗ+εₗιⱼ=δⱼₗ I yield

$$
  \delta^2=0,\qquad
  (\delta s+s\delta)(z^\alpha\otimes e_I)
       =(k+q)(z^\alpha\otimes e_I).
$$

At m=0 the polynomial and exterior coordinate lists are empty, and
δ and s are both the zero map. The only nonzero homogeneous part then
has k=q=0. This algebraic case does not enter the manuscript’s sphere
divisibility test, which assumes m≥1.

This proves exactness on each positive total-degree polynomial block.
On the coefficient model the bounded δ, its actual Hilbert adjoint, and
D=δ+δ* preserve total degree k+q. Every such block is finite-dimensional.
For a harmonic vector x, the orthogonal projection onto each block is
harmonic. There ‖Dx‖²=‖δx‖²+‖δ*x‖², so δx=δ*x=0. In positive total
degree the homotopy puts x in the range of δ, orthogonal to x by δ*x=0.
The orthogonal projections detect every vector because the joint monomial
and blade basis spans densely. Total degree zero consists of the constant
monomial in exterior degree zero and is fixed by the involution. The
Fredholm index then uses both closed range and the identification of
the odd harmonic subspace with the cokernel of the even-to-odd operator.
The polynomial identity alone supplies neither analytic identification.

## Independent check on each multi-degree

The differential preserves the finer index ν=α+1_I. In its ν-block,
I ranges over subsets of supp ν and α=ν−1_I. These are finite sets.
Take v with real coordinates vⱼ=√νⱼ on supp ν. For a valid q-layer and
j∈I the actual shift weight is

$$
  w_j(\nu-\mathbf1_I)
    =\frac{\sqrt{\nu_j}}{\sqrt{|\nu|-q+m}} .
$$

It follows, with the usual ordered-blade signs, that δ on that layer
is c_q ιᵥ with c_q=(|ν|−q+m)^(−1/2). For ν≠0 choose j in supp ν.
Exterior multiplication by eⱼ, divided by √νⱼ and by c_(q+1), is a
homotopy from the q-layer to the next layer whenever that next layer
exists. On the top layer take the zero map. The contraction relation
ιᵥεⱼ+εⱼιᵥ=√νⱼ I proves δh+hδ=I with this convention. At the bottom
the term from a predecessor layer is zero. At the top the creation term
vanishes identically. Thus the expression c_(q+1) is never evaluated
on a nonexistent layer. In particular m=1, ν=(1), q=1 has no next
layer; a formal substitution into its denominator would give zero.
At ν=0 there is exactly one basis vector, in even parity, and its
differential and adjoint both vanish.

This finer decomposition checks the signs, multiplicities, and zero
boundaries of the same manuscript differential. It is not a second
implementation. No selection of an unbounded homotopy across the
completed space is needed: the bounded block projections suffice.

### Uniform lower bound on positive multi-degrees

This is a mathematical cross-check on the coefficient model, without a Lean
implementation or a separate claim. Assume \(m\ge1\), let
\(n=\sum_j\nu_j>0\), and write \(E_\nu\) for the Euclidean coordinate span
of \(\operatorname{supp}\nu\). The \(q\)-layer identifies isometrically with
\(\Lambda^q E_\nu\) by its increasing orthonormal blades. Let
\(v_j=\sqrt{\nu_j}\) on that support and
\(c_q=(n-q+m)^{-1/2}\). For a vector \(x\) in a nonempty layer,
\(\delta x=c_q\iota_v x\). If there is a next layer then
\(\delta^*x=c_{q+1}\epsilon_v x\), and \(c_{q+1}\ge c_q\).
On the top layer \(\delta^*x=\epsilon_vx=0\), so the same inequality
for their norms holds there without evaluating \(c_{q+1}\). In particular,
the case \(m=1,n=q=1\) evaluates only \(c_q=1\).

In the Euclidean blade coordinates, \(\epsilon_v^*=\iota_v\) and
\(\iota_v\epsilon_v+\epsilon_v\iota_v=\|v\|^2\,1=n\,1\). Thus

$$
 \|\delta x\|^2+\|\delta^*x\|^2
 \ \ge\ c_q^2\big(\|\iota_vx\|^2+\|\epsilon_vx\|^2\big)
 \ =\ \frac{n}{n-q+m}\|x\|^2
 \ \ge\ \frac1{m+1}\|x\|^2 .
$$

The bound depends only on \(m\). Within each \(\nu\), different input
exterior degrees have orthogonal images under \(\delta\) and also under
\(\delta^*\). Different \(\nu\)-blocks have orthogonal images as well.
Summing the two norm squares and using \(\delta^2=0\) gives the same
squared lower bound for \(D=\delta+\delta^*\) on finite sums orthogonal to
the constant blade. Once the actual Hilbert coefficient decomposition and
bounded differential are in place, continuity extends the bound to that
closed orthogonal complement. The empty multi-degree \(\nu=0\) contributes
one even coefficient. The argument uses the coefficient Hilbert model and
does not supply the separate unitary to sphere-measure Hardy space.

## Ownership and downstream interface

The original SignedPencils window owns the Fredholm, sign-sector,
tensor-index and trace infrastructure. Its Issue 1 comment 7441337559
assigns the Hardy coordinates, compact commutators, word and continuous
symbol applications to B04. B03's comment 7441241780 retains its
one-sided compact-error and kernel/cokernel restriction bridges.
B03 also has local ExteriorScalar and ExteriorTrace sources for the
scalar exterior action and its alternating character; their publication
status and receipts are tracked by B03. The original sources
FredholmParametrix, FredholmSignSectors,
FredholmTensorIndex, TensorIndexTrace and AlgebraInvolutionTrace address
these general interfaces. A proof of the concrete polynomial homotopy
still has to be connected to the bounded Koszul operator of this review.
The full sphere-Hardy-space unitary, the character computation for the
actual operator composition and the application to the pencil remain
distinct obligations.

## Declarations inspected in K1 and K2

ExteriorNumber.lean defines creation by left exterior multiplication and
contraction by CliffordAlgebra.contractLeft applied to LinearMap.proj. Its
exteriorNumber_wedge proves the number increment for every vector and
every exterior element. The exteriorNumber_blade and
exteriorNumber_coordinateBlade statements give the degree scalar on the
actual exterior product. The latter includes an empty or repeated-index
word. The exteriorNumber_homogeneous statement uses membership in the
actual exterior power.

PolynomialKoszul.lean defines both endomorphisms on the algebraic tensor
product MvPolynomial (Fin m) ℂ ⊗[ℂ] ExteriorFiber m.
Its polynomialKoszulDelta_square statement concerns this whole space.
The sum of coordinate pairs is skew under swapping the two coordinates,
and 2 is invertible over ℂ. In polynomialKoszul_anticommutator_tmul,
the two diagonal contributions are polynomial Euler degree and the
exterior number operator, acting on the same two original factors. The
coordinateBlade specialization takes arbitrary coefficient c and exponent
α and gives the sum of the two degrees. Neither statement adds a
hypothesis of exactness or assumes a Hilbert adjoint. This inspection
records the mathematical signatures; the exact compiled revision is
identified by the separate Lean build and axiom receipts.
