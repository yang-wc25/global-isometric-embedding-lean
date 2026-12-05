# Angular sublevels on a finite family of boxes

The source is TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab` at paper commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`. The one-dimensional estimate is at line 1963. Lines 2416–2425 specify its parameter product. Lines 2559–2572 and 2866–2880 state how Correction uses it. The positive-order estimate, including its dependence on the derivative floor, follows below. These checks identify no counterexample to line 1963 under its small-box hypotheses.

## Ownership and scope

At target tree `a862fc21c96dc7041e485a5c4f620df6d0a19391`, the SignedPencils blueprint assigns the directional test and its sublevel consequence to P05.02.b–d after the P04.03 opening. Installation's I04b consumes these estimates on continued physical charts. Correction uses the full angular host in its mixed determinant. Existing `bounded_metric_sublevel_of_lower` controls metric unit balls. Existing `UniformMargins.finiteWindowReserve` already extracts a quantitative buffer from compact guards and finitely many strictly positive continuous readings. The new directional application instantiates that result at actual derivatives. The interpolation, packing and box estimates are auxiliary inputs to the original owners. Election of a pencil, installation of a map and selection of two random labels require further proofs.

## A section of positive length

Let $I$ be a bounded interval, $E$ a subset of $I$, and $L$ its one-dimensional Lebesgue outer measure. Suppose $L>0$ and $a≥1$. Put $δ=L/(2a+2)$. Choose a point, then repeatedly choose another point of $E$ at distance at least $δ$ from the previous ones. If the construction stops after $k≤a$ choices, their open intervals of radius $δ$ cover $E$. Monotonicity and finite subadditivity give $L≤2kδ≤aL/(a+1)<L$. The resulting $a+1$ distinct points in increasing order have consecutive gaps at least $δ$. The proof also works with any finite positive $L$ bounded above by the section's outer measure. Integration of the resulting sectional bounds requires no measurable choice of nodes as the transverse coordinate varies.

Length here means measure. On $[-2,2]$, the function $f(x)=x²-1$ has $f''=2$, while every positive sublevel contains both $-1$ and $1$. Its diameter is at least $2$ however small the threshold becomes. Its measure tends to zero.

## Interpolation on the whole interval

Assume $f$ is $C^a$ on a neighborhood of $I$, the absolute value of its order-$a$ derivative is at least $c>0$ throughout $I$, and $|f(x_i)|≤t$. The degree-at-most-$a$ interpolation polynomial $P$ at the selected nodes has degree-$a$ coefficient

$$
d = ∑_{i=0}^{a} f(x_i) / ∏_{j≠i}(x_i-x_j).
$$

Apply Rolle successively to $f-P$ between consecutive zeros. For $a≥1$ this gives a point $ξ$ between the extreme nodes with $f^{(a)}(ξ)=a!d$. The denominator in summand $i$ has magnitude at least $δ^a i!(a-i)!$. Thus $c≤|a!d|≤2^a t δ^{-a}$ and

$$
L ≤ 4(a+1)(t/c)^{1/a}.
$$

Using only pairwise separation gives the coarser coefficient $a!(a+1)$ in place of $2^a$. Either gives the same exponent. Order one is the ordinary mean value theorem with a single gap. In order zero, $|f|≥c$ makes the closed sublevel empty for $t<c$. At $t=c$, the constant function equal to $c$ fills the box. For positive order and $t=0$, positive section measure would give $a+1$ zeros, contradicting the derivative floor.

The exponent is sharp for this general scalar estimate. For $f(x)=x^a$ on $[-1,1]$ the derivative equals $a!$ and the sublevel has length exactly $2t^{1/a}$ for $0<t≤1$.

A floor just at the nodes or on the sublevel set cannot replace the interval hypothesis. On $[0,2π]$ take $f_N(x)=sin(Nx)/N$ for positive integers $N$ and $t_N=1/(2N)$. The sublevel has length $2π/3$, and $|f_N'|≥√3/2$ everywhere on it. A bound $C t_N$ with $C$ depending only on that floor and the interval would fail as $N$ grows. The witness box in the paper supplies the floor between nodes.

## Integrating and combining directions

At each marked point and for each normalized quadratic, nonvanishing of its analytic germ on the ambient angular host gives a first nonzero Taylor term. Polarization supplies a direction in which the repeated angular derivative of that order is nonzero. Order zero is allowed. Joint continuity makes the same direction, order and a strict floor valid on a neighborhood in the product of the mark patch, angular guard and unit quadratic sphere. Compactness selects finitely many such boxes. Fixed data and a fixed quadratic use the boxes whose parameter neighborhoods contain them. Directions may differ among boxes. For instance the derivative of the coordinate function $y$ in the $x$-direction vanishes identically, even though $y$ has nonzero first derivative in the $y$-direction.

In the auxiliary interface, an index comprises a derivative order and a direction. The host may depend on this index. The open window attached to it is the set of host points with absolute reading strictly greater than the common positive threshold. The finite menu covers each point by at least one window. On an empty compact guard one may take the empty menu and any positive threshold. A nonempty family need not have a globally successful direction.

Take local linear angular coordinates with the witness direction as the section coordinate. A rectangular box, or a convex box cut by lines in that direction, has interval sections. A continuous chart function on a Borel box has Borel sublevel sets. Fubini bounds their volume by the uniform sectional estimate times the transverse measure. A bounded coordinate Jacobian or sampling density contributes its upper bound. With $A=max(1,max_i a_i)$, the positive orders satisfy $t^{1/a_i}≤t^{1/A}$ for $0<t≤1$. Take $t$ strictly below the order-zero floors as well. Sum over the finite cover. Overlaps only increase this upper bound, and the empty union has zero volume. Constants may depend on the attained source.

For the mixed-order assembly, let $T>0$ be a common upper threshold for positive-order estimates. Select $ε=min(1,c,T)$, where $c>0$ is a lower bound for the zero-order readings on their respective windows. If $0<t<ε$, every point of the sublevel lies in a positive-order window, because any zero-order window excludes it. Sum only the positive-order coefficients. With an empty positive-order menu this sum is zero and the sublevel has outer measure zero. Taking $A=max(1,max_i a_i)$ gives a positive denominator in that case too. The general assembly accepts outer measures; the real-interval specialization derives the positive-order estimates directly from the actual derivatives of one function.

## Positive radial normalization and physical data

Write the normalized angular function as $ρf$, with $ρ$ positive and smooth. For a homogeneous quadratic and a radial rescaling by $r$, the multiplier is $ρ=r²$. If every derivative of $f$ of order below $a$ vanishes at the ray's origin, Leibniz's rule gives the same vanishings for $ρf$, and $(ρf)^{(a)}(0)=ρ(0) f^{(a)}(0)$. The first nonzero order is preserved. An arbitrarily chosen later derivative can disappear. On $[0,1]$, $f(x)=e^x$ has $f'≥1$, but $ρ(x)=e^{-x}$ gives $ρf=1$ with derivative zero.

On a compact guard $K$, positivity and continuity give $m>0$ with $ρ≥m$. Then the normalized $t$-sublevel on $K$ lies in the original $(t/m)$-sublevel. An original bound $Cu^s$ for $0<u≤T$ becomes $C m^{-s} t^s$ for $0<t≤mT$. The same floor works over a compact family if the multiplier is jointly continuous and positive there. The family of constant multipliers $ρ_p=p$ for $0<p≤1$ illustrates why pointwise positivity alone does not supply a common floor over an arbitrary parameter set. One can alternatively apply the finite derivative cover to the normalized germs.

The physical normalized two-jet and its first material derivative stay fixed during angular differentiation. In the Lean application, joint continuity is a hypothesis on the actual finitely many angular `iteratedDeriv` readings on their pivot hosts. Establishing their continuity and placing the elected physical map within the attained parameter neighborhood belong to the geometric producers at TeX 1965 and 2416–2425. No high material jet estimate follows from the angular calculation. For the mixed determinant one freezes the first label $u$ and applies the estimate to the Hessian quadratic of the second label $u'$. The uniform lower norm for these Hessians comes separately at 2866–2871. At an ordinary corank-two point, choose a direction mapping under the Schur differential to the identity matrix. The coefficient of the squared line parameter in the determinant then equals the nonzero complementary minor. Twice this coefficient is the diagonal Hessian evaluation. On the compact guards a complementary-minor floor and a bound for the right inverse of the Schur differential control the Hessian norm from below. The normalized Hessian quadratic can therefore be tested with the same cover as every other unit quadratic. The two-radius polynomial estimate and the joint probability bound at 2882–2893 require additional arguments.

## Uniformity in the physical parameter

For a finite menu of parameter windows $V_i$ and angular windows $W_i$, require their products to cover $P₀×K$. Choose $C$ as the sum of coefficients over every positive-order index and $A$ as the maximum of one and every selected order. Both choices precede evaluation at any $p$. The inactive windows at that $p$ contribute empty sublevels and the active zero-order windows exclude all points below their value floor. Compactness of $P₀×K$ supplies the finite menu from local product neighborhoods by covering with their interiors. When a positive final coefficient is required for an empty or zero-order-only menu, $max(1,C)$ works.

Individual estimates do not suffice to exchange these quantifiers. On $P₀=(0,1]$, $K=[0,1]$, let $f(p,x)=px$. For each fixed $p$, the sublevel has length at most $t/p$. At $t=p/2$ its length is exactly $1/2$. For any fixed $C>0$ and any $α>0$, on a sequence $p$ tending to zero the quantity $C(p/2)^α$ tends to zero. This family on a noncompact parameter set violates every such common bound, even with a fixed positive threshold cutoff. It does not satisfy the compact-product hypotheses of the estimate.

For $f(p,x)=x²-p$ the two roots merge at $p=0$ inside the compact parameter guard $[0,1]$. A first-derivative floor at both roots cannot hold uniformly. The second derivative is exactly two for every parameter. The general theorem yields common constants for the whole guarded family and the direct order-two bound gives exponent $1/2$ for all real $p$.
