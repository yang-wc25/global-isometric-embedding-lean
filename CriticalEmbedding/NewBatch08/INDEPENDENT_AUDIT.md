# Independent audit of the B08 overlap estimates

The pinned manuscript uses separation at equal width in lines 3129–3153 of
`critical-dimension-prescribed-metric.tex` (commit
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`). The target in lines 20–23
quantifies over the given positive metric before producing the embedding.
The original root `CriticalEmbedding.lean` imports the proposition definition
in `Foundations.Target`. The present subgraph contributes estimates used
inside a single step of the proposed construction.

## Geometric weights and finite products

For a common width $d>0$, the triangle inequality and
$(1+a)(1+b)=1+a+b+ab$ with $a,b\ge0$ give the comparison with
constant one. At each vertex of a finite graph the total exponent is its
retained localization exponent plus every incident edge exponent, counting
both endpoints of a loop. This follows by multiplying the individual edge
inequalities and regrouping the finite products. Empty edge sets, repeated
centers, zero reserve and zero-dimensional coordinate spaces are allowed.
No completeness, manifold structure or tree orientation enters this estimate.

The accumulation of exponents is necessary. Take width one, observer zero,
one center at two, and two leaves at zero on the real line. Each separation
weight is three, so their product is nine. A single power at every vertex
would give only three. The two endpoint charges at the central vertex give
nine. A second independent scale requires an explicit scale comparison
before using this equal-width estimate.

## Derivatives, localization, and signs

The Lipschitz weight is evaluated on the norm of a derivative already taken.
Differentiating the product of the weight with the field would introduce
derivatives of the norm at its center. For a derivative of total order $k$,
the two input tables must cover every order from zero through $k$. The
Leibniz coefficients sum to $2^k$. The spatial width and derivative scale
play separate roles. At positive spatial width the power in each input
denominator is strictly positive as a real factor. A zero derivative scale
still gives a meaningful zeroth-order estimate.

The native pairing evaluates the two true position derivatives at fixed
coordinate vectors $u,v$. This costs the factor $\|u\|\,\|v\|$ and
requires position regularity through $k+1$ on the open buffer. The symmetric
cross is the sum of both ordered pairings and has an additional factor two.
Pointwise constants bound both slots on a whole buffer only when the inputs
supply the corresponding uniform estimates. A finite sum preserves the
individual separation denominators. Obtaining a uniform sum as the number
of packet labels grows additionally requires bounds on their spatial
density or a summable family of prices.

`packetWeight_shell_sum_le` partitions a finite site set by its supplied
integer shell labels. A lower bound $2^j$ on the observer weight and a bound
$M2^{nj}$ on the mass in shell $j$ give the convergent ratio $2^{n-L}$ for
$n<L$. The resulting upper bound is independent of the largest occupied
shell. A choice of actual grids and a proof of their population estimates
are required to specialize this result to the paper's construction.
The double-sum argument runs this bound first around each first-family
center and then around the observer. Both decay exponents must exceed the
shell-count dimension. The resulting factor $4M_A M_B$ still carries the
two normalization masses on the estimated sum. One cannot drop those
masses when comparing the theorem with site amplitudes.

For an actual profile $f$, the affine placement $x\mapsto f((x-p)/d)$
has an $i$th derivative of norm $d^{-i}$ times the corresponding reference
jet norm. The finite seminorm price uses decay orders through the requested
power and derivatives through the requested grade. To estimate a velocity
produced by a position, the chosen position is $d\,f((x-p)/d)$ and the
reference grade rises to $k+1$. The prefactor cancels the derivative price
of passing from the position to its velocity. All these statements concern
actual centered fields on a normed coordinate model.

## Relation to the old neutral quartic coefficient

The quantity in lines 3117–3127 is the neutral projection of
$G(dY,dY)+2G(dX,dZ)$ for the selected site data. The linear and quadratic
returns determining $Y,Z$ contribute even when an ancestor label cancels.
An equal-width estimate only prices an interaction after its factors are
represented by localized envelopes. At the affine phase convention a real
quadratic chirp remains. Its derivatives cost polynomial powers of the
rescaled coordinate. At the full scalar convention, opposite labels
cancel the entire phase in the same coordinate chart before taking the
remaining derivatives. A surviving fast carrier contributes inverse
wavelengths to ordinary derivatives. The scalar
$x\mapsto\exp(ix/w)$ already has first derivative of modulus $1/w$.

The real native metric uses two ordinary real velocity fields. The real part
of a complex wave has a Hermitian neutral term and a doubled-phase term.
Keeping the Hermitian term alone changes the squared real velocity.
The W4c amendment (Issue 1, comment 7441042869) supplies that algebraic
conversion for finite Euclidean targets at lines 2971–2979. For complex
slot arrays $a,b$ and a unit carrier $u$, it gives

$$
\langle\operatorname{Re}(ua),\operatorname{Re}(ub)\rangle
=\tfrac12\operatorname{Re}\sum_i\overline{a_i}b_i+
  \tfrac12\operatorname{Re}\!\left(u^2\sum_i a_i b_i\right).
$$

At $u=i$, $a=b=1$, the real velocity is zero while the two contributions
are $+1/2$ and $-1/2$. For varying slots and carrier the equality throughout
the buffer gives equality of the iterated derivatives of the full expressions.
This use of equality requires no choice of a logarithm or phase branch.
Estimating the two derivatives separately still uses the relevant
differentiability and seminorm bounds.

Nonlinear chart changes also differentiate the full scalar as a composition
and hence involve the transition Hessian. The full quartic estimate still
requires the actual pure and mixed returns, compatible chart transport,
their uniform higher seminorm prices, neutral word selection, and the
global mean correction on the very same installed map.

The first missing upstream project interface used at manuscript lines
2520–2573 is the uniformly onto divided second form with its actual
rank-$n$ stress kernel, together with the signed ordinary windows on each
admitted smoothed comparison. The existing finite diagonal Hermite inverse
has explicit diagonal and nonresonance hypotheses. Its polynomial identity
alone gives neither a general unitary intertwiner nor the two-row inverse on
physical Schwartz space. These are explicit dependencies for a proof of
the full semiclassical estimates and the prescribed-metric target.

## Independent Lean consumers and axiom closure

The strict build of `Checks.lean` on the intake checkout ended with exit
zero. Its five examples evaluate the two-edge star and its sharp numerical
counterexample, the interaction of two arbitrary finite families of centered
Schwartz envelopes without any assumed derivative prices, the neutral
estimate for a unit carrier discontinuous at the point of evaluation, and the
scalar test with carrier $i$. The discontinuous example is valid because
the entire doubled term is subtracted on the whole buffer before taking
derivatives.

All 35 public theorems and all eight public definitions in this packet
were queried individually in a fresh compiler invocation. The transitive
axioms printed for these 43 declarations belong to
`propext`, `Classical.choice`, and `Quot.sound`. The final local receipt
is `Validation/attempts/20261205T161930.484530Z-Checks.log`, SHA-256
`42d563a13bba6fec14290c391478e68b76f05182960678afad110f5da3eb2dd1`.
The theorem count excludes the examples and definitions. The scope of this
receipt is the B08 declarations imported by the checks.

Issue 1 was checked again through comment 7441151464 (126 comments). The
other new windows registered independent nodes for low-rank quadratic
detection, bundle and tangent-plane constructions, Hardy operators,
sublevel estimates, and the physical cross-stage Gram series. The original
Correction owners retain construction of the actual packet operators,
phase-tag projection, coordinate transfer, and the global mean.
