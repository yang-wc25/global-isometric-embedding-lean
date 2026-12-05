# Independent check of the physical Gram series

The source is Theorem 1 in the prescribed-metric paper at
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`.
The B09 claim is Issue 1, comment 7440966497, on target baseline
`a862fc21c96dc7041e485a5c4f620df6d0a19391`.

## The tensor measured in lines 3678–3686

Fix a material point and two tangent vectors $v,w$. For an actual
increment $U_i$ set $D_i=dU_i$ at that point. The ordered pair
$B(D_i,D_j)(v,w)=\langle D_i v,D_j w\rangle$ generally changes
under $i\leftrightarrow j$. Its transpose is the other ordered pair.
Summing over the whole square gives the symmetric Gram tensor of the
same sum of increments. Both terms involving the initial derivative
must be retained as well.

For example, on the plane let $U_0(x,y)=x$ and $U_1(x,y)=y$.
At $v=(1,0), w=(0,1)$, the two ordered cross terms have values
1 and 0. Both diagonal terms vanish, whereas the Gram of
$d(U_0+U_1)$ has value 1. The two coordinate tests in
`IndependentChecks.lean` check this directly against the new operator.

The product estimate has to control absolute sums before replacing a
rectangular truncation by a product-index sum. If
$\sum_i\|D_i\|<\infty$, the nonnegative majorant on the ordered product is
$\|B\|\|D_i\|\|D_j\|$, with total at most
$\|B\|(\sum_i\|D_i\|)^2$. For derivatives on a fixed chart and compact set
the corresponding majorant contains every split of the derivative order
between the two factors. Finite early increments contribute their actual
higher derivatives on the compact set.

In the chart proof, the block cover meets each operation exactly once and
the derivative grade tends to infinity. The quota bound first supplies
$\sum_j t_j<\infty$. For each fixed order, the finitely many early
increments and the smooth reference have bounded derivatives on the
closure of a smaller chart buffer. The same open buffer works for every
order. The reference can thus be inserted as entry zero without changing
summability. The ordered row $(0,j+1)$ and column $(j+1,0)$ recover the
two mixed sums with the reference, including the first actual increment.
The unrestricted product of the increment indices retains the whole
quadratic family. The physical formula is pointwise on two actual tangent
vectors. Its left side is the induced metric of the map
$x\mapsto F(x)+\sum_j U_j(x)$. The formula applies to the given history
without making a new selection of maps.

## Conditions still needed to obtain the prescribed embedding

In lines 3353–3376 the input from the finite solver includes one
global displacement that satisfies both the velocity and complete
symmetric-tensor estimates, uniformly on the designated class. At
lines 3520–3528 polarization at the actual map gives the extra term
$-2G(d(W-SW),dV)$. This identity requires the same displacement
in the smoothed and unsmoothed formulas. Controlling a series of
already-given increments does not produce the solver's displacement.

The finite correction in lines 3103–3193 uses formal weights one and
two for old and fine primaries. A surviving old label and two cancelled
fine leaves would have total weight at least five, outside the quartic
expansion. The same-site Hermitian product is a neutral contribution
while its doubled-frequency partner remains a pure return. The powers
of $h$ used at 3195–3249 require a bound on the number of
loss-bearing inverses independent of the late derivative grade. Merely
bounding each step for a single smooth input would allow a different
threshold at every step and would not establish the uniform estimate
used at 3353–3376. The finite-tree observations and the Gram identities
verified here leave that analytic construction open in Lean.

For lines 3591–3659 the higher constants of a fixed smooth block
start may enter the number of repetitions. For each $i\ge1$,
$(u_j/v_\ell)^i\le u_j/v_\ell$ along that block, so the sum in
lines 3598–3601 is bounded by
$C_r u_j\sum_\ell h_\ell^{2/5-3A}$, with positive exponent.
This estimate controls the attained higher derivatives. The uniform
constant of the finite solver and the next entry threshold, in
contrast, are priced on the standardized class before the next
endpoint is known. No contradiction with this order of choices was
found in the displayed block argument. B09 consumes summability.

At lines 3664–3676 the induced metric tends to the prescribed metric
when the residual of that same physical sequence tends to zero.
For example, take a unit circle embedded by its usual parametrization,
take every increment to be zero, and prescribe $4\,d\theta^2$.
All physical increments and all Gram tails vanish. The original residual
is identically $3\,d\theta^2$. Thus a bound on the *difference* of
the prescribed residuals at a finite stage and the limit needs a
separate bound on the original residual itself to yield exactness.
At lines 3688–3715 the fixed reference height and its two reserves
supply global injectivity. There is a direct test for this distinction.
On two copies of the unit circle, the maps
$F_j(\theta,\pm)=(\cos\theta,\sin\theta,\pm2^{-j})$
are smooth embeddings, induce the exact same circle metric on each
component and converge in every derivative order. The limit identifies
the two circles. Its shrinking component separation violates the fixed
height reserve. Even on a single circle, the embedded torus curves
$((1+t\cos\theta)\cos2\theta,(1+t\cos\theta)\sin2\theta,t\sin\theta)$
for $0<t<1$ converge smoothly as $t\to0$ to the double cover of
the circle, with limiting metric $4\,d\theta^2$. Each curve is
injective because its cylindrical radius and height recover
$(\cos\theta,\sin\theta)$. Taking the product with the standard embedded
$(n-1)$-torus gives the same two examples in dimension $n$, using
$2n+1$ Euclidean coordinates. For every $n\ge4$ the critical target
contains that space isometrically by padding with zeros. These examples test weaker endpoint
arguments. The manuscript requires the quantitative separation that
they lose.

The public file `CriticalEmbedding.lean` imports
`CriticalEmbedding.Foundations.Target`. The definition
`PrescribedMetricTarget.{u}` quantifies the threshold before the
dimension, compact Hausdorff boundaryless manifold and given smooth
positive metric. It requires one $F$ in exactly $n(n+1)/2$ coordinates
for smoothness, embedding, injective differential and the metric
identity. The definition carries no proof of this proposition.

## First packet verification

An independent Lean 4.35.0 process elaborated the complete
`IndependentChecks.lean` file against the ten source modules of the first
packet, with the public witnesses and the concrete coordinate tests in scope.
From the target checkout the command was

```sh
LEAN_PATH="$PWD/.lake/build/lib/lean" lean -j 1 -DwarningAsError=true \
  --root="$PWD" CriticalEmbedding/NewBatch09/IndependentChecks.lean
```

The process exited 0 in 6.38 seconds. All 58 requested axiom reports
were present. The union was exactly `propext`, `Classical.choice` and
`Quot.sound`. `withReference` required no axioms. The independent source
SHA-256 was `c44c42c2dbdd591bbd6b776b016b6353c21099641ea11d7826bb7bfc5202db8f`
and the combined compiler output SHA-256 was
`ff5eb875b1307e8a4bf2e30dc42c3e2c560babd930241b52a730a4d671389214`.
Earlier, a separate standalone consumer of `BilinearSeries` exited 1
when a partial local `Mathlib` directory shadowed the dependency object
for `Mathlib.Analysis.Normed.Operator.Bilinear`. Testing the complete
package first succeeded. The final command used the consolidated local
object tree and consumed the rebuilt modules directly.

The complete chart theorem controls the tensor-valued series in operator
norm at every derivative order on an open buffer around each chart
center. This includes all ordered pairs and both mixed families with the
reference. At a physical stage with `k` increments, index zero carries
that reference and the augmented square runs over `range (k+1)` in both
slots. `actualSeries_inducedMetric_expansion` evaluates the induced metric
on two actual tangent vectors of the same physical sum. The signed
symmetric version takes the average of the two orderings; the independent
coordinate example gives exactly one half.

The first packet exports local uniform convergence. Extracting a single
global finite-atlas norm estimate requires choosing finitely many of these
buffers on the compact source. `PhysicalGramBuffer` in this packet also
leaves the inclusion in the target of the chart implicit. To use every
point of a returned window as a point of the physical chart, intersect it
with the open chart target, or use the internal choice that already lay
in that target. Both slots of the given metric must be pulled back by the
actual differential of the inverse chart. No estimate of convergence alone
supplies an upper bound tending to zero for that physical residual.
