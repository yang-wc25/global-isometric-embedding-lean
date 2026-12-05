# Independent audit of the guarded amplitude

The argument at lines 3049–3075 of the pinned TeX needs a smooth choice
of the *nonnegative* square root of the intensity that will multiply each
sampled primary. Such an intensity may vanish with the outer guard. The
paper chooses a nonnegative guard $\zeta$ equal to one on a neighborhood
of the closed support of the inner mask. All finite inner corrections
contain the square of that mask.

## Smoothness at zeros

Write $t=\zeta^2Q+e$. On the closed support of $e$, strict positivity of
the actual $t$ permits smooth composition with the ordinary square root.
At a point outside that support there is a neighborhood on which $e=0$.
There the canonical amplitude equals $\zeta\sqrt Q$ wherever $\zeta\ge0$.
The positive baseline $Q$ gives a smooth expression on this neighborhood
even if $\zeta$ vanishes at the point. For a statement on a subset $S$,
each neighborhood identity and regularity requirement need only hold
relative to $S$.

The plateau permits the pointwise factorization
$t=\zeta^2(Q+e)$. If $e\ne0$, then $\zeta=1$. If $e=0$, the
factorization follows directly. Thus a uniform positive floor on $Q+e$
allows a single formula $\sqrt t=\zeta\sqrt{Q+e}$ for estimating
derivatives across both regions. For the pointwise identity alone the
positive-part convention of Lean's real square root extends the formula
to negative $Q+e$. Square recovery and the application as a *real*
amplitude require nonnegativity of the intensity, which the actual branch
floors supply.

Two examples distinguish the hypotheses. With $Q=1$, $e=0$ and the
nonnegative smooth guard $\zeta(x)=x^2$, the amplitude is $x^2$ and
the intensity vanishes at zero. The regularity assertion can therefore
apply without a positive floor on the entire intensity. With the signed
guard $\zeta(x)=x$ the same expression becomes $|x|$, whose right and
left derivatives at zero are $1$ and $-1$. Finally, one must use the
closed support or an actual neighborhood identity in the exterior branch.
Pointwise equality $e(x)=0$ alone supplies no neighborhood on which the
correction and its derivatives vanish.

For the qualitative two-branch theorem, which does not assume a plateau,
the distinction is sharp. Take $\zeta=0$, $Q=1$ and $e(x)=x^2$ on
the real line. Positivity at every point where $e(x)\ne0$ holds, but the
intensity has square root $|x|$. The specified positive floor on the
closed support fails exactly at the origin.

## Finite perturbation and scales

For $r=d/\ell\in[0,1]$ and positive integer degrees $a$,
$d^a|e_a|=r^a\ell^a|e_a|\le r C_a$. The triangle inequality gives
$|\sum_a d^a e_a|\le r\sum_a C_a$. A baseline at least $m>0$,
together with $r\sum_a C_a\le m/2$, gives an attained intensity at
least $m/2$ on the active region. At $d=0$ the whole positive-degree
tail vanishes. The empty family also has zero tail. Including a degree
zero term in the same gain would give a false assertion already for
$d=0$ and $e_0=1$.

The finite consumer uses the same expression
$e=e_0+\sum_{a\in I}d^{\deg a}r_a$ for its support, lower bound,
smoothness and square-recovery conclusions. Off the common unit plateau
every input correction vanishes, so cancellation within the sum cannot
enlarge that region. For the singleton coefficient with $d=1$, $\ell=2$,
$\deg a=1$, $Q=m=2$ and $r_a=-1$ at the active site, its input price is
$2$ and the resulting intensity is precisely $1=m/2$. Setting both
the guard and the coefficient to zero elsewhere gives intensity zero
there. The same finite recovery theorem applies at all of these points.

For the derivative version apply the preceding scalar estimate to the
nonnegative coefficients
$p_a=\ell^j\lVert D^j r_a(x)\rVert$. The derivative of the original
finite sum is the sum of the scaled, possibly signed multilinear maps.
The triangle inequality bounds this by the sum of $d^{\deg a}p_a$,
which retains the factor $d/\ell$. Openness of the coordinate domain
identifies its within derivatives with ordinary ones; degree here
is the exponent of $d$, independently of the derivative order $j$.

The integrated finite-jet theorem uses the grade-zero instance of the
coefficient derivative prices to obtain the value lower bound for this
same sum. The higher grade estimates for the unscaled part $e_0$ and
the actual tail bound each derivative of $e$ by
$B+(d/\ell)\sum C_a\le B+m/2$. Consequently the final constant depends
only on the grade, baseline margin and the budgets for the guard, $Q$ and
$e_0$. It is fixed before the finite index family, its cardinality,
degrees and prices, the observation domain, coefficient functions and
the two scales. This version asks for smoothness of $Q$ throughout
the given open observation domain. The separate support-local
quantitative theorem only asks for smoothness of the total-representative
input data on a broad open patch containing its intersection with the
closed guard support.

The support-local finite version inherits that same menu-independent
constant. It applies the finite estimate on $O\cap U$ with pricing set
$S\cap\operatorname{tsupport}\zeta$. The new support intersection in
the baseline-floor obligation is idempotent. Off the closed guard support
the guard and selected corrections vanish throughout a neighborhood
inside $O$, so the actual finite square root has zero ordinary derivatives
there at all grades, including zero. The baseline $Q$ is unrestricted
off $U$. The plateau conditions force $e_0$ and every selected $r_a$ to
vanish on $O\setminus U$.

The chart theorem requires that the actual closed guard support be
contained in the chart and transfers within-chart regularity to germs
there. Under the plateau identity the amplitude's closed support is
contained in the guard's closed support. With the branch positivity
assumptions, every point where the guard is nonzero has a positive
amplitude; taking closures then gives equality. A zero of the guard may
belong to this common closed support.

For a baseline originally defined on the open submanifold $U$, the
quantified input to the chart theorem is the actual local function
$Q_U:U\to\mathbb R$. Its zero extension supplies values for the global
formula. The extended baseline itself can be discontinuous at the chart
boundary; for example take $Q_U=1$ and $U=(0,\infty)$. Every point of
that boundary lies outside the closed guard support and the guard vanishes
on a neighborhood there. Equality of any two representatives on $U$
therefore gives the same intensity and global square root.

The qualitative result applies to canonical roots of actual smooth
functions on a model-with-corners source. The quantitative conclusion uses
the ordinary material-coordinate jets and finite input prices of its
stated grade. Its bound is chosen before the coordinate domain, scale and
three input functions. The lower floor on $Q+e$ is required at priced points
of $\operatorname{tsupport}\zeta$. On the complement the guard vanishes in
a neighborhood, so every jet of the guarded amplitude vanishes. The positive
square-root estimate for $Q+e$ and the Leibniz rule then give the price
$2^j Z R$ through grade $j$, where $Z$ prices the guard and $R$ prices the
positive square root through the same grade.

The dependence on a positive floor has concrete content already at second
order. At scale one take $\zeta=1$, $e=0$ and $Q_\varepsilon(x)=
\varepsilon+x^2$, with $0<\varepsilon\le1$ and priced set $\{0\}$.
The input derivatives at zero through order two have absolute value at
most two. The second derivative of the canonical amplitude at zero equals
$1/\sqrt\varepsilon$, which is unbounded as $\varepsilon$ decreases to
zero. Smoothness at each fixed positive $\varepsilon$ alone cannot furnish
the requested uniform constant.

The equality used to compare ordinary Fréchet jets holds on an *open*
coordinate neighborhood, including its points outside the priced set $S$.
Equality only on $S$ could give incorrect ordinary derivatives. For example
let $S=\{0\}$, $\zeta=1/2$, $Q=1$, and $e(x)=x$. At the origin the
plateau implication for nonzero $e$ holds vacuously. The derivatives at
zero of $\sqrt{1/4+x}$ and $\frac12\sqrt{1+x}$ are respectively $1$ and
$1/4$. The open-neighborhood assumption rules out this example.

Controlling the radius, positive lower bounds, mask
derivatives, and input seminorms for the particular mean coefficients is
a separate geometric and analytic step in the original Q03.04 construction.
The B08 scalar argument makes no choice of global mean normal and constructs
no displacement for the prescribed metric.

## Independent consumers and quantifiers

The earlier packet-jet prerequisites used here passed postpublication
verification at main commit `6cfacc55d54803ceacdced0d56c8413a591d3cc0`.
I independently recomputed the final readback log digest, compared all
eleven downloaded Lean sources with the recorded hashes before and after
compilation, and matched all 43 unique axiom results to the source queries.
The strict `20261205T171953.302754Z-Checks.log` exited zero with only
`propext`, `Classical.choice` and `Quot.sound`. The postpublication Lake
build exited zero after 3,157 jobs.

`GuardedSqrtChecks.lean` uses eleven examples, including a nonconstant
smooth square root at a zero, an arbitrary baseline off a zero guard, two
distinct absolute-value obstructions, an empty higher tail, a sharp signed
singleton tail, the failure of degree-zero gain, and the actual finite
intensity across an active site and its exterior. The support-local
quantitative test ranges over arbitrary scales and baselines after fixing
a single constant. Six explicit signature queries expose the quantified
types of the finite smoothness, square recovery and uniform derivative
results, their support-local derivative versions, and the open-chart
baseline result. The same file queries the full transitive axiom inventory.

## Verified W5 checkpoint

The eight production modules each have a strict successful receipt matching
the frozen source before and after the command. I recomputed their raw log
digests independently. The final batch ran on 2026-12-05 from 18:13:34
through 18:14:18 UTC. Both commands used the same lock acquisition, and the
hashes of all nine W5 Lean sources matched the frozen inventory before and
after both commands.

| Gate | Independently checked result | Raw log SHA-256 |
| --- | --- | --- |
| [Strict Lean omnibus](Validation/attempts/20261205T180450.530224Z-batch0-GuardedSqrtChecks.log) | Exit 0 in 3.734 seconds. All eleven examples elaborated. The six signatures appeared in source order. The 28 unique axiom reports exactly matched the 26 public theorems and two definitions. Their axiom union was `propext`, `Classical.choice`, and `Quot.sound`. | `cd4aa2b74fc95652466b94153dcb3ba5649a55e7c40b22199dd4cb2c815c642b` |
| [Combined Lake build](Validation/attempts/20261205T180450.530224Z-batch1-lake-build.log) | Exit 0 in 41.041 seconds, with 3,172 completed jobs for `CriticalEmbedding.NewBatch08.GuardedSqrtChecks`, `CriticalEmbedding.NewBatch08.Checks` and `CriticalEmbedding`. | `9445b509ea8db6d62eee49fdfed3d272bc58032c98b06715ec0eace4ec29135c` |

The strict omnibus source has SHA-256
`1e40dba2f4c304257b6f6e7890f650c0bd310e6e5be2f3e5771fd636340c6b95`.
Its two finite uniform signatures quantify the witness bound before the
model space, finite correction index type, menu, scales and actual fields.
The statements supplied by the scalar checkpoint concern the corrected
intensities and their canonical roots. Construction of the selected packet
responses and of the prescribed-metric embedding remains open.
