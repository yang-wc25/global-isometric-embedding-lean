# New batch 07: genuine angular derivative and sublevel estimates

This auxiliary packet supplies analysis for the signed-pencil angular sublevel
argument. It does not prove the global critical-dimension isometric embedding
theorem. It changes no existing owner path, public target, dependency pin or
shared definition. Original window 6 retains P05.02.c and the actual signed-host
construction. New batch 1 retains its actual ordinary rank-cone and quadratic
nonvanishing producers.

The first packet has **16 Lean modules, 60 public theorems and 2 public
definitions**. `Checks.lean` asks for the complete types and transitive kernel
axiom closures of all 62 declarations. `Verification/declarations.json` is the
machine-readable list; `Verification/modules.json` fixes this packet's boundary.
The second packet adds **12 modules and 26 public theorems**. The combined
inventory is **28 modules, 86 theorems and 2 definitions**. `ChecksSecond.lean`
queries its 26 declarations and `AllChecks.lean` queries all 88. Their strict
standalone checks passed. The second packet's 28-command explicit Lake and
strict verification gate also passed with every checked source unchanged.
Publication and complete remote readback have separate receipts. The third
release combines the coefficient packet (four modules, thirteen theorems and
three definitions) and chart-measure packet (three modules, seven theorems).
The checked total is **35 mathematical modules, 106 public theorems and five
public definitions**. `ChecksNext.lean` queries the 23 new declarations;
`AllChecksNext.lean` queries all 111. Both strict checks passed. The new
18-command explicit Lake and strict gate passed with every source unchanged.
The fourth release adds the five uniform-inverse and intrinsic-Hausdorff
modules, with eight public theorems. The checked total is now **40 mathematical
modules, 114 public theorems and five definitions**. `AllChecksFollowing.lean`
queries all 119, and the new packet's fourteen-command explicit Lake/strict
gate passed. The fifth verified packet adds five modules, nine theorems and
one definition: the actual ordinary-chart measure consumers and the
multivariate-to-radial polynomial graph. The checked total is **45 mathematical
modules, 123 public theorems and six definitions**. Its fourteen-command gate
and all 129 cumulative native axiom queries passed. Publication and remote
readback remain separately recorded facts.

## Actual ordinary chart and uniform radial specialization

`OrdinaryHostMeasure` directly consumes B01's original
`ordinaryImmersionChart_split_derivative`. It retains the same ordinary chart,
its actual ambient readout, and the same compact source guard. The model is
`RectPivotData k 2 2 × F`, with finite-dimensional F; the ambient E need not
be complete. Its two results produce the actual model-dimensional image
Hausdorff comparisons and the nonnegative-density upper comparison. No new
chart or target measure bound is supplied as an assumption.

`TopCoefficient` proves that extracting outer coefficient j and then inner
coefficient i leaves a constant polynomial whenever their sum exhausts the
original total-degree budget. `BivariateSpecialization` defines the actual
successive partial evaluation and proves both its value and coefficient
identities. Original variable 0 is outer y, variable 1 is inner x, and the
remaining coordinates are v. Thus its value is exactly Q(y,x,v), with no
silent permutation. These algebraic results hold over arbitrary commutative
semirings and one fixed coefficient homomorphism, including zero and trivial
semirings.

`BivariateSpecializationDegree` derives both outer and every inner degree
bound from the total degree of that same Q. `UniformRadialSublevel` uses a
positive coefficient floor at the zero tail, totalDegree Q≤n, j+i=n and n>0
to obtain one actual rectangular sublevel estimate for every v and t≥0:

\[
\operatorname{area}\{(x,y)\in[-R_x,R_x]\times[-R_y,R_y]:|Q(y,x,v)|\le t\}
\le (D(n,R_x,R_y)/c)^{1/(2n)}t^{1/(2n)}.
\]

The common coefficient floor, n and rectangle precede all tail coordinates.
No compactness or boundedness of v is required for this fiber statement; it
does not infer a finite joint measure over an unbounded tail domain. Every
variable in Q counts toward totalDegree, including angles if represented as
variables. The actual determinant, fixed-angle radial representation and
Hessian coefficient identity remain the original Q02 producer's tasks.

The independent consumers check an asymmetric cubic with different swapped
coefficients, the real family 2y+x+s for arbitrary unbounded s, and failure
of coefficient invariance without the total-degree budget. Their first
failed Fin-index simplifications and the strict repairs are archived.

## Coefficient bounds and actual large fibers

`abs_poly_coeff_le_of_separated_nodes` controls any coefficient of the actual
real polynomial from its values at separated nodes. If its degree is at most
`n`, the `n+1` nodes lie in `[-R,R]`, their separation is at least `δ>0`, and
the absolute values are at most `t`, then

\[
 |p_k|\le (n+1)t(1+R)^n/\delta^n.
\]

The already proved outer-measure node construction gives
`length_pow_mul_abs_poly_coeff_le`: a set of outer length at least `L>0`
inside that interval, on which the same polynomial is at most `t`, satisfies
`L^n*|p_k| ≤ K(n,R)*t`, where
`K(n,R)=(n+1)*(2n+2)^n*(1+R)^n`. For `n>0` and an actual coefficient floor
`c>0`, this yields the actual sublevel bound with exponent `1/n`, including
`t=0`. Degree zero is handled by an empty sublevel below the strict cutoff.

`large_fibers_of_prod_measure_lower_bound` takes an actual measurable set
`S ⊆ B×I`, bounds `μ B ≤ W`, `ν I ≤ H`, and a lower product measure `L>0`.
It proves that the actual fibers of measure at least `L/(2W)` form a
measurable base set of measure at least `L/(2H)`. The proof uses the actual
product measure and Tonelli integration. It requires no measurable choice
of interpolation nodes and no Cartesian grid inside S.

`BivariateCoefficientSublevel` represents the two-variable polynomial as
`Polynomial (Polynomial ℝ)`: inner coefficients use the horizontal variable,
and the outer variable is vertical. For an actual measurable sublevel in
`[-Rx,Rx]×[-Ry,Ry]`, a lower area `L`, outer degree at most `n`, and degree
at most `n` for the selected coefficient polynomial, it proves

\[
 L^{2n}|p_{j,i}|\le
 K(n,R_x)K(n,R_y)(4R_x)^n(4R_y)^n\,t.
\]

An actual nonzero coefficient floor therefore gives exponent `1/(2n)`.
Horizontal nodes come from the true large-fiber set, while vertical nodes
may depend on the horizontal node. The theorem does not assume independence
of two conditional radial coordinates. The concrete determinant's polynomial
representation and coefficient/Hessian identity remain the original Q02
owner's inputs; `RADIAL_HANDOFF_AUDIT.md` fixes their exact orientation and
the cancellation needed for the paper's radial exponent.

## Actual nonlinear coordinate measure bounds

`exists_haar_lipschitz_image_factor` first fixes a positive factor for two
Haar measures on same-dimensional finite-dimensional real normed spaces,
then bounds the outer measure of every actual Lipschitz image. It reuses
Mathlib's Hausdorff image theorem and Haar uniqueness. Different Haar
normalizations are retained explicitly; the same-space, same-measure variant
has factor one.

`exists_inverse_map_haar_factor` uses an actual left inverse on a measurable
guard and its actual Lipschitz constant on the guarded image to prove a
forward restricted-pushforward bound. Only measurability for the restricted
source measure is needed. `CompactInverseChart` supplies that inverse
Lipschitz constant from C¹ germs on the compact image of the given partial
homeomorphism. A continuous nonnegative density on the same source guard is
then transported with the same map. Empty guards, zero density and dimension
zero are admitted, and neither convexity nor connectedness is assumed.

These three results concern a fixed chart. A constant for every separately
chosen chart does not give one constant for a varying parameter family.
The next two modules provide an actual source of a common constant.

## Common inverse families and intrinsic Hausdorff measure

`exists_uniform_inverse_lipschitz_on_compact_images` uses a real normed
parameter space P, compact Q and K, and the actual continuous family
`f : P × E → F` on `Q × K`. If the given inverse reading `G : P × F → E`
has a joint C¹ germ at every `(p,f(p,x))` on that product, then a single
Lipschitz constant works for `G(p,·)` on every actual `f(p,K)`. The proof
forms the compact graph of the given family and uses local C¹ regularity
there before choosing any individual parameter. P,E,F may be infinite
dimensional in this function-level result.

`exists_uniform_inverse_family_measure_bound` adds finite-dimensional,
same-dimensional E,F with Haar measures and the actual guarded identities
`G(p,f(p,x))=x`. It produces one finite positive constant **before**
`∀ p∈Q` for the actual restricted pushforwards. The weighted variant takes
the same continuous nonnegative density on `Q × K`, obtains a common compact
upper bound and retains the same map and guard. Joint C¹ is an explicit
sufficient condition here; fiberwise C¹ and joint continuity alone do not
imply the claimed uniformity. No parameter measure or finite-dimensional
parameter space is required.

`HausdorffEmbedding` and `HausdorffPushforward` address positive codimension.
For `d = finrank ℝ E`, Haar measure μ on E and an arbitrary Borel extended
metric target F, they compare actual images with **d-dimensional Hausdorff
measure on F**. If f is Lf-Lipschitz on a measurable K and its actual left
inverse g is Lg-Lipschitz on `f '' K`, let

\[
 P=(\mu|_K)\mathbin{\mathrm{map}}f,
 \qquad M=\mathcal H_F^d|_{f(K)}.
\]

Positive finite normalization factors a,b are fixed from the domain Haar
measure before f,g,K,Lf,Lg, and the proved inequalities are

\[
 P\le aL_g^d M,\qquad M\le bL_f^d P.
\]

The inverse constant controls the pushforward upper bound; the forward
constant controls the image-area upper bound. F needs neither a Haar measure
nor finite dimension, and its Hausdorff measure need not be sigma-finite.
The set-level bounds use arbitrary outer-measure sets. The measure statement
uses the actual image restriction even when that image is not separately
assumed measurable.

`exists_compact_immersed_hausdorff_measure_bounds` produces both Lipschitz
constants from C¹ germs of the given f on compact K and of the given g on
the actual compact image. Here F is real normed but can still be infinite
dimensional. Its weighted variant gives the one-sided bound for a continuous
nonnegative source density. The reverse weighted bound is not asserted from
mere positivity or an upper density bound. Dimension zero, empty guards,
zero Lipschitz constants and zero densities are retained.

The paper's sampling law is a selected smooth coordinate density pushed
forward by its actual affine scaling and chart. Normalizing intrinsic
Hausdorff area does not automatically give that same law. The actual density,
stratum identities and different-label joint distribution remain explicit
geometric inputs. `FOLLOWUP_BLUEPRINT.md` fixes the next same-chart consumer
of B01's actual ordinary parametrization; it does not select a different chart.

## Uniform normalized-family endpoint

`exists_normalized_family_sublevel_bound` now assembles the actual compact
family estimate. Let `P₀` be a compact subset of any topological parameter
space, `K` a compact subset of a nontrivial finite-dimensional real normed
angular space, and `μ` an additive Haar measure. On an open host containing
`P₀ × K`, suppose the given real signal `f(p,x)` has smooth angular slices,
every fixed-order, fixed-direction angular ray derivative is jointly
continuous in `(p,x)`, and the guarded angular germs are analytic and nonzero.
For a positive continuous signal multiplier `ρ` and a nonnegative continuous
sampling density `w` on the compact product, it proves

\[
 \exists C>0,\ \varepsilon>0,\ A\in\mathbb N_{>0},\quad
 \forall p\in P_0,\ \forall 0<t<\varepsilon,\qquad
 (\mu\mathbin{\mathrm{withDensity}}w_p)
 \{x\in K:|\rho(p,x)f(p,x)|\le t\}\le C t^{1/A}.
\]

All constants precede the choice of parameter. The parameter space need not
be a vector space or carry a measure. Only the actual angular readings are
differentiated. The open-host variant does not require any regularity or
measurability of the original signal outside that host: a measurable
extension agrees with every angular germ on the host and with the tested
signal on the guard. No derivative estimate is transferred from agreement
at a single point.

The proof constructs fixed local product boxes, produces a finite cover of
the whole compact parameter–angle product, and treats zero-order windows
with strict value cutoffs. A compact minimum `m>0` for `ρ` changes the cutoff
from `ε` to `mε` and the coefficient from `C` to `C*m^(-1/A)`. A compact upper
bound `D` for `w` then gives the final positive coefficient
`1+D*C*m^(-1/A)`. The same exponent and the same actual signal, guards and
measure are retained. The product `ρ*f` is not required to be analytic, and
`w` is allowed to vanish.

`exists_uniform_analytic_sublevel_bound_of_open_host` supplies the angular
continuity assumptions from joint smoothness when the parameter itself lies
in a real normed space. This is a sufficient-condition wrapper. It is not an
extra hypothesis imposed on the weaker topological-parameter endpoint.
`UniformAudit` checks the actual family `x²-p`, including its double root at
`p=0`, and separately proves the explicit exponent-one-half estimate from
its constant second derivative.

`map_restrict_withDensity_affine_le` is a separate actual measure comparison:
an almost-everywhere upper density bound `D` on `μ.restrict K`, pushed forward
by `x ↦ b+r*x` with `r≠0`, gives domination by
`D*|r|^(-finrank ℝ E) • μ`. The source restriction is retained. This does not
produce the paper's sampling distribution or a constant uniform as its scale
tends to zero; those remain inputs to the geometric consumers.

## Main estimates in this packet

For a positive integer `a`, `c > 0`, a real function `f`, and a closed interval
`Icc lo hi`, assume that `f` is `C^a` at every point of the whole interval and
that `c ≤ |iteratedDeriv a f x|` there. Define

\[
 C(a,c)=2a\left(\frac{2a!(a+1)}{c}\right)^{1/a}.
\]

`volume_intervalSublevel_le_constant_mul_rpow` proves, for **every `t ≥ 0`**,

\[
 \operatorname{vol}\{x\in[\mathrm{lo},\mathrm{hi}]: |f(x)|\le t\}
 \le C(a,c)t^{1/a}.
\]

The function in the sublevel set is exactly the function whose actual Lean
iterated derivative is bounded. No record field assumes the desired estimate.
The conclusion uses Lebesgue outer measure; the one-dimensional proof does not
assume the sublevel set is measurable. Empty intervals and the zero threshold
are included. At order zero the valid statement is emptiness for `t < c`;
equality `t = c` need not give emptiness.

The proof uses Mathlib's actual Lagrange interpolation and Rolle theorems.
An obstruction to `a+1` separated nodes gives a cover by at most `a` closed
balls. Pairwise separation bounds the Lagrange denominators, and an actual
derivative equals `a!` times that divided difference. The displayed constant is
deliberately coarse. The sharper handwritten constant discussed in the audit
is not advertised as the constant proved by this Lean declaration.

`exists_direction_coordinates_for_sublevels` supplies the multidimensional
version on actual coordinate boxes. For a nonzero direction `d` in a finite
dimensional real normed space, it **constructs** a transverse subspace `Y` and
continuous linear coordinates `e`, with

\[
 e^{-1}(y,z)=y+zd.
\]

On any compact transverse base and any closed longitudinal interval, the
actual directional derivative floor for the original `f` yields an actual
Haar-measure sublevel bound. A strictly positive finite Haar normalization
factor is proved from measure uniqueness and fixed before the threshold is
chosen. No unproved Jacobian or measure-comparison assumption is supplied as
an input. This statement is about linear coordinates; applying a nonlinear
manifold chart still requires its own measure comparison.

## Analytic witnesses, parameters and finite menus

`exists_unit_direction_first_order_local_floor` starts with an actual nonzero
real analytic germ. It chooses a unit direction and its first nonzero order,
proves vanishing of all lower derivatives on that same ray at the mark, and
gives a positive floor for that same order and direction in a neighborhood.
`exists_unit_direction_first_order_floor_on_preconnected` obtains the nonzero
germ from one nonzero reading on the same preconnected analytic host, using
Mathlib's identity principle.

`continuousOn_angular_iteratedDeriv_of_contDiffOn` identifies the true angular
derivative of `f(p,x)` with the full derivative evaluated repeatedly on `(0,e)`.
Joint `C^a` on an open host therefore implies joint continuity of this actual
order-`a` reading. The parameter is held fixed during differentiation.
`exists_finite_unit_angular_menu_of_smooth_family` combines this with compactness
and nonzero analytic angular germs to produce a finite menu, an order bound,
and a common positive floor on open windows. Only the angular slices are
required to be analytic. General smooth parameter dependence is allowed.

Joint smoothness here is a sufficient condition on the finite arguments of
the chosen family. It does not establish closeness of arbitrarily high
material derivatives of an installed physical map. The geometric producer
must supply the actual family and the appropriate parameter continuity.

`exists_mixed_menu_sublevel_bound` treats both zero and positive orders. It
chooses `A = max 1 (sup order)` and a common strictly positive small-threshold
cutoff, removes zero-order windows below their value floors, and sums the
remaining outer-measure bounds without a disjointness assumption.
`exists_mixed_interval_sublevel_bound` obtains every local interval estimate
from actual derivatives of the same function. The empty menu, empty guard and
all-zero-order menu are covered.

Positive radial normalization is handled separately. The first nonzero order
is preserved by multiplication with a positive smooth function. On a compact
guard a common positive multiplier floor gives an actual sublevel inclusion
with the correctly rescaled threshold. An arbitrarily chosen later derivative
is not claimed to survive multiplication.

## Modules and consumers

| Modules | Proved role |
|---|---|
| `Interpolation`, `DifferenceBound` | Actual higher Rolle and divided-difference identities, separation bounds |
| `Packing`, `Measure`, `Sublevel` | Outer-measure control of actual one-dimensional sublevels |
| `Boxes`, `CoordinateMeasure`, `DirectionCoordinates` | Section integration, Haar conversion, actual chosen directional coordinates |
| `FiniteCover`, `FiniteMenu` | One common exponent and threshold, including zero-order windows |
| `AngularWitness`, `ConnectedWitness` | Nonzero analytic germs and their genuine directional witnesses |
| `CompactWitnessCover`, `ParametricWitness` | Finite menus and joint continuity of actual angular readings |
| `Persistence` | Existing compact reserve reused for angular readings; positive multiplier rules |
| `Audit` | Four concrete kernel-checked consumers and endpoint checks |
| `LocalizedFamily`, `AdaptedBoxes`, `ParametricBoxes` | Actual chart-localized signal and fixed compact product boxes |
| `ParametricCover`, `AnalyticSublevel` | Compact finite assembly and the fixed-signal analytic bound |
| `ContinuousParameterSublevel`, `UniformAnalyticSublevel` | Uniform bounds under topological or jointly smooth parameters |
| `WeightedSublevel`, `AffineDensity` | Actual density domination and affine Haar pushforward |
| `PositiveMultiplierSublevel`, `NormalizedFamilySublevel` | Correct signal rescaling and the combined weighted endpoint |
| `UniformAudit` | Same-function coalescing-root consumers |
| `CoefficientInterpolation`, `CoefficientSublevel` | Arbitrary actual polynomial coefficients and their outer-measure sublevels |
| `LargeFibers`, `BivariateCoefficientSublevel` | True large fibers and two-stage coefficient/area bounds |
| `HaarLipschitz`, `InverseChartMeasure` | Haar normalization, actual image bounds and restricted pushforward/density transfer |
| `CompactInverseChart` | Actual inverse C¹ germs produce fixed compact-chart measure constants |
| `UniformInverseLipschitz`, `UniformInverseMeasure` | One actual compact-family inverse constant and same-parameter measure bounds |
| `HausdorffEmbedding`, `HausdorffPushforward` | Intrinsic-dimensional outer image and restricted pushforward comparisons |
| `CompactImmersedMeasure` | Actual forward/inverse C¹ germs produce two-sided intrinsic-area comparisons |

The fixed paper source is
[`critical-dimension-prescribed-metric.tex`](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex),
Git blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`.
The source bytes were checked against that blob, including the final newline.
The first application is the one-dimensional step at line 1963; family and
physical-data consumers occur at 2416–2425 and 2559–2572, with the mixed
determinant consumer at 2866–2880. See `MATHEMATICAL_AUDIT.md` for assumptions,
counterexamples to invalid shortcuts, and the remaining geometric inputs.

## Reproduction and evidence

The root lakefile already directly pins compatible Mathlib and the previous
parallelizable export. This packet adds no dependency. All ten actual package
checkouts are compared with the manifest by the verifier. Mathlib is reused
under its supplied Apache 2.0 license. `Installation.UniformMargins` is an
existing source in this repository and is imported, not copied. No JanetCartan
or additional SphereEversion source is vendored here; the repository's
`REUSE.md` retains their licensing and interface qualifications.

From the repository root with the pinned Lean toolchain available:

```sh
python3 CriticalEmbedding/NewBatch07/Sublevel/Verification/verify.py
```

For the separately bounded second packet:

```sh
python3 CriticalEmbedding/NewBatch07/Sublevel/Verification/verify.py \
  --modules-manifest CriticalEmbedding/NewBatch07/Sublevel/Verification/second/modules.json \
  --declarations-manifest CriticalEmbedding/NewBatch07/Sublevel/Verification/second/declarations.json \
  --check-module ChecksSecond \
  --out CriticalEmbedding/NewBatch07/Sublevel/Verification/run-second
```

The verifier builds each module's explicit Lake target and the current root
target, then runs `lake env lean -j1 -DwarningAsError=true` on every packet
source and `Checks.lean`. It records commands, real exits, complete output,
source hashes, unchanged-source checks and parsed kernel closures. It fails
on a missing public declaration, a nonstandard axiom, an unproved token or a
dependency-pin mismatch. A supplemental token scan is not used as a substitute
for `#print axioms`.

The constrained shared host uses `/workspace/shared/critical-lean-build.lock`.
The recorded complete run uses one external `flock` around the short sequence
and passes `--lock ''` to avoid nested locking. `Verification/run-2026-12-05/`
contains the complete run; its `summary.json` is authoritative for success and
its `strict-Checks.log` contains the actual queried signatures and closures.
`Verification/attempt-per-module-queue/` records the preceding interrupted
partial run with exit 130. It is not counted as a successful gate.

`Verification/run-second-2026-12-05/summary.json` records all 28 successful
commands for the second packet: toolchain version, thirteen explicit Lake
targets, the default root build, and thirteen strict standalone checks.
`strict-second-initial-success/AllChecks-strict.log` contains all 88 actual
queries from the combined check. Every closure in both packets contains only
`propext`, `Classical.choice` and `Quot.sound`.

For the combined coefficient and chart-measure packet, use the same verifier
with `Verification/next/modules.json`, `Verification/next/declarations.json`,
`--check-module ChecksNext` and a separate output directory. The actual final
run in `run-next-2026-12-05` contains 18 successful commands, eight unchanged
checked sources and all 23 expected kernel closures. The successful standalone
checks and all 111 cumulative queries are retained in `strict-next-success`.
The independent report in that final-run directory checks the exact sources,
counts, parsed closures and actual dependency edges.

The following five-module packet uses `Verification/following/modules.json`,
`Verification/following/declarations.json` and `--check-module ChecksFollowing`.
`run-following-2026-12-05` records all fourteen actual successful commands and
six unchanged sources. `strict-following-success` preserves the five native
source checks, separate three- and five-item queries, the eight-item query,
and all 119 cumulative queries. Its failed predecessors remain separately
archived and are not counted as successful gates.

`Verification/DependencyReport.lean` inspects the actual Lean environment and
the constants used in each declaration's type and proof. Its current checked
JSON report has 111 public roots, 125 reachable local declarations, 174 distinct
local edges and 1603 external leaves with their defining modules. Every local
body was available and inspected, including seven named private and seven
generated helpers. All 98 local nodes in the earlier 88-root report remain
identical, field by field; that historical report and its source are preserved.
`DependencyReport119.lean` is the separate inspector for the next packet. Its
actual report has 119 public roots and 134 reachable local declarations with
no unavailable local proof or definition body. The older inspectors and
their original reports are retained without rewriting their counts.
The external leaves stop at their original declarations; the separate
`#print axioms` queries traverse the complete kernel dependency closure.
The report does not turn the unfinished global graph into a proved theorem.


The fifth verified packet uses `Verification/bridge-radial/modules.json`,
`Verification/bridge-radial/declarations.json` and
`--check-module ChecksBridgeRadial`. Its actual
`run-bridge-radial-2026-12-05` contains fourteen successful commands and six
unchanged sources. `strict-bridge-radial-success` preserves nine native
source/query receipts, including all 129 cumulative queries. Each closure
is exactly the standard three axioms. `DependencyReport129.lean` inspected
129 public roots, 147 local bodies, 205 local dependency edges and 1736
external leaves; all 134 nodes of the preceding graph remain field-for-field
identical. No local value is missing.

`postpublication-2e63403` independently rebuilds the fourth release from an
initially empty build directory and 1301 immutable, hash-matched files. All
five commands passed, including the 116.531-second explicit build. Its
119-query raw output is byte-for-byte equal to the prepublication output,
and all ten dependency pins and snapshot files remain unchanged.

The public root currently imports the target proposition. Thus **a root
`lake build` is not a proof of Theorem 1**. The end-to-end theorem, its exact
universe and metric assumptions, and the same-map embedding/metric conclusion
still require the original owners' complete proof and a separate release gate.

## Remaining work

The next fixed graph cancels the common radial scale, integrates an actual
exceptional-angle set with good radial sections, and transports the same
independent full-label product law through the true coordinate regrouping.
A subsequent consumer gives the explicit paper exponent with the same event.
Their production sources have passed individual strict compilation, but
independent consumers and complete gates are still being repaired; they are
excluded from the 129-declaration release. Their blueprints and every real
failure are recorded separately. A new uniform intrinsic-area graph is
planned from the existing joint inverse and actual compact image interfaces.

The original geometric owners must still produce the actual material
families, nonvanishing quadratic family, physical continuations, common
guards, polynomial/Hessian identities and prescribed sampling laws. A
pointwise power estimate has a uniform h-family interpretation only when
the same input constants work for that family. None of these remaining
obligations is hidden in a new axiom or treated as a stopping condition.
