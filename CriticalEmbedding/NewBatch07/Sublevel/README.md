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
Later work in this directory is not counted in these figures until separately
verified and registered.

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

The public root currently imports the target proposition. Thus **a root
`lake build` is not a proof of Theorem 1**. The end-to-end theorem, its exact
universe and metric assumptions, and the same-map embedding/metric conclusion
still require the original owners' complete proof and a separate release gate.

## Remaining work

The next auxiliary nodes inscribe compact coordinate boxes in witness
neighborhoods and combine them into actual compact and compact-parameter
analytic sublevel estimates. Their quantitative constants must be selected
before quantifying over all parameters. The original geometric owners must
still produce the actual ordinary analytic host, actual nonvanishing quadratic
family, physical continuation, nonlinear chart/sampling density comparisons,
and the mixed-determinant and correction inputs. None is hidden in a new
axiom, proved by a proposition definition, or treated as a stopping condition.
