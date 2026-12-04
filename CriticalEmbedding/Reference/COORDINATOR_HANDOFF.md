# Concrete phase-one interface decisions

This is a review proposal, not a shared-interface freeze. It compares the
Foundations packet published at `88a480c880f0e77c33557b1231b2a0d4f98f9d0a`
and the Convergence packet published at `7c99b985a69323ae05c52f1eee903bcb1fd18e6b`
with this window's elaborated `InterfaceDraft.lean`. No import of either new
phase-one packet has been added to the Reference or public entry points.

## 1. Tensor representation and actual Gram

Foundations proposes `CriticalEmbedding.Phase1.CovariantTwoTensorField n M`,
whose fibers are continuous bilinear forms, and `IsSmoothSymmetricTensor`,
whose smoothness is expressed on the actual total space. Reference's
`CriticalEmbedding.Reference.Draft.Form n M` and the existing
`GlobalEmbedding.Paper.inducedMetric` use algebraic bilinear forms.

The value comparison is the explicit forgetful map
`H ↦ fun x => (H x).toLinearMap₁₂`. A field of algebraic forms does not itself
contain the required smoothness evidence. Conversely, the continuous Gram
field of a smooth Euclidean-valued map must be constructed and proved to
forget to the existing `inducedMetric`; a global definitional equality of
the two representations must not be assumed.

The new Foundations results `inducedMetric_add_apply` and
`inducedMetric_eq_inner_mvfderiv` are relevant checked candidates for the
value and derivative comparisons. This packet records their source and
compatibility, without asserting an additional local build of those modules.

## 2. H2 consumes a metric; H5 produces a tensor

`Draft.approximationContract g' f` quantifies over an actual smooth positive
metric `t`. The Installation input H5 instead gives a smooth symmetric
tensor `H_A`, together with a smallness estimate. Its application requires
constructing a metric record satisfying

```text
forall x v w, t.inner x v w = g'.inner x v w - H_A x v w.
```

The record must carry symmetry, positive definiteness, the boundedness field
required by the chosen metric type, and smoothness. Positivity follows after
choosing the same small `A` so that the quadratic-form bound is strictly
smaller than `g'`; this is a proof obligation, not a new hypothesis on the
original prescribed metric. The earlier choice `g' = g - delta^2 * Gram(b)`
needs the same kind of construction.

The contract must be paired explicitly with `Draft.c1Realizes g' f` for the
same fixed `f`. This supplies the differentiability needed to identify
`Gram(u-f)` with the squared norm of the actual derivative difference.
Constants `A0` and `C` are chosen before `t` and before the requested final
accuracy `eta`, as written in the draft. Their permitted dependence on the
fixed reference data and the value bound must remain explicit.

If H5 uses an operator-norm estimate, the application first needs only its
consequence on `(v,v)`. Recovering an operator norm from diagonal estimates
would additionally use symmetry and polarization or a spectral argument.
The two directions should not be conflated.

## 3. Height distance and the final physical map

`Draft.heightMargins` and the isolated theorem `Phase1Check.stable_height`
accept a real-valued function `d`. They require positivity for distinct
points in one component, but do not construct an intrinsic distance.
Foundations' `finite_components` supplies finiteness, not the distance or
the derivative-to-Lipschitz theorem.

Freeze a specific source metric and its intrinsic distance. A candidate is
the corresponding `riemannianEDist`, restricted to one connected component;
prove finiteness and separation there before taking `toReal`. Then prove
the actual perturbation's Lipschitz bound from its derivative bound, measured
in that same metric. The cross-component bound is a separate compactness
estimate. Empty sources and the absence of distinct components require no
extra nonemptiness assumptions.

For the Convergence endpoint, these estimates must concern the single
physical map and its actual accumulated perturbation. Centered maps in
different material charts are not distinct global candidates that can be
silently identified. The physical/native derivative conversion and all
scale factors must be supplied by the common interface.

## 4. One canonical coordinate inventory

Foundations writes `q = (n-1)*(n-2)/2`; the Reference inventory writes the
product in the opposite order. Their numerical equality follows from
commutativity, but `Fin q`, the corresponding Euclidean space and coordinate
inclusions need an explicit identification unless one expression is made
canonical. Freeze the same `q`, height padding, and Euclidean orthogonal
direct sum. The default norm on a product type must not be substituted for
the Euclidean sum norm in the projection estimates.

The rank `n-1` reference normal bundle `Eref` need not be trivial. A family
of `q` independent vertical normal columns does not itself prove the
surjectivity of a later stress-row map. In particular, Foundations'
`stress_kernel_finrank` requires the actual row-map surjectivity evidence;
its conclusion is not a replacement for that evidence.

## 5. Order of choices and next implementation frontier

Construct the C1 horizontal map, a fixed smooth approximation, its bundle
`Eref`, and a compact pulse interval first. The universal H2 statement is
proved for this fixed input. Only after choosing the finite Installation
data does its particular H5 debit determine an H2 witness `u`; the actual
graph and its normal splitting are constructed from this same `u`. The
universal lemma and its later application are separate DAG nodes.

The first geometric adapter still absent from the new proof is TeX 81–93:
strict-dimensional parameter avoidance for immersion and separating height,
then the equal-dimensional critical-projection argument for transverse
double points. The rank `n-1` normal-section/index cancellation and complete
H1/H2 implementation remain open after this adapter.

Please review and freeze these concrete choices together with the existing
Lake pins and the refined shared DAG. The local `reference-dag.json` remains
`frozen: false`, and none of these proposals supplies the proof of Theorem 1.

## 6. Installation packet cross-check

The newly published Installation packet was checked at
`7f50b0a152756c0968995a85207e984ce08666cf`. Its `Blueprint.md` lines 29–43
and 68–82 introduce three additional decisions for the shared graph:

1. I02a is described using the already chosen actual `u`, while I02e lists
   I02a–d before its first application of H2 to obtain `u`. Read literally as
   witness-construction nodes this would be circular. State I02a–c first as
   universally quantified constructions and estimates for admissible `u,r0`.
   Separate uniform constants used to choose the finite data and `A` from
   later errors involving `r0` and the high derivatives of the selected `u`.
   Instantiate the actual stage maps only after H2 has supplied that one `u`
   and the later small `r0` has been fixed. This is a correction to the coarse
   node specification, not evidence of a mathematical contradiction.
2. The H5 producer must give a family `H_A` with a bound constant `K_C` fixed
   before the future `A`, requested `eta`, chosen `u`, and `r0`. Its diagonal
   estimate is relative to the same `g'` used by H2. The positive metric record
   in section 2 is constructed for the selected small `A`. H2 has quantifiers
   `forall eta > 0, exists u`: the installation fixes one admissible `eta`
   and uses its one witness throughout. It does not demand a single `u` for
   all accuracies. The scalar `totalDebit` in `Candidates.lean` and the tensor
   used by `Bridges.originalResidual` still require an actual equality, with
   the same stage list and point/tangent-vector arguments.
3. The pulse transport signature should display its stage and old-angle
   dependence: `Q_i(x, theta_old)` acts on the current-angle profile.
   Pointwise orthogonality preserves its norm and scalar energy. Moving the
   transport across a vector mean or a periodic primitive additionally needs
   independence from the current integration variable, or explicit derivative
   corrections. The fixed reference pulse and interval are already chosen
   before H5; the later actual normal transport uses the selected `u`.

These decisions keep the fixed-reference pulse construction independent of
the later H2 witness and specify the missing H5-to-H2 application evidence.
They do not import an unproved Installation constructor into Reference.
