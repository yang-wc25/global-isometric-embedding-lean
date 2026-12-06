# B05 proof DAG and interfaces

The independent subgraph below was fixed before implementation. UT1–UT4 and UT5a/b/d now have successful strict compilation and the aggregate 37-declaration independent axiom audit. The upstream shared DAG stays unfrozen; its public entry is unchanged.

| Node | Concrete mathematical output | Input dependencies | Intended file |
| --- | --- | --- | --- |
| B05.UT1a | For an open symmetric-time relation G containing the time diagonal, a monotone finite subdivision of [0,1] with each interval square in G | Compact projection, product neighborhoods, Mathlib interval cover subdivision | UnitSubdivision.lean |
| B05.UT1b | One finite subdivision uniformly over compact B of a genuine continuous unit section homotopy, with positive inner products and hence positive 1+inner on every edge | UT1a, continuous actual fiber inner product | UnitSubdivision.lean |
| B05.UT2a | Finite time-ordered product of the already proved step isometries; sends initial unit to final unit, inverse formula, preserves inner products | Installation.PulseRotation, induction | FiniteTransport.lean |
| B05.UT2b | Actual typed isometric equivalence of perpendicular subspaces, natural under fiber isometries, relative identity at constant chains | UT2a | FiniteTransport.lean |
| B05.UT3 | Transport and inverse continuous on total spaces for a possibly nontrivial continuous Riemannian vector bundle | UT1b, UT2a, existing step formula, bundle continuous operations | BundleTransport.lean |
| B05.UT4 | One relative line-complement transport from an actual supplied unit homotopy, independent checks with exact signatures/axioms | UT1–UT3 | Checks.lean and AUDIT.md |

External edge: actual endpoint unit homotopy -> B05.UT1–UT3 -> original S04a's same-bundle complement identification. Homotopy existence, stable orthogonalization, cancellation iteration and final smoothing remain separate nodes.

## Complementary extension, registered in Issue comment 7441052713

| Node | Concrete output | Dependencies and exact extra inputs | Status |
| --- | --- | --- | --- |
| B05.UT5a | Jointly continuous normalized two-chord unit homotopy with exact endpoint and midpoint values | UT3 continuous bundle operations; supplied continuous auxiliary unit avoiding both antipodes | Strictly compiled in `TwoStepBridge.lean` |
| B05.UT5b | Same two-step fiber isometry, continuous inverse and actual perpendicular equivalence | UT2–UT3 and the same three named units | Strictly compiled in `TwoStepBridge.lean` |
| B05.UT5c1 | Rank of the finite parameter test for avoiding a named line equals fiber rank minus one | Existing finite supported spanning family, surjective synthesis, injective inner-product readout | Draft, outside first verification packet |
| B05.UT5c2 | One finite parameter avoiding both endpoint lines simultaneously | Original Stress finite-parameter avoidance on a disjoint union of two mark spaces; strict rank minus one greater than base dimension | Draft, outside first verification packet |
| B05.UT5c3 | Actual smooth auxiliary unit section | UT5c1–c2, normalization of the same synthesized section, smooth metric and endpoint units on a compact boundaryless self-model manifold | Draft, outside first verification packet |
| B05.UT5d | Extend a zero-slice unit homotopy to the entire pulse interval in the actual pullback total space | Pullback topology, same original fiber at every pulse value, explicit pulse contraction | Strictly compiled in `PullbackInterval.lean` |
| B05.UT5e | Actual pullback transport and perpendicular-space homeomorphism, preserving identity at stationary fibers | UT1–UT3, pullback inducing embedding, UT5d for the interval specialization | Signature and implementation in progress; outside first packet |
| B05.UT5f | Preserve zero-slice smoothness during continuous cylinder cancellation | Separate down/middle/up transports; relative identity of contractions; smooth two-step middle rotation | Precise interface under independent review; not yet proved |
| B05.UT5g | A smooth unit in the same open hemisphere as any given continuous unit of a nontrivial smooth bundle | Original finite supported spanning sections; Mathlib convex section selection on the halfspaces `0 < inner p v`; positive normalization | Registered before implementation in Issue comment 7441327639; outside first packet |

The two-line election is for nontrivial bundles. B02 owns fixed-ambient omitted directions and fixed-hyperplane coordinates. B10 owns the nonisometric transverse-complement input. Neither is reimplemented here. UT5c cannot be applied directly to the pulse cylinder using a boundaryless theorem. UT5d handles that boundary only after the actual target pullback and zero-slice homotopy have been supplied.

For UT5f the intended invariant at each cancellation stage is continuity on the full cylinder and smoothness on the pulse-zero slice. The downward and upward contractions are stationary at that slice, so their constructed transports must be the identity there. The middle transport must be the same smooth two-step operation built using the elected unit. Full iteration and the final global smooth approximation are still separate nodes.

UT5g supplies an alternative that accepts continuous endpoints at every iteration. Smooth them into their own open hemispheres, elect one auxiliary unit for the two resulting smooth sections using UT5c, then concatenate the four chords from the original first unit to its approximation, to the auxiliary unit, to the second approximation, to the original second unit. No new avoidance margin or globally smooth original endpoints are assumed. The final globally smooth bundle isomorphism remains a separate approximation step. B10's actual `projectedStableEquiv` and inverse formulas are the intended reuse for nonisometric named-line cancellation; their linear algebra is not duplicated here.

## Continued production and smoothing subgraph

The first packet was published at `f031f662a4ca2418646b3135811335f1051aa077`; all 50 files were fully read back and matched, and its post-readback three-target Lake build exited 0 (2,899 jobs). The following statuses concern ongoing work after that immutable packet.

| Node | Exact output and dependency | Current status |
| --- | --- | --- |
| UT5c | An actual smooth common auxiliary unit avoiding both prescribed endpoint antipodes in a nontrivial bundle | All 5 public declarations strictly compiled, standard three axioms |
| UT5e | Real pullback transport, inverse and perpendicular-space homeomorphism, retaining stationary-fiber identity | Both declarations strictly compiled and independently queried |
| UT5f | Extend a supplied zero-slice isometry exactly to the cylinder; the entire operator agrees on the zero slice | Strictly compiled and independently queried in `RelativePullbackTransport.lean` |
| UT5g | Continuous unit to smooth unit with strictly positive pairing | `hemisphere-03` strict exit 0, both declarations use only standard axioms |
| UT5g2 | Elect a continuous complement transport from continuous endpoint units using UT5c/g and the same two successive transports | `continuous-unit-01` strict exit 0; actual same Q and both perpendicular-space formulas |
| UT5e2 | Elect the full pulse transport without a supplied homotopy or supplied auxiliary section | `dimension-pulse-02` strict exit 0; actual zero-slice election then UT5f |
| UT5h1 | Convex positive-pairing tests and their uniform positivity on a neighborhood, with a fixed finite source model and actual Riemannian target fibers | `positive-pairing-02` strict exit 0; five declarations, standard axioms |
| UT5h2 | Continuous actual bundle injection to a smooth Hom section satisfying those same directional tests | `smooth-bundle-02` strict exit 0; UT5h1, original supported spanning sections, actual source chart and Mathlib convex selection |
| UT5h3 | Same smooth equivalence and its smooth inverse for equal-rank input equivalences | `smooth-bundle-02` strict exit 0; existing `Phase1.contMDiff_bundle_inverse`; qualitative equivalence |
| UT6 | Actual one-line cancellation between nontrivial bundles, preserving the same fiber CLE and inverse on total spaces | `NamedLineCancellation.lean` strict source and independent consumer exit 0; belongs to the subsequent packet |
| UT7 | Elect and cancel two actual stable splittings into the same pulse target | `elected-cancel-07` strict source exit 0; standard three axioms; no supplied transport or pullback-metric premise |
| UT8 | Actual canonical Riesz right inverse and smooth scalar-row kernel splitting | Strict producer and independent eight-query reader exited 0; standard three axioms; `RieszRowSplitting.lean` |
| UT9 | Prefixes and next residual rows of the same full held operator | `held-prefix-02` strict exit 0, all 22 public queries standard; `HeldRowPrefixes.lean` |
| UT10 | The inherited smooth metric class on the actual Euclidean-model kernel, with unchanged norm | `kernel-structure-02` strict exit 0, three standard-axiom queries; subsequent packet only |
| UT11 | Actual kernel atlas under pullback, with a genuine diffeomorphism preserving the original vector | Strict producer and five-query independent import exit 0; subsequent packet only |
| UT12 | Actual equal-kernel, zero/full-prefix and successor-prefix total-space identifications | `held-prefix-atlas-02` strict exit 0, eleven standard-axiom queries; subsequent packet only |
| UT13 | Same stable equivalence and inverse on actual product-of-pullback total spaces | `stable-pullback-01` strict exit 0, one standard-axiom query; subsequent packet only |
| UT14 | Finite sequence of actual unstabilized comparisons, with one same final equivalence and inverse | `finite-line-03` strict exit 0, one standard-axiom query; explicit initial comparison and actual stable maps remain inputs |
| UT15 | Each actual held-prefix stable split and both actual Euclidean-model total-space actions | First strict source and independent import exit 0; seven standard-axiom queries; subsequent packet only |
| UT16 | Full actual held/reference kernel comparison from the original rows and arbitrary independent smooth metric | `held-comparison-06` strict exit 0; one standard-three axiom query; abstract indexed-family metric adapter preserves the concrete original kernel atlases |
| UT17 | Same actual operator's smoothness in a pulled-back Hom bundle and its material Hom lift | Full strict source and four-query independent import exit 0; three standard-three closures and one empty closure; later packet only |
| UT18 | Smooth the actual comparison using an arbitrary independent metric, and package the same selected maps as a diffeomorphism | `metric-smoothing-02` strict exit 0, both standard-three queries; later packet only |
| UT19 | The full held-kernel comparison with smooth forward and inverse Hom sections and its actual total-space diffeomorphism | `smooth-held-04` strict exit 0, one standard-three query; original restricted/pullback metric, explicit original target family; prior three failed runs retained |
| UT20 | Actual Euclidean fixed-material kernel pullback and canonical composition of smooth pullbacks | Strict source and independent eight-query import `03` exited 0; every query standard three; original Euclidean kernel parameter criteria and UT11/UT17 |
| UT21 | Iterated actual pullback of the native material-kernel atlas compared with the composite material pullback | First strict source and four-query independent import exited 0; all standard three; the same base and physical vector in both directions |
| UT22 | Smooth fiberwise linear comparison to the genuinely fixed material kernel over M | Strict source and independent import attempt 04 exited 0, one standard-three axiom query; the same UT17 fixed marks, one UT19 selected family and UT21 actual atlas comparison; separate from the fifth packet |
| UT23 | Actual change from original parameter order to the reordered material ambient and native kernel total spaces | `material-order-06` whole-file strict exit 0; six native queries with standard three axioms; actual product permutation, UT11/UT20 and original Euclidean kernel criteria; separate from the fifth packet |
| UT24 | The same selected smooth fiberwise linear comparison over the original parameter order | `original-material-03` whole-file strict exit 0; one native standard-three query; one UT22 selection and the actual UT23/UT20 identifications, with the identical underlying equivalence retained across the proved model equality |
| UT25 | Original Hom-section regularity iff the same actual linear total-space action is regular; both Hom sections of one specified equivalence from its actual diffeomorphism | `hom-evaluation-01` whole-file strict exit 0; two native standard-three queries; no smooth-bundle, compactness, metric or nonempty-base premise, and only the source model is assumed finite dimensional |
| UT26 | Both original Hom sections and both total-space formulas of the same selected original-order material-kernel comparison | Registered 7445348458; first strict source and independent import both exited 0, one native standard-three query; consumes UT24 once and UT25 once, retaining that same S and diffeomorphism; separate from packet six |
| UT27 | Analytic charts on the original period-2π angle and the same angle-to-Circle diffeomorphism at any order | Registered 7445414192; `angle-atlas-03` whole-file strict exit 0, five native standard-three queries; original topology and both physical functions retained, with the exact open-partial chart-transition identity; separate from packet six |
| UT28 | One actual restricted adjoint characterized in two independently prescribed metrics, with the existing compact-mark lower bound written in those same bilinear forms | Registered 7445959117; strict producer 02 and separate same-fiber/two-metric import reader 01 exited 0, both native queries standard three. Original Stress estimate reused once; the full public head matches its frozen plan. Separate from the seventh packet |
| UT29 | The same given Euclidean-kernel Hom map extended by the original prescribed-metric projection, smooth on the actual ambient bundle with exact kernel restriction, metric orthogonality and onto transfer | Registered 7446104081; strict producer 02 exited 0 with one standard-three native query and its full public head unchanged. Root composes the original projection, KernelLift, Euclidean model change and Hom operation; no reference epimorphism or projection is supplied or newly elected. Separate from the seventh packet |
| UT30 | One global positive lower bound in the two given metrics for the same adjoint on compact parameter and mark spaces | Registered 7446314325; complete strong-quantifier contract and UT28 -> compact-set induction graph frozen and independently approved before source creation; strict producer 02 and separate import 01 both actual exit 0, each sole native closure standard-three; one declaration in `CompactMetricFloor.lean`; no continuous conorm, Hausdorff or nonempty-base premise; outside the seventh and eighth packet scopes |

UT6 takes a continuous stabilized `J_x : (U_x × ℝ) ≃L V_x`, its continuous inverse, a section `k`, and an actual continuous fiber isometry `Q` carrying normalized `J_x(0,1)` to `k_x`. It constructs `C_x : U_x ≃L k_xᗮ` and a base-preserving homeomorphism from `TotalSpace U` to the actual perpendicular total space. Its forward action is the projection of `Q J(w,0)` and its inverse is the first component of `J⁻¹ Q⁻¹`. The unit norm and continuity of `k` follow from these inputs. The rank-based producer supplies `Q` in the intended pulse application. The initial stabilized data, identifications of the remaining canonical summands and the full finite iteration remain separate obligations.

Exact B10 reuse for UT6: `TransverseComplement.lean` blob `ab9d3b231c7fa8225af88bbf906b298cf1b5705f`, `ProjectedStableInverse.lean` blob `418c54ba3671679c549b77a1c8fb553ae873792c`, both verified on published main. Their pointwise projection algebra is not duplicated.

UT7 (`ElectedLineCancellation.lean`) takes two actual stable splittings
`J_z : (U_z × ℝ) ≃L D_a` and `K_z : (W_z × ℝ) ≃L D_a` into the same interval-pullback target,
with continuous forward and inverse total-space actions. The target is a smooth Riemannian
bundle on the compact boundaryless zero slice, of rank greater than its base dimension plus one.
UT5e2 elects one `Q` for their normalized last images. UT6 applied to `J,Q` and to `K,id`
then gives two equivalences to the same true perpendicular space. Composing the first with
the inverse of the second yields one `U_z ≃L W_z` and a base-preserving homeomorphism
of the actual total spaces, with both formulas agreeing with that same fiber equivalence.
No `Q`, homotopy or auxiliary section appears as an input of UT7. The identity of the
remaining target follows from the second actual stable splitting, without treating its
transverse image as orthogonal or replacing the ordinary product norm by a Hilbert norm.
The complete finite iteration and production of its successive stable splittings remain
separate nodes.

## Fixed quantifier and type commitments

1. A base B with a topology and CompactSpace B. No Nonempty B premise.
2. One real normed inner-product fiber E b for each b, a genuine vector-bundle topology and continuous fiber metric. No identification of different fibers is assumed.
3. A homotopy H : unitInterval -> (b : B) -> E b with joint continuity into its actual total space and norm exactly one.
4. Produce m : Nat and t : Nat -> unitInterval, with t 0 = 0, t m = 1, and edge positivity for every j<m and every b. A finite product is formed inside each same E b.
5. Produce Q b : E b ≃ₗᵢ[ℝ] E b with Q b (H 0 b) = H 1 b. Show the actual forward and inverse bundle maps continuous, then restrict to the true orthogonal complements.
6. The isometry is an output constructed from H. It is not an assumption, typeclass promise, or axiom.
7. Smoothness, when supplied, concerns the selected time slices in base variables; no unsupported smoothing of a topological homotopy is asserted.

## Existing work excluded

### UT28 metric adapter: fixed before implementation

The plan SHA256 is `fd5532eb5fab39ea74afc44b349e5770137a4fd4a9b8385b115d4b0d353f61e5`.
The only proposed source is `PrescribedMetricFloor.lean`, exporting
`exists_prescribed_metric_kernel_adjoint_floor`. Its only project import
is the original `Stress.BundleKernelConorm`. UT18 supplies the already
checked instance-registration pattern, while the proof directly reuses
Mathlib's topology-preserving metric structures, finite-dimensional
adjoint and norm/inner-product identity.

The dependency edges are: the two given continuous metrics and original
bundle atlases -> separate topology-preserving Hilbert structures -> the
same restricted adjoint at every parameter -> its literal metric-pairing
identity; then the original Stress compact-mark floor -> the lower bound
in the same two prescribed bilinear forms. The adjoint is selected before
all centers and slice hypotheses. Compactness is required only for the
mark space. Empty bases, empty marks and zero-dimensional fibers remain
allowed. The source and residual target have only their original
topological real-module structures as inputs; neither an old norm nor an
equality of old and prescribed norms is assumed.

Only the existing theorem-proof agent may implement this leaf after its
coordination registration. The original Stress estimate, ReferenceEpi,
metric projection and physical endpoint application retain their owners.
The current import object is missing; dependency recovery and its actual
receipt must precede any producer compilation. No source or successful
compiler receipt existed at this graph-registration stage.

Original Stress moving-mark incidence and whole-coefficient submersion remain with original #5. Existing Installation.PulseRotation is imported, not reimplemented. B01's low-rank quadratic detection is disjoint. No root Lake, public Target, shared DAG, or another window's file will be edited.

### UT29 original-projection composition: fixed before implementation

`METRIC_KERNEL_EXTENSION_PLAN.md`, SHA256
`663366a28dd3e832e11d2a0a2dab2ef5bdf8193e89af8822b1b9a6fddd8882e6`,
fixes one declaration `smooth_metric_kernel_extension`. The root and
independent reviewer read its complete typed contract and the four
original APIs. For the actual onto held row and an independent smooth
metric, first fix the original Euclidean kernel atlas and the literal
codomain restriction of the existing metric projection. For every given
smooth kernel Hom map `T`, form exactly `A := T.comp P`. The output uses
that same `A` in its smoothness, full continuous-linear-map restriction
identity and restricted surjectivity; the pairing tests the same `P,g`.
The arbitrary residual target needs only its original topological module
fibers and normed model, with no finite-dimensional target, smooth target
bundle, compactness or nonempty-base premise. The candidate's only
missing original dependency is `Foundations.Phase1.KernelLift`, disjoint
from both existing recovery queues. The actual material retraction,
projection proofs, ReferenceEpi and physical endpoint remain owned by
their original teams. Root implements only this new adapter after its
own registration, preserving the earlier packet scopes.

### UT30 compact parameter product: fixed before implementation

`COMPACT_METRIC_FLOOR_PLAN.md`, SHA256
`eef359ce349e1abf0271f2396b47f622b44b731ef6221f8ba8b2cecd0c2a67ea`,
fixes the sole declaration
`exists_compact_prescribed_metric_kernel_adjoint_floor`. UT28 supplies
one `D` and its unconditional metric pairing before the two global Hom
continuity premises and pointwise held/restricted-row surjectivity are
introduced. Every resulting neighborhood estimate refers to this same
`D`. For sets in compact `P`, the predicate is existence of one positive
constant controlling all marks and residual vectors. The existing
`IsCompact.induction_on` combines it: empty set uses `1`, restriction
keeps a constant, union uses `min`, and the UT28 neighborhood statement
supplies the final premise. The square roots are nonnegative, so each
smaller constant preserves its bound. Compactness of `K` is already
used by UT28. Empty `P/K` and zero-dimensional fibers stay included.
Only the existing theorem-proof agent implements this leaf after its
coordination registration. The two earlier fixed reader scopes remain
unchanged; the original physical reference and endpoint retain their
owners. The plan is not a new general compactness theorem.



### Independent material extension and global floor reader

The plan `MATERIAL_FLOOR_PACKET_PLAN.md` fixes one ninth consumer of
UT26 -> the given reference-row pullback/composition -> UT29 and UT30.
It selects one original-order comparison S/Psi before all R, uses the
literal prescribed projection P and A=(R compose S) compose P, and
selects the same adjoint D and its unconditional physical pairing before
R's smoothness and onto assumptions. Those assumptions yield the same
A's native Hom smoothness, exact kernel reading, and one positive floor
for D over all of (M × I) × Theta. Both fixed marks remain explicit.
`ChecksMaterialFloor.lean` strict attempt 03 actually exited 0, with its
own declaration and UT30 both returning the standard-three axiom closure.
All seven inputs stayed unchanged. The earlier two whole-file failures
are retained. This is a consumer of a given R, not its existence proof.
It is outside the seventh and eighth implementation scopes; its intended
ninth integration has 56 frozen source identities and eleven targets.


### UT31 period-one Fourier to physical radians: fixed before implementation

Registered 7447007607, one source FourierAngleBridge.lean and one theorem
mFourier_eq_physical_integer_character. The direct edges are the pinned
Mathlib AddCircleMulti monomials and original TerminalHaar integer angles.
The existing period change 1 -> 2*pi and its product homeomorphism are
typed let terms; the target is the original integer-row toCircle value
for every frequency and every unit-torus point. Empty coordinate types
and negative integer frequencies are included. Source creation and native
checks follow the complete phase1 plan; no extra homeomorphism, character
or public instance is introduced. Scalar uniform density and the later
sampling estimate remain separately planned. Physical bundle estimates
and the enlarged endpoint retain the original Stress owner.

## Registered continuation after the published Hom/angle packet

`UT27 (actual angle atlas) → UT34 (native row/cos/sin/polynomial regularity)`
is a separate leaf from `UT31 (same physical Fourier character) → UT32
(scalar uniform density) → UT33 (target-independent sampling)`. The latter
chain has three actual strict producer/import successes. Its independent
consumer adds one finite spectrum for a whole finite observation family
and explicit actual-fiber vector coefficients for one set of samples and
weights chosen before every target/query. The five-query reader passed its
first whole-file strict run; all seven source/object inputs were identical.
The complete contracts precede implementation in
`FOURIER_ANGLE_BRIDGE_PLAN.md`, `TORUS_POLYNOMIAL_DENSITY_PLAN.md`,
`TORUS_SAMPLING_PLAN.md`, and `TORUS_APPROXIMATION_PACKET_PLAN.md`.

UT34's `TORUS_SMOOTHNESS_PLAN.md` uses the existing circle-valued smooth-map
group and UT27's same diffeomorphism; it does not infer smoothness from
UT31's homeomorphism or create a global angle Lie-group instance. Its
registration is 7447415206. The slow coefficient step needs no public
producer: Mathlib `ContMDiff.const_smul_section` and `ContMDiff.sum_section`
already apply to the exact sampled sections in their original bundle.
`SAMPLED_COEFFICIENT_SECTION_REUSE.md` records the complete interface.
Only the angular functions are asserted at analytic order; the joint
section can use only the order available for its slow coefficients.

Packet 7 (49 sources) is published and read back. Packet 8 (53 sources)
and packet 9 (56 sources) have actual ten/eleven-target Lake successes.
The 61-source packet-10 scope is separately frozen. Physical common bounds
and angular modulus, original onto held-table existence and the final
Theorem 1 proof term remain missing upstream; none is replaced by these
conditional approximation or regularity interfaces.

Packet 8 is now immutable `114d165353599d0037fba05597528607898ab4da`: 53 published sources, four new native queries, 78/78 full readback and actual ten-target post-readback Lake exit 0. This updates the earlier checkpoint without altering its recorded historical state. Packet 9 remains separately scoped to 56 source files.

## Packet 9 published; packet 10 canonical; packet 11 exact pullback consumer

Packet 9 (`b9bee3773debda321e6c110cda2e4ce3fa0f70e5`) has full immutable
50-file readback and actual 11-target post-readback exit 0. Its chain
UT26 → UT29 → UT30 retains one original material comparison, one metric
extension and one restricted adjoint, with a compact positive floor.
Packet 10 has actual 61-source, 12-target integration exit 0 and is being
prepared for publication. Its chain is UT27 → UT31 → UT32 → UT33 → two
same-spectrum / same-sampling-witness consumers, with five native queries.

The complete separately registered eleventh plan is
`TORUS_SMOOTHNESS_PACKET_PLAN.md` (SHA-256
`f78f6de5738a45a8a2fbc0b90f54d9d0b5a7d14cbd7bbfdeba16b0adcfcd90c2`,
Issue #1 comment 7447652770). UT34 supplies the original integer character
and original pair-of-Finsupp polynomial regularity in the UT27 and
FreeFiniteProduct atlases. The first consumer keeps UT33's selected
weights and proves each analytic. The second takes arbitrary given
samples, weights and finite spectrum; Mathlib's section sum/scalar
operations produce the slow coefficients, then UT11's actual pullback
criterion and UT34's angular factors produce the identical jointly smooth
frequency expression in the fst-pullback bundle. Only selected sample
sections need slow smoothness. A checked anonymous application uses the
tenth witness once to combine that regularity with its same-expression
identity and conditional approximation. The eleventh strict reader passed
attempt 02 with three standard-axiom closures. Its actual thirteen-target
canonical integration now passes: 4,156 jobs, 74.042043 seconds, exit 0.
It is outside packet 10's implementation payload.

## Tenth publication and physical norm reading dependency

Packet 10 (`72434fcd59c7bdb2bf80658d04a458e937236d13`) has full immutable
82-file readback and actual twelve-target post-download exit 0. Packet 11
has fixed its three new source paths and 64-file scope; strict native
closures are verified, and canonical integration has separately recorded
gates and retained timeouts.

The new UT35 plan, registered in comment 7447897868, adds exactly the
missing scalar continuity statement for the actual operator norm on the
original Hom total space. It depends on Mathlib's native Hom continuity
criterion and the two near-one Riemannian chart distortion lemmas applied
to each endpoint. Fixed-anchor operator norm continuity and two-sided
`r²` comparisons close the order-filter limit, including zero fibers.
The full plan precedes its implementation. Physical joint scalar readings
still need actual parameterized Hom maps; the norm lemma alone does not
supply the geometric field, compact constants or angular radius.

The residual target `E` in the manuscript is the actual generally
nontrivial material normal bundle of rank `n-1`; the trivial bundle of
named held rows is a different target. The ninth consumer accordingly
keeps both real bundles. Its abstract target metric may be more general
than the material metric used in the manuscript. The two reuse reviews
separate a metric fixed at the material point from a query-angle metric,
and keep all differences in one full material Hom fiber.


### Arbitrary material Hom over a changing parameter base

UT36 (Issue 7448117500) compares the actual Hom atlas of two pullbacks with
the original material Hom atlas for the same operator `L y`. Both source
and target charts must be expanded over their simultaneous base sets.
Mathlib's pullback inverse formula gives their coordinate identity;
`contMDiffAt_hom_bundle` transfers it in each direction. The original
Phase1 proof has the same two-endpoint calculation for `B (p y)` only.
UT36 records the arbitrary-parameter case; UT11 then gives the equivalent
single pullback of material Hom when needed. No global target frame or
finite source dimension is required.

UT35 now has strict source and independent import successes, including
nonzero real-line and zero-fiber specializations. To read a given
parameterized material Hom in prescribed physical metrics, install the
two official Riemannian structures on the unchanged fiber topologies and
compose this scalar continuity theorem. For the two-mark error, first
lift the two material Hom maps to one common base pullback, subtract
there, then lift the difference back before reading its norm. These
subsequent applications remain outside packet 11. The original physical
uniform bound and angular modulus still belong to their existing owners.


## Twelfth material norm handoff

The eleventh packet now has full immutable readback and a successful
post-download thirteen-target build. Its 64-source map is the exact
inheritance map for the twelfth 68-source scope. Four-query native
verification and a separate import of both complete consumer signatures
have succeeded. The exact fourteen-target canonical command has now
completed 4,160 jobs in 108.923431069 seconds, exit 0, with all 68 selected
source hashes unchanged. Publication and the same post-download command
remain separate gates.

UT35 supplies the real norm of an original Hom component. UT36 uses the
same source and target pullback charts to return an arbitrary parameterized
operator to the original material Hom atlas. C1 installs the two supplied
continuous material metrics using the official topology-preserving
Riemannian constructors, then composes UT35 with the given continuous
Hom map. C2 obtains that Hom map from the actual pulled operator, composes
with two marked projections, lifts both to one common pullback of Hom,
subtracts by Mathlib section arithmetic, and returns the literal difference
to the material base. C1 gives both scalar continuities in the same pair
of metrics. At equal marks the original operator-specific zero-norm lemma
gives zero. These exact heads do not assert the existence of the paper's
geometric operator or its quantitative common bounds.
